#|
  Copyright (c) 2019 White Flame

  This file is part of Clyc
 
  Clyc is free software: you can redistribute it and/or modify
  it under the terms of the GNU Affero General Public License as published by
  the Free Software Foundation, either version 3 of the License, or
  (at your option) any later version.
 
  Clyc is distributed in the hope that it will be useful,
  but WITHOUT ANY WARRANTY; without even the implied warranty of
  MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
  GNU Affero General Public License for more details.
 
  You should have received a copy of the GNU Affero General Public License
  along with Clyc.  If not, see <https://www.gnu.org/licenses/>.
 
This file derives from work covered by the following copyright
and permission notice:

  Copyright (c) 1995-2009 Cycorp Inc.

  Licensed under the Apache License, Version 2.0 (the "License");
  you may not use this file except in compliance with the License.
  You may obtain a copy of the License at
  
  http://www.apache.org/licenses/LICENSE-2.0

  Unless required by applicable law or agreed to in writing, software
  distributed under the License is distributed on an "AS IS" BASIS,
  WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
  See the License for the specific language governing permissions and
  limitations under the License.
|#





(in-package :clyc)


;; TODO DESIGN - setting this to T is not supported
(defvar *eval-in-api?* nil
  "[Cyc] Process all API commands using a SubL interpreter which validates API function calls.")

;; [Clyc] NEW. A request read from the binary port has no reader behind it:
;; the Java client sends a backquoted form as the symbol ` followed by the
;; template, and inside it a , or ,@ symbol before each part to evaluate
;; ((identity ` (|,| (f x) |,| y))). The server takes that; here it is turned
;; into the calls that build the list before the request is evaluated.
(defun clyc-api-marker? (object name)
  (and (symbolp object) (not (null object)) (string= (symbol-name object) name)))

(defun clyc-api-backquote-template (template)
  (cond ((atom template) (list 'quote template))
        (t (let ((segments nil)
                 (rest template))
             (loop while (consp rest)
                   do (let ((item (pop rest)))
                        (cond ((and (clyc-api-marker? item ",") (consp rest))
                               (push (list 'list (clyc-api-expand-backquotes (pop rest))) segments))
                              ((and (clyc-api-marker? item ",@") (consp rest))
                               (push (clyc-api-expand-backquotes (pop rest)) segments))
                              (t (push (list 'list (clyc-api-backquote-template item)) segments)))))
             (when rest
               (push (list 'quote rest) segments))
             (cons 'append (nreverse segments))))))

;; [Clyc] NEW 2026-12-30 (forms test utildirect). Two functions of SubL take
;; their arguments by place where Lisp takes keywords: (make-hash-table SIZE
;; &optional TEST) and (make-string SIZE &optional CHAR), the string filled
;; with spaces when no character is given. A request in SubL's form is
;; turned to these; one in Lisp's form (keywords, or no argument) is left.
(defun clyc-subl-make-hash-table (size &optional (test #'eql) area)
  (declare (ignore area))
  (make-hash-table :size (if (and (integerp size) (<= 0 size 1000000)) (max size 1) 16)
                   :test (or test #'eql)))

(defun clyc-subl-make-string (size &optional (char #\Space))
  (make-string size :initial-element char))

(defun clyc-api-subl-argument-order (form)
  (cond ((and (clyc-api-marker? (car form) "MAKE-HASH-TABLE")
              (consp (cdr form))
              (not (keywordp (second form))))
         (cons 'clyc-subl-make-hash-table (cdr form)))
        ((and (clyc-api-marker? (car form) "MAKE-STRING")
              (consp (cdr form))
              (or (null (cddr form)) (not (keywordp (third form)))))
         (cons 'clyc-subl-make-string (cdr form)))
        (t form)))

(defun clyc-api-expand-backquotes (form)
  (cond ((atom form) form)
        ((eq (car form) 'quote) form)
        ;; a text with a backquote is read by clyc-api-read-from-string (below)
        ((and (clyc-api-marker? (first form) "READ-FROM-STRING")
              (consp (cdr form))
              (stringp (second form))
              (null (cddr form))
              (find #\` (second form)))
         (list 'clyc-api-read-from-string (second form)))
        (t (let ((result nil)
                 (rest form))
             (loop while (consp rest)
                   do (let ((item (pop rest)))
                        (if (and (clyc-api-marker? item "`") (consp rest))
                            (push (clyc-api-backquote-template (pop rest)) result)
                            (push (clyc-api-expand-backquotes item) result))))
             (let ((expanded (nreverse result)))
               (when rest
                 (setf (cdr (last expanded)) rest))
               (clyc-api-subl-argument-order expanded))))))

;; [Clyc] NEW. The OpenCyc Java client deals with a backquote in a command
;; itself: it sends (read-from-string "<the command as text>") and expects
;; the form back as a plain list that builds the template, which it then
;; sends for evaluation. Lisp's reader gives backquote objects that cannot be
;; sent, so such a request is read here with a reader that turns `, , and ,@
;; into calls of APPEND, LIST and QUOTE.
(defun clyc-api-bq-form (template)
  (cond ((atom template) (list 'quote template))
        ((eq (car template) :clyc-unquote) (second template))
        (t (let ((segments nil)
                 (rest template))
             (loop while (consp rest)
                   do (let ((item (pop rest)))
                        (cond ((and (consp item) (eq (car item) :clyc-unquote))
                               (push (list 'list (second item)) segments))
                              ((and (consp item) (eq (car item) :clyc-splice))
                               (push (second item) segments))
                              (t (push (list 'list (clyc-api-bq-form item)) segments)))))
             (when rest
               (push (list 'quote rest) segments))
             (cons 'append (nreverse segments))))))

(defun clyc-api-read-from-string (string)
  ;; a copy of the current table, which has the #$ reader
  (let ((*readtable* (copy-readtable))
        (*read-eval* nil)
        (*package* (find-package :clyc)))
    (set-macro-character #\` (lambda (stream char)
                               (declare (ignore char))
                               (clyc-api-bq-form (read stream t nil t))))
    (set-macro-character #\, (lambda (stream char)
                               (declare (ignore char))
                               (if (eql (peek-char nil stream nil nil t) #\@)
                                   (progn (read-char stream t nil t)
                                          (list :clyc-splice (read stream t nil t)))
                                   (list :clyc-unquote (read stream t nil t)))))
    (values (read-from-string string))))

(defun cyc-api-eval (api-request)
  "[Cyc] Evaluate API-REQUEST under the evaluation assumptions of the CYC-API server"
  (if *eval-in-api?*
      (missing-larkc 10828)
      (eval-in-api-subl-eval (clyc-api-expand-backquotes api-request))))

(defun possibly-cyc-api-eval (api-request)
  "[Cyc] Call EVAL on API-REQUEST.
Functions defined via the Cyc API are also supported."
  (if *eval-in-api?*
      (missing-larkc 10829)
      (eval api-request)))

(defun possibly-cyc-api-function-spec-p (object)
  "[Cyc] Return T iff OBJECT is suitable for FUNCALL.
Functions defined via the Cyc API are also supported."
  (or (function-spec-p object)
      (and (symbolp object)
           (api-function-p object))))

;; [Clyc] The fixed-arity variants were stripped; they are the same call.
(defun possibly-cyc-api-funcall-1 (func arg1)
  (possibly-cyc-api-funcall func arg1))

(defun possibly-cyc-api-funcall-2 (func arg1 arg2)
  (possibly-cyc-api-funcall func arg1 arg2))

(defun possibly-cyc-api-funcall (func &rest args)
  "[Cyc] Funcall FUNC on ARGS.
Functions defined via the Cyc API are also supported."
  ;; Note that the original had fixed arity funcall-1, funcall-2, etc
  (if (function-spec-p func)
      (apply func args)
      (cyc-api-eval (cons func (mapcar #'quotify args)))))

(defglobal *eval-in-api-mutable-globals* nil)

(defun register-api-mutable-global (var)
  (push var *eval-in-api-mutable-globals*)
  var)

(defglobal *eval-in-api-immutable-globals* nil)

(defun register-api-immutable-global (var)
  (push var *eval-in-api-immutable-globals*)
  var)

(defparameter *eval-in-api-env* nil
  "[Cyc] The association list of API variables and bound values.")
(defglobal *api-special-verify-table* (make-hash-table :test #'eq))

(defun register-api-special-verify (operator handler)
  (setf (gethash operator *api-special-verify-table*) handler)
  operator)

(defglobal *api-function-table* (make-hash-table :test #'eq))

(defun api-function-p (operator)
  (gethash operator *api-function-table*))

(defglobal *api-macro-table* (make-hash-table :test #'eq))
(defglobal *subl-eval-method* 'eval)

(defun eval-in-api-subl-eval (form)
  "[Cyc] Trampoline to EVAL from within EVAL-IN-API"
  ;; TODO - this is defined in Eval.Java, but nothing seems to use it.  Probably configures how full SubL runs EVAL, especially if there are EVAL forms inside FORM.
  ;;(let ((*evaluator-method* *subl-eval-method*)))
  (funcall *subl-eval-method* form))

(defparameter *eval-in-api-traced-fns* nil
  "[Cyc] The lsit of functions to be traced.")
(defparameter *eval-in-api-trace-log* nil
  "[Cyc] The log of trace events.")

(defun initialize-eval-in-api-env ()
  nil)

(defparameter *eval-in-api-level* -1
  "[Cyc] Indicates top level evaluation when value equals 0.")
(defparameter *eval-in-api-function-level* -1
  "[Cyc] Indicates function level for diagnostic trace output.")
(defparameter *eval-in-api-macro-stack* nil
  "[Cyc] The stack of macros that we're currently evalling in the context of.")
(defparameter *verify-in-api-verbose-mode?* nil)
(defparameter *verify-in-api-bound-symbols* nil
  "[Cyc] A list of the symbols introduced in the form being verified.")
(defparameter *verify-in-api-fbound-symbols* nil
  "[Cyc] A list of the function symbols introduced in the form being verified.")
(defparameter *verify-in-api-macro-stack* nil
  "[Cyc] The stack of macros that we're currently verifying in the context of.")
(deflexical *api-user-variables* nil
  "[Cyc] The dictionary of persistent api user variables and values.")


;;; Cyc API registrations


(register-cyc-api-function 'valid-api-operator-p '(operator)
    "@return boolean T if APPLY or FUNCALL of that OPERATOR or use
as a MACRO would success in the most restricted version of the API"
    '((operator symbolp))
    '(booleanp))


(register-cyc-api-function 'valid-api-function-p '(operator)
    "@return boolean T if APPLY or FUNCALL of that OPERATOR
would succeed in the most restricted version of the API. 
@note does NOT check API-SPECIAL-P"
    '((operator symbolp))
    '(booleanp))


(register-cyc-api-function 'valid-api-macro-p '(operator)
    "@return boolean T iff macro expansion of that OPERATOR
would succeed in the most restricted version of the API. 
@note does NOT check API-SPECIAL-P"
    '((operator symbolp))
    '(booleanp))


(register-cyc-api-function 'clear-api-user-variables 'nil
    "Removes all user variables."
    'nil
    '(nil))


(register-cyc-api-function 'put-api-user-variable '(var value)
    "Sets the value of a the user variable VAR to the given VALUE."
    'nil
    '(nil))


(register-cyc-api-function 'get-api-user-variable '(var)
    "Gets the value of a the user variable VAR."
    'nil
    'nil)

;; [Clyc] The Java client asks for this when it connects, to describe the
;; inference parameters to its users. The table behind it is not in LarKC; an
;; empty answer lets the client carry on.
(defun get-inference-parameter-information ()
  nil)

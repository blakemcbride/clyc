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

;; [Clyc] NEW 2026-12-30 (forms test sublpos). The same holds for the list
;; and sequence functions: SubL takes TEST, KEY, START, END and COUNT by
;; place, in that order, where Lisp takes keywords. The table gives, for
;; each such function, how many arguments are required and the keyword each
;; further one stands for (the counts are the server's own, asked with the
;; five-argument call; the order was checked by the answers). A request with
;; more than the required arguments whose next one is no keyword is in
;; SubL's form; an argument that is NIL there is left out, as SubL's default.
(defparameter *clyc-subl-positional-functions*
  (let ((table (make-hash-table :test #'equal)))
    (flet ((note (names required keywords)
             (dolist (name names)
               (setf (gethash name table) (cons required keywords)))))
      (note '("MEMBER" "ASSOC" "RASSOC" "ADJOIN" "UNION" "NUNION" "INTERSECTION"
              "NINTERSECTION" "SET-DIFFERENCE" "NSET-DIFFERENCE" "SET-EXCLUSIVE-OR" "SUBSETP")
            2 '(:test :key))
      (note '("SORT" "STABLE-SORT") 2 '(:key))
      (note '("FILL") 2 '(:start :end))
      (note '("MAKE-LIST") 1 '(:initial-element))
      (note '("STRING-UPCASE" "STRING-DOWNCASE" "STRING-CAPITALIZE" "NSTRING-UPCASE" "NSTRING-DOWNCASE")
            1 '(:start :end))
      (note '("MEMBER-IF") 2 '(:key))
      (note '("SUBST-IF") 3 '(:key))
      (note '("TREE-EQUAL") 2 '(:test))
      (note '("SUBLIS" "NSUBLIS") 2 '(:test :key))
      (note '("FIND" "POSITION" "COUNT") 2 '(:test :key :start :end))
      (note '("REMOVE" "DELETE") 2 '(:test :key :start :end :count))
      ;; (REMOVE-DUPLICATES and DELETE-DUPLICATES: see CLYC-SUBL-REMOVE-DUPLICATES)
      (note '("SUBSTITUTE" "NSUBSTITUTE") 3 '(:test :key :start :end :count))
      (note '("SUBST" "NSUBST") 3 '(:test :key))
      (note '("SEARCH" "MISMATCH") 2 '(:test :key :start1 :end1 :start2 :end2))
      (note '("REPLACE") 2 '(:start1 :end1 :start2 :end2))
      (note '("STRING=" "STRING<" "STRING>" "STRING<=" "STRING>=" "STRING/=" "STRING-EQUAL"
              "STRING-LESSP" "STRING-GREATERP")
            2 '(:start1 :end1 :start2 :end2))
      (note '("PARSE-INTEGER") 1 '(:start :end :radix :junk-allowed))
      ;; [Clyc] 2027-01-02 (forms test sublib1)
      (note '("READ-FROM-STRING") 3 '(:start :end :preserve-whitespace))
      (note '("FIND-IF" "POSITION-IF" "COUNT-IF" "FIND-IF-NOT" "POSITION-IF-NOT") 2 '(:key :start :end))
      (note '("REMOVE-IF" "DELETE-IF" "REMOVE-IF-NOT" "DELETE-IF-NOT") 2 '(:key :start :end :count))
      (note '("SUBSTITUTE-IF" "NSUBSTITUTE-IF") 3 '(:key :start :end :count)))
    table))

(defun clyc-subl-positional-call (function required keywords &rest args)
  "Call FUNCTION (a Lisp function that takes keywords) with ARGS given by
place as SubL has them: REQUIRED arguments, then one for each of KEYWORDS."
  (let ((call (subseq args 0 (min required (length args))))
        (rest (nthcdr required args))
        (keyword-args nil))
    (when (> (length rest) (length keywords))
      (error "~s called with too many arguments." function))
    (loop for keyword in keywords
          for value in rest
          do (when value
               (push keyword keyword-args)
               (push value keyword-args)))
    (apply function (append call (nreverse keyword-args)))))

;; SubL's REMOVE-DUPLICATES keeps the first of equal elements, Lisp's the
;; last: on the server (remove-duplicates '(1 2 1 3 2)) is (1 2 3), and with
;; START 1 it is (1 2 1 3). A request for it, in either form, gets that.
(defun clyc-subl-remove-duplicates (sequence &optional test key (start 0) end)
  (apply #'remove-duplicates sequence :from-end t :start (or start 0) :end end
         (append (and test (list :test test)) (and key (list :key key)))))

;; The order of a union is free in Lisp; the server puts what is new in the
;; second list before the first list ((union '(1 2) '(2 3)) is (3 1 2)),
;; SBCL the other way round. A request gets the server's order.
(defun clyc-subl-union (list1 list2 &optional test key)
  (let ((result list1)
        (test (or test #'eql)))
    (dolist (item list2 result)
      (let ((item-key (if key (funcall key item) item)))
        (unless (member item-key result :test test :key (or key #'identity))
          (push item result))))))

(defun clyc-api-subl-positional-form (form)
  (when (and (symbolp (car form)) (car form)
             (member (symbol-name (car form)) '("UNION" "NUNION") :test #'string=)
             (eq (find-symbol (symbol-name (car form)) :clyc) (car form))
             (consp (cdr form)) (consp (cddr form))
             (not (and (keywordp (fourth form)) (evenp (length (cdddr form))))))
    (return-from clyc-api-subl-positional-form
      (cons 'clyc-subl-union (cdr form))))
  (when (and (symbolp (car form)) (car form)
             (member (symbol-name (car form)) '("REMOVE-DUPLICATES" "DELETE-DUPLICATES") :test #'string=)
             (eq (find-symbol (symbol-name (car form)) :clyc) (car form))
             (consp (cdr form))
             (not (keywordp (third form))))
    (return-from clyc-api-subl-positional-form
      (cons 'clyc-subl-remove-duplicates (cdr form))))
  (let ((entry (and (symbolp (car form)) (car form)
                    (eq (find-symbol (symbol-name (car form)) :clyc) (car form))
                    (gethash (symbol-name (car form)) *clyc-subl-positional-functions*))))
    (when entry
      (let* ((required (car entry))
             (args (cdr form))
             (extra (and (listp args) (ignore-errors (nthcdr required args)))))
        ;; (Lisp's own form has a keyword next and an even number of
        ;; further arguments; (make-list 2 :x) is SubL's)
        (when (and (consp extra)
                   (not (and (keywordp (car extra)) (evenp (length extra)))))
          `(clyc-subl-positional-call (function ,(car form)) ,required ',(cdr entry) ,@args))))))

;; [Clyc] NEW 2026-12-30 (forms test sublsem). Where SubL's arithmetic
;; differs from Lisp's, a request gets SubL's, asked of the OpenCyc 4.0
;; server: there are no ratios ((/ 7 2) is 3.5, (/ 6 3) is 2, (expt 2 -1) is
;; 0.5), a float is always a double ((float 1) is 1.0 and (exp 1) is
;; 2.718281828459045, where Lisp gives single floats that print as 1.0f0),
;; and the square root of a whole square is whole ((sqrt 9) is 3). FBOUNDP
;; answers T, PUTF adds a new property at the end, and CCATCH gives the
;; value thrown, or the value of its body when nothing is thrown.
(defun clyc-subl-number (number)
  (cond ((integerp number) number)
        ((rationalp number) (coerce number 'double-float))
        ((floatp number) (coerce number 'double-float))
        (t number)))

(defun clyc-subl-divide (number &rest more)
  (when (some (lambda (n) (and (realp n) (zerop n))) (if more more (list number)))
    (error "Attempt to divide ~a by 0." (if more number 1)))
  (clyc-subl-number (apply #'/ number more)))

(defun clyc-subl-expt (base power)
  (clyc-subl-number (expt (clyc-subl-number base) (clyc-subl-number power))))

(defun clyc-subl-sqrt (number)
  (cond ((not (realp number)) (error "~s is not of type: NUMBER." number))
        ((minusp number) (error "Can only take square-root of non-negative numbers"))
        ((and (integerp number) (= number (expt (isqrt number) 2))) (isqrt number))
        (t (sqrt (coerce number 'double-float)))))

(defun clyc-subl-float (number &optional prototype)
  (declare (ignore prototype))
  (coerce number 'double-float))

(defun clyc-subl-double-function (function)
  (lambda (&rest numbers)
    (clyc-subl-number
     (apply function (mapcar (lambda (n) (if (realp n) (coerce n 'double-float) n)) numbers)))))

(macrolet ((define (name function)
             `(setf (symbol-function ',name) (clyc-subl-double-function ,function))))
  (define clyc-subl-exp #'exp)
  (define clyc-subl-log #'log)
  (define clyc-subl-sin #'sin)
  (define clyc-subl-cos #'cos)
  (define clyc-subl-tan #'tan)
  (define clyc-subl-atan #'atan)
  (define clyc-subl-asin #'asin)
  (define clyc-subl-acos #'acos))

;; A float prints with a capital E on the server ((princ-to-string 1.0e10) is
;; "1.0E10").
(defun clyc-subl-float-text (object text)
  (if (floatp object) (string-upcase text) text))

(defun clyc-subl-princ-to-string (object)
  (clyc-subl-float-text object (princ-to-string object)))

(defun clyc-subl-prin1-to-string (object)
  (clyc-subl-float-text object (prin1-to-string object)))

(defun clyc-subl-fboundp (symbol)
  (and (fboundp symbol) t))

(defun clyc-subl-putf (plist indicator value)
  (loop for cell on plist by #'cddr
        when (eq indicator (car cell))
          do (setf (cadr cell) value)
             (return-from clyc-subl-putf plist))
  (append plist (list indicator value)))

(defmacro clyc-subl-ccatch (tag var &body body)
  (let ((finished (gensym "FINISHED")) (value (gensym "VALUE")))
    `(let* ((,finished nil)
            (,value (catch ,tag (prog1 (progn ,@body) (setq ,finished t)))))
       (unless ,finished (setq ,var ,value))
       ,value)))

;; [Clyc] NEW 2027-01-02. SubL's STRING/= answers T or NIL ((string/= "a" "b")
;; is T on the OpenCyc server), Lisp's the place where the strings part (0).
(defun clyc-subl-string/= (string1 string2 &optional (start1 0) end1 (start2 0) end2)
  (and (string/= string1 string2 :start1 (or start1 0) :end1 end1
                                 :start2 (or start2 0) :end2 end2)
       t))

;; [Clyc] NEW 2027-01-02 (forms test sublib1). On the server INTEGER-LENGTH
;; of a negative number is that of its size ((integer-length -1) is 1, of
;; -256 it is 9), and the second value of PARSE-INTEGER counts from START
;; ((parse-integer "12 34" 3) gives 34 and 2, Lisp 34 and 5).
(defun clyc-subl-integer-length (integer)
  (integer-length (abs integer)))

(defun clyc-subl-parse-integer (string &optional (start 0) end (radix 10) junk-allowed)
  (let ((start (or start 0)))
    (multiple-value-bind (value position)
        (parse-integer string :start start :end end :radix (or radix 10)
                              :junk-allowed junk-allowed)
      (values value (- position start)))))

;; [Clyc] NEW 2027-01-01. SubL's HASH-TABLE-TEST gives the function
;; (#<Function EQL> on the OpenCyc server), Lisp's the name, so a client's
;; (eq (hash-table-test H) (function equal)) was NIL (forms test apithin1).
(defun clyc-subl-hash-table-test (table)
  (let ((test (hash-table-test table)))
    (if (and (symbolp test) (fboundp test)) (symbol-function test) test)))

(defparameter *clyc-subl-replacements*
  (let ((table (make-hash-table :test #'equal)))
    (loop for (name replacement)
            on '("/" clyc-subl-divide "EXPT" clyc-subl-expt "SQRT" clyc-subl-sqrt
                 "FLOAT" clyc-subl-float "EXP" clyc-subl-exp "LOG" clyc-subl-log
                 "SIN" clyc-subl-sin "COS" clyc-subl-cos "TAN" clyc-subl-tan
                 "ATAN" clyc-subl-atan "ASIN" clyc-subl-asin "ACOS" clyc-subl-acos
                 "FBOUNDP" clyc-subl-fboundp "PUTF" clyc-subl-putf "CCATCH" clyc-subl-ccatch
                 "PRINC-TO-STRING" clyc-subl-princ-to-string
                 "PRIN1-TO-STRING" clyc-subl-prin1-to-string
                 "HASH-TABLE-TEST" clyc-subl-hash-table-test
                 "STRING/=" clyc-subl-string/=
                 "INTEGER-LENGTH" clyc-subl-integer-length
                 "PARSE-INTEGER" clyc-subl-parse-integer)
          by #'cddr
          do (setf (gethash name table) replacement))
    table))

(defun clyc-subl-replacement (symbol)
  (and (symbolp symbol) symbol
       (eq (find-symbol (symbol-name symbol) :clyc) symbol)
       (gethash (symbol-name symbol) *clyc-subl-replacements*)))

(defun clyc-api-subl-argument-order (form)
  (cond ((clyc-subl-replacement (car form))
         (cons (clyc-subl-replacement (car form)) (cdr form)))
        ;; #'SQRT handed to MAPCAR and the like
        ((and (eq (car form) 'function) (consp (cdr form)) (null (cddr form))
              (clyc-subl-replacement (second form))
              (not (macro-function (clyc-subl-replacement (second form)))))
         (list 'function (clyc-subl-replacement (second form))))
        ((clyc-api-subl-positional-form form))
        ((and (clyc-api-marker? (car form) "MAKE-HASH-TABLE")
              (consp (cdr form))
              (not (keywordp (second form))))
         (cons 'clyc-subl-make-hash-table (cdr form)))
        ((and (clyc-api-marker? (car form) "MAKE-STRING")
              (consp (cdr form))
              (or (null (cddr form)) (not (keywordp (third form)))))
         (cons 'clyc-subl-make-string (cdr form)))
        (t form)))

(defun clyc-api-binding-operator-kind (operator)
  "[Clyc] How the second element of a form of OPERATOR names variables:
:BINDINGS a list of (VARIABLE FORM ...), :SPEC one (VARIABLE FORM ...),
:PATTERN variables only; NIL for an operator that binds none there."
  (and (symbolp operator) operator
       (let ((name (symbol-name operator)))
         (cond ((member name '("CLET" "LET" "LET*" "CDO" "DO" "DO*") :test #'string=)
                :bindings)
               ((member name '("CDOTIMES" "CDOLIST" "CSOME" "CDOHASH" "DOLIST" "DOTIMES"
                               "CDOSUBLISTS" "DO-ALIST" "DO-PLIST" "CDOLIST-NUMBERED"
                               "DO-LIST" "DO-LIST-INDEX")
                        :test #'string=)
                :spec)
               ((member name '("LAMBDA" "CMULTIPLE-VALUE-BIND" "MULTIPLE-VALUE-BIND"
                               "CDESTRUCTURING-BIND" "DESTRUCTURING-BIND"
                               "CMULTIPLE-VALUE-SETQ")
                        :test #'string=)
                :pattern)
               (t nil)))))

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
                 (rest form)
                 (index 0)
                 (binder (clyc-api-binding-operator-kind (car form))))
             (loop while (consp rest)
                   do (let ((item (pop rest)))
                        (cond ((and (clyc-api-marker? item "`") (consp rest))
                               (push (clyc-api-backquote-template (pop rest)) result))
                              ;; [Clyc] 2027-01-02: the variables an operator
                              ;; binds are not calls. (clet ((log nil)) ...)
                              ;; had its binding rewritten as a call of the
                              ;; SubL LOG and LOG was unbound in the body
                              ;; (forms test sublforms).
                              ((and binder (= index 1) (consp item))
                               (push (ecase binder
                                       (:bindings
                                        (mapcar (lambda (binding)
                                                  (if (consp binding)
                                                      (cons (car binding)
                                                            (mapcar #'clyc-api-expand-backquotes
                                                                    (cdr binding)))
                                                      binding))
                                                item))
                                       (:spec
                                        (cons (car item)
                                              (mapcar #'clyc-api-expand-backquotes (cdr item))))
                                       (:pattern item))
                                     result))
                              (t (push (clyc-api-expand-backquotes item) result)))
                        (incf index)))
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

;; [Clyc] 2026-12-31 (API sweep, third part): the server refuses a call with
;; too few or too many arguments ("Cannot make an arity 0 function from
;; #<Function ALL-GENLS> {req=1 ...}"). About seventy functions here are
;; wrapped at the end of api-functions5-clyc.lisp in a function of any
;; number of arguments (so that an argument of the wrong kind gives NIL as
;; on the server) and answered NIL for such a call. The argument counts of
;; the functions are noted there before the wrapping, and a request is
;; checked against them here.
(defglobal *clyc-api-arity* (make-hash-table :test #'eq)
  "[Clyc] function name -> (REQUIRED . MAXIMUM), MAXIMUM NIL for any number.")

;; [Clyc] 2027-01-01 (forms tests apiill2 to apiill4): the server signals an
;; error when the truth-value argument of a taxonomy function is a string or
;; a number; Clyc's functions do not look at that argument. It is checked
;; here in the request, as it is written there, also inside other forms.
(defglobal *clyc-api-tv-position* (make-hash-table :test #'eq)
  "[Clyc] function name -> the place of its TV argument, counted from 0.")

(defun clyc-note-api-arity (name)
  (let ((lambda-list (ignore-errors
                       ;; (SB-INTROSPECT is loaded after this file)
                       (funcall (find-symbol "FUNCTION-LAMBDA-LIST" "SB-INTROSPECT") name))))
    (when (and (listp lambda-list) (not (member '&key lambda-list)))
      (let* ((required (or (position-if (lambda (x) (member x lambda-list-keywords)) lambda-list)
                           (length lambda-list)))
             (optional (let ((p (position '&optional lambda-list)))
                         (if p
                             (- (or (position-if (lambda (x) (member x '(&rest &aux))) lambda-list)
                                    (length lambda-list))
                                p 1)
                             0)))
             (rest? (member '&rest lambda-list)))
        (unless (gethash name *clyc-api-arity*)
          (setf (gethash name *clyc-api-arity*)
                (cons required (and (not rest?) (+ required optional)))))
        ;; where the truth-value argument is, if there is one
        (let ((tv (position "TV" lambda-list
                            :test (lambda (name item) (and (symbolp item) (string= name item))))))
          (when (and tv (position '&optional lambda-list) (> tv (position '&optional lambda-list))
                     (not (gethash name *clyc-api-tv-position*)))
            (setf (gethash name *clyc-api-tv-position*) (1- tv))))))))

(defun clyc-check-api-truth-values (form)
  (when (and (consp form) (listp (cdr form)) (null (cdr (last form))))
    (unless (member (car form) '(quote function))
      (when (symbolp (car form))
        (let ((place (gethash (car form) *clyc-api-tv-position*)))
          (when place
            (let ((tv (nth place (cdr form))))
              (when (or (stringp tv) (numberp tv))
                (error "~s is not a truth value." tv))))))
      (dolist (part form)
        (clyc-check-api-truth-values part)))))

(defun clyc-check-api-arity (request)
  (when (and (consp request) (symbolp (car request)) (listp (cdr request))
             (null (cdr (last request))))
    (let ((arity (gethash (car request) *clyc-api-arity*))
          (given (length (cdr request))))
      (when (and arity
                 (or (< given (car arity))
                     (and (cdr arity) (> given (cdr arity)))))
        (error "Cannot make an arity ~d function from #<Function ~a> {req=~d ...}"
               given (car request) (car arity))))))

(defun cyc-api-eval (api-request)
  "[Cyc] Evaluate API-REQUEST under the evaluation assumptions of the CYC-API server"
  (if *eval-in-api?*
      (missing-larkc 10828)
      ;; [Clyc] *CLYC-API-REQUEST?*: see the end of ke.lisp
      (let ((*clyc-api-request?* t))
        (declare (special *clyc-api-request?*))
        (clyc-check-api-arity api-request)
        (clyc-check-api-truth-values api-request)
        (eval-in-api-subl-eval (clyc-api-expand-backquotes api-request)))))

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

#|
  Copyright (c) 2019-2020 White Flame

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


(defun evaluatable-function? (function)
  "[Cyc] Admits more than evaluatable-function-p."
  (or (and (fort-p function)
           (evaluatable-function-p function))
      (function-to-arg-function-p function)
      (lambda-function-p function)))

(defun evaluatable-predicate? (predicate &optional mt)
  (and (fort-p predicate)
       (evaluatable-predicate-p predicate mt)))

(defun evaluatable-relation? (relation)
  (with-all-mts
    (or (evaluatable-function? relation)
        (evaluatable-predicate? relation))))

(defun evaluatable-expression? (object)
  ;; [Clyc] A second test here was stripped (30349). It is left out, so any
  ;; formula headed by an evaluatable relation counts.
  (and (el-formula-p object)
       (evaluatable-relation? (formula-operator object))))

(defun evaluation-defn (fort &optional mt)
  (cycl-subl-symbol-symbol (fpred-value-in-relevant-mts fort #$evaluationDefn mt)))

(defparameter *cyc-evaluate-gather-justifications?* nil)

(defparameter *cyc-evaluate-supports* nil)

(defun* cyc-evaluate-gathering-justifications? () (:inline t)
  *cyc-evaluate-gather-justifications?*)

(defun note-evaluation-function-support (relation evaluation-function)
  (declare (ignore relation evaluation-function))
  (when (cyc-evaluate-gathering-justifications?)
    (missing-larkc 30022)))

(defparameter *cyc-evaluate-relation* nil
  "[Cyc] This is bound to the current relation being evaluated.")

(defparameter *cyc-evaluate-some-contextualized-relation?* nil ;; TODO - was set to :UNBOUND in java, but this is used in boolean truth tests?
  "[Cyc] Bound to T when a contextualized relation is evaluated.")

(defun possibly-note-contextualized-evaluatable-relation (relation)
  "[Cyc] Unless we've already found one, check if RELATION is contextualized, and note if it is."
  (or *cyc-evaluate-some-contextualized-relation?*
      (setf *cyc-evaluate-some-contextualized-relation?* (evaluatable-relation-contextualized-p relation))))

(defun cyc-evaluate (expression)
  "[Cyc] Evaluate the evaluatable EXPRESSION and return the result.
A second returned value is T iff the result was valid.
A third returned value is T iff the evaluation included evaluation of a contextualized relation."
  ;; [Clyc] 2026-12-30: an expression nested too deep is not evaluated (see
  ;; CLYC-NESTED-TOO-DEEP?)
  (when (clyc-nested-too-deep? expression)
    (return-from cyc-evaluate (values nil nil nil)))
  (let ((answer nil)
        (unevaluatable nil)
        (contextualized? nil)
        (*cyc-evaluate-some-contextualized-relation?* nil))
    (let ((unevaluatable (catch :unevaluatable
                           (setf answer (cyc-evaluate-internal expression t))
                           (setf contextualized? *cyc-evaluate-some-contextualized-relation?*)
                           ;; Non-caught value
                           nil)))
      (if unevaluatable
          ;; [Clyc] stripped (30334): the result for an expression that could
          ;; not be evaluated. RECONSTRUCTED from the docstring: not valid.
          (values nil nil nil)
          (valid-evaluation answer contextualized?)))))

(defun* valid-evaluation (answer contextualized?) (:inline t)
  (values answer t contextualized?))

(defvar *cyc-evaluate-arg-list* nil
  "[Clyc] The list of evaluated arguments that CYC-EVALUATE-INTERNAL is passing
as one argument to the function of a relation with no fixed arity.")

(defun cyc-evaluate-internal (formula consider-expansion?)
  (let ((relation (formula-operator formula)))
    (unless (evaluatable-relation? relation)
      ;; [Clyc] stripped (30342, and 30343, 30344 and 4358 below): the failure
      ;; cases. RECONSTRUCTED as a throw to :UNEVALUATABLE, which CYC-EVALUATE
      ;; catches.
      (throw :unevaluatable t))
    (let ((evaluation-function (evaluation-function relation)))
      (unless (possibly-cyc-api-function-spec-p evaluation-function)
        ;; [Clyc] A stripped test (8857) allowed a relation with an expansion
        ;; here instead of a function; that case is not supported.
        (throw :unevaluatable t))
      (let* ((input-args (formula-args formula))
             (args (cyc-evaluate-args input-args))
             (answer nil))
        (possibly-note-contextualized-evaluatable-relation relation)
        (if (possibly-cyc-api-function-spec-p evaluation-function)
            (progn
              (let ((*cyc-evaluate-relation* relation))
                (let ((arity (evaluation-arity relation)))
                  (if (not arity)
                      ;; [Clyc] the list is marked as the argument list
                      ;; for ARITHMETIC-ARGS
                      (let ((*cyc-evaluate-arg-list* args))
                        (setf answer (possibly-cyc-api-funcall-1 evaluation-function args)))
                      (progn
                        (unless (= arity (length args))
                          (throw :unevaluatable t))
                        ;; [Clyc] stripped (10864): the call with spread arguments
                        (setf answer (apply #'possibly-cyc-api-funcall evaluation-function args))))))
              ;; [Clyc] When an argument was itself evaluated the original noted
              ;; that differently (stripped, 30337); the same note is used here.
              (note-evaluation-function-support relation evaluation-function)
              answer)
            (throw :unevaluatable t))))))

(defun* cyc-evaluate-args (args) (:inline t)
  "[Cyc] Recursively evaluate any evaluatable ARGS."
  (mapcar #'cyc-evaluate-arg args))

(defun* cyc-evaluate-arg (input-arg) (:inline t)
  (cyc-evaluate-if-evaluatable input-arg t))

(defun cyc-evaluate-if-evaluatable (expression &optional consider-expansion?)
  "[Cyc] Recursively evaluate EXPRESSION if needed."
  (if (not (evaluatable-expression? expression))
      expression
      (let ((evaluated-expression nil))
        (let ((*cyc-evaluate-gather-justifications?* nil))
          (setf evaluated-expression (cyc-evaluate-internal expression consider-expansion?)))
        ;; [Clyc] stripped (30335); RECONSTRUCTED as returning the value.
        evaluated-expression)))

(defun evaluation-function (relation)
  (cond
    ((fort-p relation) (cached-evaluation-function relation))
    ((function-to-arg-function-p relation) 'cyc-function-to-arg) ;; TODO - symbol for function?
    ((lambda-function-p relation) 'cyc-lambda))) ;; TODO - symbol for function?

(defun evaluation-arity (relation)
  "[Cyc] Return the expected evaluation arity for RELATION."
  (cond
    ((fort-p relation) (arity relation))
    ;; [Clyc] was (missing-larkc 29793): one place of the predicate is the value
    ((function-to-arg-function-p relation)
     (let ((arity (arity (nat-arg2 relation))))
       (and (integerp arity) (1- arity))))
    ((lambda-function-p relation) (missing-larkc 30575))))

(defun-cached cached-evaluation-function (relation)
    (:initial-size 10
     :clear-when :hl-store-modified)
  (with-all-mts
    (evaluation-defn relation)))

(defun function-to-arg-function-p (object)
  (and (el-formula-with-operator-p object #$FunctionToArg)
       (formula-arity= object 2)
       (integerp (nat-arg1 object))
       ;; [Clyc] was (missing-larkc 29794). ASSUMPTION: the second argument
       ;; names a predicate.
       (fort-p (nat-arg2 object))
       t))

;; [Clyc] NEW; named by evaluation-function and never defined.
;; ((#$FunctionToArg N P) A1 ...) is the one value V for which P holds of the
;; arguments with V put in at place N (the server: steps-test.sh funscen).
(defun cyc-function-to-arg (&rest args)
  (let* ((relation *cyc-evaluate-relation*)
         (argnum (nat-arg1 relation))
         (predicate (nat-arg2 relation))
         (variable (intern "?FUNCTION-TO-ARG-VALUE" :clyc))
         (sentence (cons predicate
                         (append (subseq args 0 (min (1- argnum) (length args)))
                                 (list variable)
                                 (nthcdr (1- argnum) args))))
         (values (remove-duplicates
                  (loop for answer in (ignore-errors
                                       (new-cyc-query sentence *mt*
                                                      '(:max-transformation-depth 0)))
                        for pair = (assoc variable answer)
                        when pair collect (cdr pair))
                  :test #'equal)))
    ;; a place can have a named value and a function term for it besides,
    ;; (bornIn ann rome) and (BirthFn ann): the server gives the named one
    (when (and (rest values) (singleton? (remove-if #'consp values)))
      (setf values (remove-if #'consp values)))
    (if (singleton? values)
        (first values)
        (throw :unevaluatable t))))


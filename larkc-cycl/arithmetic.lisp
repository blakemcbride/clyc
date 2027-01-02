#|
  Copyright (c) 2019-2026 White Flame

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

;;; [Clyc] LarKC did not ship this file. The functions here are NEW: they are
;;; the #$evaluationDefn functions that the KB names for arithmetic, numeric
;;; comparison and simple list and string operations, over plain numbers and
;;; over quantities with units and ranges ((#$Meter 2), (#$Meter 1 3)), which
;;; Cyc handles in its stripped extended-numbers code.
;;;
;;; A relation of fixed arity is called with its arguments spread, and one of
;;; variable arity with a single list, so each function takes either.

(defun throw-unevaluatable ()
  (throw :unevaluatable t))

(defun arithmetic-result (number)
  "Cyc gives an integer where an exact result is whole and a float otherwise."
  (cond ((integerp number) number)
        ((and (rationalp number) (= 1 (denominator number))) (numerator number))
        ((rationalp number) (coerce number 'double-float))
        ;; [Clyc] a float stays a float, as on the server: (#$PlusFn 5.0 1) is
        ;; 6.0 and (#$evaluate 6 (#$PlusFn 5.0 1)) is not true (eqfam).  It
        ;; was made an integer when whole.
        (t number)))

;;; Quantities. A quantity is a plain number, (UNIT n) or (UNIT min max), where
;;; UNIT is an instance of #$UnitOfMeasure or a (#$PerFn unit unit) term. Every
;;; quantity is handled as a range; a plain number is a range of #$Unity whose
;;; ends are the same. The rules below are the OpenCyc 4.0 server's, found by
;;; asking it (tools/tests/answers-test.sh evaluate): only equal units combine, since the
;;; OpenCyc KB has no conversion factors the server would use.

(defun arithmetic-args (args)
  "ARGS as passed to an evaluation function, as a flat list of its arguments."
  (let ((only (first args)))
    (if (and (= 1 (length args))
             (listp only)
             ;; [Clyc] 2027-01-02 (forms test numcnt): the very list the
             ;; evaluator passed is the argument list, whatever it starts
             ;; with. Going by its first element alone, (#$TimesFn <reified
             ;; term> 2) was read as one quantity and had no value, and
             ;; (#$TimesFn #$AbstractThing 2) would be (#$AbstractThing 2)
             ;; now that any constant can be a unit.
             (or (and *cyc-evaluate-arg-list* (eq only *cyc-evaluate-arg-list*))
                 (not (fort-p (first only)))))
        only
        args)))

(defvar *units-must-be-declared?* nil
  "[Clyc] T while #$quantitySubsumes or #$quantityIntersects is decided: there
only an instance of #$UnitOfMeasure is a unit. The server denies
(#$quantitySubsumes (#$ArityRelationFn 1 6) (#$ArityRelationFn 2)) and each of
33 joins of a stored (F n) with (#$quantitySubsumes ?Q (F n)), while it
affirms #$greaterThan and #$numericallyEquals for the same terms.")

(defun evaluation-unit-p (object)
  ;; [Clyc] 2027-01-02 (forms test numcnt): any constant counts, as on the
  ;; server, which does not ask whether it is a #$UnitOfMeasure: it gives
  ;; (#$ArityRelationFn 83) for (#$PlusFn (#$ArityRelationFn 6)
  ;; (#$ArityRelationFn 77)), (#$Dog 7) for (#$PlusFn (#$Dog 6) (#$Dog 1)),
  ;; and the same with #$isa, #$TheList and #$BaseKB; 190 joins of a stored
  ;; term such as (#$StringOfLengthFn 8) with an #$evaluate or a comparison
  ;; had no answer here. A reified function term must be a unit as before.
  (cond ((and (constant-p object) (not *units-must-be-declared?*)) t)
        ((fort-p object) (and (isa-in-any-mt? object #$UnitOfMeasure) t))
        ((consp object)
         (or (eq (car object) #$PerFn)
             ;; [Clyc] EXTENSION: a unit with a prefix, ((#$Kilo #$Meter) 2)
             (and (clyc-extension-enabled? :units)
                  (clyc-compound-unit-p object))))))

(defun parse-quantity (object)
  "The unit (NIL for a plain number or #$Unity), minimum and maximum of OBJECT,
or a throw to :UNEVALUATABLE."
  (let ((object (nart-expand object)))
    (cond ((realp object) (values nil object object))
          ((and (consp object)
                (listp (cdr object))
                (member (length object) '(2 3))
                (every #'realp (cdr object))
                (evaluation-unit-p (car object)))
           (let ((unit (if (eq (car object) #$Unity) nil (car object)))
                 (low (second object))
                 (high (or (third object) (second object))))
             (when (> low high) (throw-unevaluatable))
             (values unit low high)))
          (t (throw-unevaluatable)))))

(defun make-quantity (unit low high &optional raw?)
  "RAW? keeps a whole float as a float, as the server does for logarithms and
the trigonometric functions."
  (let ((low (if raw? low (arithmetic-result low)))
        (high (if raw? high (arithmetic-result high))))
    (cond ((and (null unit) (= low high)) low)
          ((= low high) (list (or unit #$Unity) low))
          (t (list (or unit #$Unity) low high)))))

(defun parse-number (object)
  "OBJECT as a plain number: no unit and no range."
  (multiple-value-bind (unit low high) (parse-quantity object)
    (if (and (null unit) (= low high))
        low
        (throw-unevaluatable))))

(defun same-unit-quantities (objects)
  "The common unit of OBJECTS and the lists of their minimums and maximums."
  (let ((unit nil) (lows nil) (highs nil) (first? t))
    (dolist (object objects)
      (multiple-value-bind (u low high) (parse-quantity object)
        (cond (first? (setf unit u first? nil))
              ((equal u unit))
              ;; [Clyc] another unit is converted to the first when the KB
              ;; connects the two: the server gives (#$HoursDuration 1.5)
              ;; for two hours less thirty minutes, and nothing for a
              ;; kilometer plus 500 meters, which OpenCyc does not connect
              ;; (steps-test.sh unitscen)
              (t (let ((factor (and u unit (unit-conversion-factor u unit))))
                   (unless (and factor (plusp factor)) (throw-unevaluatable))
                   (setf low (* low factor) high (* high factor)))))
        (push low lows)
        (push high highs)))
    (values unit (nreverse lows) (nreverse highs))))

(defmacro define-arithmetic-function (name lambda-list &body body)
  "An evaluation function whose arithmetic errors are unevaluatable."
  `(defun ,name (&rest args)
     (handler-case
         (destructuring-bind ,lambda-list (arithmetic-args args)
           ,@body)
       (error () (throw-unevaluatable)))))

(define-arithmetic-function cyc-plus (&rest quantities)
  ;; [Clyc] 2026-12-30 (forms test unifeval): a sum of nothing has no value
  ;; on the server
  (when (null quantities) (throw-unevaluatable))
  (multiple-value-bind (unit lows highs) (same-unit-quantities quantities)
    (make-quantity unit (apply #'+ lows) (apply #'+ highs))))

(define-arithmetic-function cyc-difference (a b)
  (multiple-value-bind (unit lows highs) (same-unit-quantities (list a b))
    (make-quantity unit
                   (- (first lows) (second highs))
                   (- (first highs) (second lows)))))

(defun range-product (low-1 high-1 low-2 high-2)
  (let ((products (list (* low-1 low-2) (* low-1 high-2) (* high-1 low-2) (* high-1 high-2))))
    (values (apply #'min products) (apply #'max products))))

(define-arithmetic-function cyc-times (&rest quantities)
  ;; A unit times a plain number keeps the unit; two units do not multiply.
  (let ((unit nil) (low 1) (high 1))
    (dolist (quantity quantities)
      (multiple-value-bind (u l h) (parse-quantity quantity)
        (when u
          (when unit (throw-unevaluatable))
          (setf unit u))
        (multiple-value-setq (low high) (range-product low high l h))))
    ;; [Clyc] 2026-12-30 (evalall): a product that is nothing is 0, not 0.0
    ;; or -0.0, as on the server ((#$TimesFn 2.5 0) = 0)
    (when (and (floatp low) (zerop low)) (setf low 0))
    (when (and (floatp high) (zerop high)) (setf high 0))
    (make-quantity unit low high)))

(define-arithmetic-function cyc-quotient (a b)
  (multiple-value-bind (unit-a low-a high-a) (parse-quantity a)
    (multiple-value-bind (unit-b low-b high-b) (parse-quantity b)
      (when (<= low-b 0 high-b) (throw-unevaluatable))
      (multiple-value-bind (low high)
          ;; [Clyc] 2026-12-30 (evalall): a plain number is divided, not
          ;; multiplied by the reciprocal: 7 by 2.5 is 2.8, not
          ;; 2.8000000000000003
          (if (and (eql low-a high-a) (eql low-b high-b))
              ;; [Clyc] 2027-01-01 (random arithmetic scenarios oz9, oz13,
              ;; oz15, oz17): a number by itself is 1 on the server, not
              ;; 1.0 (0.5 by 0.5, 2.5 by 2.5), and 0 by a negative decimal
              ;; is 0.0, not -0.0.
              (let ((quotient (cond ((= low-a low-b) 1)
                                    ;; [Clyc] 2027-01-02 (forms test numcnt):
                                    ;; a whole number of 2^24 or more,
                                    ;; divided by anything but 1, gives a
                                    ;; decimal on the server: 16777216 by 2
                                    ;; is 8388608.0 and 16777214 by 2 is
                                    ;; 8388607; 19999999 by 1 is 19999999.
                                    ((and (integerp low-a) (integerp low-b)
                                          (/= low-b 1)
                                          (or (>= (abs low-a) 16777216)
                                              (>= (abs low-b) 16777216)))
                                     (/ (coerce low-a 'double-float) low-b))
                                    (t (/ low-a low-b)))))
                (when (and (floatp quotient) (zerop quotient))
                  (setf quotient (abs quotient)))
                (values quotient quotient))
              (range-product low-a high-a (/ 1 high-b) (/ 1 low-b)))
        (make-quantity (cond ((equal unit-a unit-b) nil)
                             ((null unit-b) unit-a)
                             (t (list #$PerFn (or unit-a #$Unity) unit-b)))
                       low high)))))

(define-arithmetic-function cyc-minus (a)
  (multiple-value-bind (unit low high) (parse-quantity a)
    (make-quantity unit (- high) (- low))))

(define-arithmetic-function cyc-absolute-value (a)
  (multiple-value-bind (unit low high) (parse-quantity a)
    (cond ((>= low 0) (make-quantity unit low high))
          ((<= high 0) (make-quantity unit (- high) (- low)))
          (t (make-quantity unit 0 (max (- low) high))))))

(define-arithmetic-function cyc-modulo (a b)
  (arithmetic-result (mod (parse-number a) (parse-number b))))

(define-arithmetic-function cyc-exponent (a b)
  (let ((base (parse-number a))
        (power (parse-number b)))
    (arithmetic-result (if (integerp power)
                           (expt base power)
                           (let ((result (expt (coerce base 'double-float)
                                               (coerce power 'double-float))))
                             (if (realp result) result (throw-unevaluatable)))))))

(define-arithmetic-function cyc-logarithm (a b)
  ;; (#$LogarithmFn NUMBER BASE). The result is always a float.
  (let ((number (parse-number a))
        (base (parse-number b)))
    ;; [Clyc] 2026-12-30 (evalall 214): to the base 0 the server gives 0.0
    (when (and (plusp number) (zerop base))
      (return-from cyc-logarithm 0.0d0))
    (unless (and (plusp number) (plusp base) (/= base 1)) (throw-unevaluatable))
    (log (coerce number 'double-float) (coerce base 'double-float))))

(defmacro define-rounding-function (name function)
  `(define-arithmetic-function ,name (a)
     (multiple-value-bind (unit low high) (parse-quantity a)
       (make-quantity unit (,function low) (,function high)))))

(define-rounding-function cyc-round-down floor)
(define-rounding-function cyc-round-up ceiling)
(define-rounding-function cyc-round-closest round)
(define-rounding-function cyc-round-truncate truncate)

;;; Comparison. A range is greater than another when all of it is.

;; Two quantities in different units are compared when the KB connects the
;; units with #$unitMultiplicationFactor: the server says 90 minutes is more
;; than an hour (steps-test.sh numscen). It has no factor between grams and
;; kilograms in OpenCyc, and says nothing there; neither does this.
(defun comparable-quantities (a b)
  "As SAME-UNIT-QUANTITIES of A and B, with B converted to the unit of A."
  (multiple-value-bind (unit-a low-a high-a) (parse-quantity a)
    (multiple-value-bind (unit-b low-b high-b) (parse-quantity b)
      (if (equal unit-a unit-b)
          (values unit-a (list low-a low-b) (list high-a high-b))
          (let ((factor (and unit-a unit-b
                             (unit-conversion-factor unit-b unit-a))))
            (unless (and factor (plusp factor)) (throw-unevaluatable))
            (values unit-a
                    (list low-a (* low-b factor))
                    (list high-a (* high-b factor))))))))

(defmacro define-arithmetic-predicate (name (low-1 high-1 low-2 high-2) &body body)
  `(define-arithmetic-function ,name (a b)
     (multiple-value-bind (unit lows highs) (comparable-quantities a b)
       (declare (ignore unit))
       (let ((,low-1 (first lows)) (,high-1 (first highs))
             (,low-2 (second lows)) (,high-2 (second highs)))
         (declare (ignorable ,low-1 ,high-1 ,low-2 ,high-2))
         (and (progn ,@body) t)))))

(define-arithmetic-predicate cyc-greater-than (low-1 high-1 low-2 high-2)
  (> low-1 high-2))
(define-arithmetic-predicate cyc-greater-than-or-equal-to (low-1 high-1 low-2 high-2)
  (>= low-1 high-2))
(define-arithmetic-predicate cyc-less-than (low-1 high-1 low-2 high-2)
  (< high-1 low-2))
(define-arithmetic-predicate cyc-less-than-or-equal-to (low-1 high-1 low-2 high-2)
  (<= high-1 low-2))
(define-arithmetic-predicate cyc-numerically-equal (low-1 high-1 low-2 high-2)
  (and (= low-1 low-2) (= high-1 high-2)))
(define-arithmetic-function cyc-quantity-subsumes (a b)
  (multiple-value-bind (unit lows highs)
      (let ((*units-must-be-declared?* t)) (comparable-quantities a b))
    (declare (ignore unit))
    (and (<= (first lows) (second lows)) (<= (second highs) (first highs)))))
(define-arithmetic-function cyc-quantity-intersects (a b)
  (multiple-value-bind (unit lows highs)
      (let ((*units-must-be-declared?* t)) (comparable-quantities a b))
    (declare (ignore unit))
    (and (<= (first lows) (second highs)) (<= (second lows) (first highs)))))

(define-arithmetic-function cyc-min-quant-value (a)
  (multiple-value-bind (unit low high) (parse-quantity a)
    (declare (ignore high))
    (make-quantity unit low low)))

(define-arithmetic-function cyc-max-quant-value (a)
  (multiple-value-bind (unit low high) (parse-quantity a)
    (declare (ignore low))
    (make-quantity unit high high)))

;; The server returns its argument unchanged for these two.
(define-arithmetic-function cyc-min-range (a)
  (multiple-value-bind (unit low high) (parse-quantity a)
    (make-quantity unit low high)))

;; [Clyc] 2026-12-30 (forms test evalall): with several arguments
;; #$MaxRangeFn is the range that covers them all, (#$MaxRangeFn 3 7 2.5) =
;; (#$Unity 2.5 7); one argument comes back as it is.
(define-arithmetic-function cyc-max-range (a &rest more)
  (if (null more)
      (multiple-value-bind (unit low high) (parse-quantity a)
        (make-quantity unit low high))
      (multiple-value-bind (unit lows highs) (same-unit-quantities (cons a more))
        (list (or unit #$Unity) (apply #'min lows) (apply #'max highs)))))

;;; Functions over a set or list: (#$Maximum SET FUNCTION) applies FUNCTION to
;;; each member and combines the results.

(defun collection-items (collection)
  "The members of a written-out set or list, or of a set given by a
condition, (#$TheSetOf ?X <sentence>), whose sentence is asked in the
microtheory of the question. An empty one cannot be evaluated (the server
gives no value for the sum or the greatest of nothing)."
  (let* ((collection (nart-expand collection))
         (items (cond ((not (consp collection)) nil)
                      ((member (car collection) (list #$TheSet #$TheList))
                       (cdr collection))
                      ((member (car collection) (list #$TheSetOf #$TheCollectionOf))
                       (the-set-of-elements-by-query collection *mt*)))))
    (or items (throw-unevaluatable))))

(defun apply-unary-function-term (function item)
  "The value of FUNCTION for ITEM: #$IdentityFn, a (#$Lambda (?X) <body>), or
an evaluatable function."
  (cond ((eq function #$IdentityFn) item)
        ((and (consp function)
              (eq (car function) #$Lambda)
              (= 3 (length function))
              (consp (second function))
              (null (cdr (second function))))
         (let ((body (subst item (first (second function)) (third function)
                            :test #'equal)))
           (if (consp body)
               (multiple-value-bind (value valid?) (cyc-evaluate body)
                 (if valid? value (throw-unevaluatable)))
               body)))
        (t (multiple-value-bind (value valid?) (cyc-evaluate (list function item))
             (if valid? value (throw-unevaluatable))))))

(defun collection-values (collection function)
  (mapcar (lambda (item) (apply-unary-function-term function item))
          (collection-items collection)))

(define-arithmetic-function cyc-plus-all (collection function)
  (multiple-value-bind (unit lows highs)
      (same-unit-quantities (collection-values collection function))
    (make-quantity unit (apply #'+ lows) (apply #'+ highs))))

(define-arithmetic-function cyc-times-all (collection function)
  (apply #'cyc-times (collection-values collection function)))

(define-arithmetic-function cyc-average (collection function)
  (multiple-value-bind (unit lows highs)
      (same-unit-quantities (collection-values collection function))
    (make-quantity unit
                   (/ (apply #'+ lows) (length lows))
                   (/ (apply #'+ highs) (length highs)))))

(defun sorted-collection-values (collection function)
  "The values, smallest first; they must share a unit."
  (let ((values (collection-values collection function)))
    ;; compared in the first one's unit, returned as they were given
    (multiple-value-bind (unit lows) (same-unit-quantities values)
      (declare (ignore unit))
      (mapcar #'car (sort (mapcar #'cons values lows) #'< :key #'cdr)))))

(define-arithmetic-function cyc-maximum (collection function)
  (car (last (sorted-collection-values collection function))))

(define-arithmetic-function cyc-minimum (collection function)
  (first (sorted-collection-values collection function)))

(define-arithmetic-function cyc-median (collection function)
  (let* ((sorted (sorted-collection-values collection function))
         (n (length sorted)))
    (if (oddp n)
        (nth (floor n 2) sorted)
        (cyc-quotient (cyc-plus (nth (1- (floor n 2)) sorted) (nth (floor n 2) sorted)) 2))))

;;; Trigonometry. An angle is (#$Radian n); the result is always a float.

(defun parse-radians (object)
  (multiple-value-bind (unit low high) (parse-quantity object)
    (if (and (eq unit #$Radian) (= low high))
        (coerce low 'double-float)
        (throw-unevaluatable))))

(defmacro define-trigonometric-function (name (angle) form)
  `(define-arithmetic-function ,name (a)
     (let ((,angle (parse-radians a)))
       ,form)))

(define-trigonometric-function cyc-sine (x) (sin x))
(define-trigonometric-function cyc-cosine (x) (cos x))
(define-trigonometric-function cyc-tangent (x) (tan x))
(define-trigonometric-function cyc-cosecant (x) (/ 1 (sin x)))
(define-trigonometric-function cyc-secant (x) (/ 1 (cos x)))
(define-trigonometric-function cyc-cotangent (x) (/ 1 (tan x)))

(defmacro define-inverse-trigonometric-function (name (number) form)
  `(define-arithmetic-function ,name (a)
     (let* ((,number (coerce (parse-number a) 'double-float))
            (result ,form))
       ;; Outside the function's domain the server answers (#$Radian NaN NaN);
       ;; here that is unevaluatable.
       (if (realp result)
           (list #$Radian result)
           (throw-unevaluatable)))))

(define-inverse-trigonometric-function cyc-arc-sine (x) (asin x))
(define-inverse-trigonometric-function cyc-arc-cosine (x) (acos x))
(define-inverse-trigonometric-function cyc-arc-tangent (x) (atan x))
(define-inverse-trigonometric-function cyc-arc-cosecant (x) (asin (/ 1 x)))
(define-inverse-trigonometric-function cyc-arc-secant (x) (acos (/ 1 x)))
(define-inverse-trigonometric-function cyc-arc-cotangent (x) (atan (/ 1 x)))

;;; Lists. An EL list is (#$TheList item ...); a set is (#$TheSet item ...).

(defun arithmetic-el-list-items (object)
  ;; [Clyc] #$TheEmptyList is a list too: the server answers
  ;; (#$lengthOfList #$TheEmptyList ?N) with 0 by evaluation (supfam)
  (cond ((and (consp object) (eq (car object) #$TheList)) (cdr object))
        ((eq object #$TheEmptyList) nil)
        (t (throw-unevaluatable))))

(defun cyc-list-length (&rest args)
  (length (arithmetic-el-list-items (first args))))

(defun cyc-list-first (&rest args)
  (let ((items (arithmetic-el-list-items (first args))))
    (if items (first items) (throw-unevaluatable))))

(defun cyc-list-last (&rest args)
  (let ((items (arithmetic-el-list-items (first args))))
    (if items (car (last items)) (throw-unevaluatable))))

(defun cyc-list-nth (&rest args)
  "(#$NthInListFn LIST N), counting from 1."
  (destructuring-bind (list n) (arithmetic-args args)
    (let ((items (arithmetic-el-list-items list)))
      (if (and (integerp n) (<= 1 n (length items)))
          (nth (1- n) items)
          (throw-unevaluatable)))))

(defun cyc-list-concatenate (&rest args)
  ;; [Clyc] 2026-12-30: nothing joined is #$TheEmptyList, as on the server
  (let ((items (loop for list in (arithmetic-args args)
                     append (arithmetic-el-list-items list))))
    (if items (cons #$TheList items) #$TheEmptyList)))

;;; Strings

(defun cyc-concatenate-strings (&rest args)
  (let ((strings (arithmetic-args args)))
    (unless (every #'stringp strings) (throw-unevaluatable))
    (apply #'concatenate 'string strings)))

(defun cyc-length (&rest args)
  (let ((string (first args)))
    (if (stringp string) (length string) (throw-unevaluatable))))

(defun cyc-integer-to-string (&rest args)
  (let ((integer (first args)))
    (if (integerp integer) (princ-to-string integer) (throw-unevaluatable))))

;; [Clyc] 2027-01-01 (apisweep3): the one argument as it is, a list too
;; (the server gives (1 2 3) for it; its first number was given here).
(defun cyc-identity (arg)
  arg)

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
;;; comparison and simple list and string operations. They work on plain
;;; numbers only; quantities with units (#$Meter and so on), which Cyc handles
;;; in its stripped extended-numbers code, make them throw :UNEVALUATABLE.
;;;
;;; A relation of fixed arity is called with its arguments spread, and one of
;;; variable arity with a single list, so each function takes either.

(defun throw-unevaluatable ()
  (throw :unevaluatable t))

(defun arithmetic-args (args)
  "ARGS as passed to an evaluation function, as a flat list of its arguments."
  (if (and (= 1 (length args)) (listp (first args)))
      (first args)
      args))

(defun arithmetic-numbers (args)
  "The arguments as numbers, or a throw to :UNEVALUATABLE."
  (let ((numbers (arithmetic-args args)))
    (unless (every #'realp numbers)
      (throw-unevaluatable))
    numbers))

(defun arithmetic-result (number)
  "Cyc gives an integer where the result is whole and a float otherwise."
  (cond ((integerp number) number)
        ((and (rationalp number) (= 1 (denominator number))) (numerator number))
        ((rationalp number) (coerce number 'double-float))
        ((and (floatp number) (= number (ffloor number)) (< (abs number) 1d15))
         (truncate number))
        (t number)))

(defmacro define-arithmetic-function (name (numbers-var) &body body)
  `(defun ,name (&rest args)
     (let ((,numbers-var (arithmetic-numbers args)))
       (handler-case (arithmetic-result (progn ,@body))
         (arithmetic-error () (throw-unevaluatable))))))

(defmacro define-arithmetic-predicate (name (numbers-var) &body body)
  `(defun ,name (&rest args)
     (let ((,numbers-var (arithmetic-numbers args)))
       (and (progn ,@body) t))))

(define-arithmetic-function cyc-plus (numbers) (apply #'+ numbers))
(define-arithmetic-function cyc-plus-all (numbers) (apply #'+ numbers))
(define-arithmetic-function cyc-times (numbers) (apply #'* numbers))
(define-arithmetic-function cyc-difference (numbers)
  (unless (= 2 (length numbers)) (throw-unevaluatable))
  (- (first numbers) (second numbers)))
(define-arithmetic-function cyc-minus (numbers)
  (unless (= 1 (length numbers)) (throw-unevaluatable))
  (- (first numbers)))
(define-arithmetic-function cyc-quotient (numbers)
  (unless (= 2 (length numbers)) (throw-unevaluatable))
  (/ (first numbers) (second numbers)))
(define-arithmetic-function cyc-modulo (numbers)
  (unless (= 2 (length numbers)) (throw-unevaluatable))
  (mod (first numbers) (second numbers)))
(define-arithmetic-function cyc-absolute-value (numbers)
  (unless (= 1 (length numbers)) (throw-unevaluatable))
  (abs (first numbers)))
(define-arithmetic-function cyc-maximum (numbers)
  (unless numbers (throw-unevaluatable))
  (apply #'max numbers))
(define-arithmetic-function cyc-minimum (numbers)
  (unless numbers (throw-unevaluatable))
  (apply #'min numbers))
(define-arithmetic-function cyc-average (numbers)
  (unless numbers (throw-unevaluatable))
  (/ (apply #'+ numbers) (length numbers)))
(define-arithmetic-function cyc-exponent (numbers)
  (unless (= 2 (length numbers)) (throw-unevaluatable))
  (expt (first numbers) (second numbers)))
(define-arithmetic-function cyc-logarithm (numbers)
  (unless (and (= 1 (length numbers)) (plusp (first numbers))) (throw-unevaluatable))
  (log (coerce (first numbers) 'double-float)))

(define-arithmetic-predicate cyc-greater-than (numbers)
  (and (= 2 (length numbers)) (> (first numbers) (second numbers))))
(define-arithmetic-predicate cyc-greater-than-or-equal-to (numbers)
  (and (= 2 (length numbers)) (>= (first numbers) (second numbers))))
(define-arithmetic-predicate cyc-less-than (numbers)
  (and (= 2 (length numbers)) (< (first numbers) (second numbers))))
(define-arithmetic-predicate cyc-less-than-or-equal-to (numbers)
  (and (= 2 (length numbers)) (<= (first numbers) (second numbers))))
(define-arithmetic-predicate cyc-numerically-equal (numbers)
  (and (= 2 (length numbers)) (= (first numbers) (second numbers))))

;;; Lists. An EL list is (#$TheList item ...); a set is (#$TheSet item ...).

(defun arithmetic-el-list-items (object)
  (if (and (consp object) (eq (car object) #$TheList))
      (cdr object)
      (throw-unevaluatable)))

(defun cyc-list-length (&rest args)
  (length (arithmetic-el-list-items (first (arithmetic-args args)))))

(defun cyc-list-first (&rest args)
  (let ((items (arithmetic-el-list-items (first (arithmetic-args args)))))
    (if items (first items) (throw-unevaluatable))))

(defun cyc-list-last (&rest args)
  (let ((items (arithmetic-el-list-items (first (arithmetic-args args)))))
    (if items (car (last items)) (throw-unevaluatable))))

(defun cyc-list-nth (&rest args)
  "(#$NthInListFn LIST N), counting from 1."
  (destructuring-bind (list n) (arithmetic-args args)
    (let ((items (arithmetic-el-list-items list)))
      (if (and (integerp n) (<= 1 n (length items)))
          (nth (1- n) items)
          (throw-unevaluatable)))))

(defun cyc-list-concatenate (&rest args)
  (cons #$TheList
        (loop for list in (arithmetic-args args)
              append (arithmetic-el-list-items list))))

;;; Strings

(defun cyc-concatenate-strings (&rest args)
  (let ((strings (arithmetic-args args)))
    (unless (every #'stringp strings) (throw-unevaluatable))
    (apply #'concatenate 'string strings)))

(defun cyc-length (&rest args)
  (let ((string (first (arithmetic-args args))))
    (if (stringp string) (length string) (throw-unevaluatable))))

(defun cyc-integer-to-string (&rest args)
  (let ((integer (first (arithmetic-args args))))
    (if (integerp integer) (princ-to-string integer) (throw-unevaluatable))))

(defun cyc-identity (&rest args)
  (first (arithmetic-args args)))

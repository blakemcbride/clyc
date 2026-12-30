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

;;; [Clyc] LarKC did not ship this file. These modules are NEW:
;;; (#$integerBetween LOW N HIGH) holds for the integers N with LOW <= N <= HIGH.

(defparameter *integer-between-unify-max* 10000
  "The largest range that (#$integerBetween LOW ?N HIGH) will enumerate.")

(defun removal-integer-between-check-expand (asent &optional sense)
  (declare (ignore sense))
  (destructuring-bind (low n high) (formula-args asent)
    (when (and (integerp low) (integerp n) (integerp high) (<= low n high))
      ;; [Clyc] 2026-12-30 (countforms test rulesweep1 line 172): the
      ;; server's support is (:CODE (#$integerBetween 1 1 2) #$BaseKB
      ;; :TRUE-MON), as a deduction of the KB's rule for the quoted
      ;; arguments of the logical connectives shows. This gave an :EVAL
      ;; support in #$InferencePSC.
      (removal-add-node (make-hl-support :code asent #$BaseKB :true-mon))))
  nil)

(defun removal-integer-between-unify-cost (asent &optional sense)
  (declare (ignore sense))
  (let ((low (atomic-sentence-arg1 asent))
        (high (atomic-sentence-arg3 asent)))
    (if (and (integerp low) (integerp high))
        (max 0 (1+ (- high low)))
        0)))

(defun removal-integer-between-unify-expand (asent &optional sense)
  (declare (ignore sense))
  (destructuring-bind (low n high) (formula-args asent)
    (when (and (integerp low) (integerp high)
               (<= (- high low) *integer-between-unify-max*))
      (loop for i from low to high
            do (multiple-value-bind (v-bindings unify-justification)
                   (term-unify n i t t)
                 (when v-bindings
                   (removal-add-node (make-hl-support :code (list #$integerBetween low i high)
                                                      #$BaseKB :true-mon)
                                     v-bindings
                                     unify-justification))))))
  nil)

(toplevel
  (inference-removal-module :removal-integer-between-check
    (list :sense :pos
          :predicate #$integerBetween
          :required-pattern (list #$integerBetween :fully-bound :fully-bound :fully-bound)
          :cost-expression '*hl-module-check-cost*
          :completeness :complete
          :expand 'removal-integer-between-check-expand
          :documentation "(#$integerBetween <integer> <integer> <integer>)"
          :example "(#$integerBetween 1 2 3)")))

(toplevel
  (inference-removal-module :removal-integer-between-unify
    (list :sense :pos
          :predicate #$integerBetween
          :required-pattern (list #$integerBetween :fully-bound :not-fully-bound :fully-bound)
          :cost 'removal-integer-between-unify-cost
          :completeness :complete
          :expand 'removal-integer-between-unify-expand
          :documentation "(#$integerBetween <integer> <not fully-bound> <integer>)"
          :example "(#$integerBetween 1 ?N 3)")))

;; The negation, for three integers of which the middle one is outside.
(defun removal-integer-between-neg-expand (asent &optional sense)
  (declare (ignore sense))
  (destructuring-bind (low n high) (formula-args asent)
    (when (and (integerp low) (integerp n) (integerp high) (not (<= low n high)))
      (removal-add-node (make-eval-support (make-negation asent)))))
  nil)

(toplevel
  (inference-removal-module :removal-integer-between-neg
    (list :sense :neg
          :predicate #$integerBetween
          :required-pattern (list #$integerBetween :fully-bound :fully-bound :fully-bound)
          :cost-expression '*hl-module-check-cost*
          :completeness :complete
          :expand 'removal-integer-between-neg-expand
          :documentation "(#$not (#$integerBetween <integer> <integer> <integer>))"
          :example "(#$not (#$integerBetween 1 5 3))")))

(toplevel
  (register-solely-specific-removal-module-predicate #$integerBetween))

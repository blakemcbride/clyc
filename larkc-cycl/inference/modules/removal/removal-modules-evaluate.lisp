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

;;; [Clyc] LarKC did not ship this file. This module is NEW:
;;; (#$evaluate <anything> <fully-bound expression>) evaluates the expression
;;; with CYC-EVALUATE and unifies the result with the first argument.

(defparameter *default-evaluate-cost* 1)

(defun removal-evaluate-expand (asent &optional sense)
  (declare (ignore sense))
  (let ((result-arg (atomic-sentence-arg1 asent))
        (expression (atomic-sentence-arg2 asent)))
    (multiple-value-bind (answer valid? contextualized?)
        (cyc-evaluate expression)
      (when valid?
        ;; [Clyc] two floats of different precision that are the same number
        ;; (2.5 as read and 2.5d0 as computed) are the same answer
        (when (and (floatp result-arg) (floatp answer) (= result-arg answer))
          (setf answer result-arg))
        (multiple-value-bind (v-bindings unify-justification)
            (term-unify result-arg answer t t)
          (when v-bindings
            (removal-add-node (make-eval-support (list #$evaluate answer expression) contextualized?)
                              v-bindings
                              unify-justification))))))
  nil)

(toplevel
  (inference-removal-module :removal-evaluate
    (list :sense :pos
          :predicate #$evaluate
          :required-pattern (list #$evaluate :anything :fully-bound)
          :cost-expression '*default-evaluate-cost*
          :completeness :complete
          :expand 'removal-evaluate-expand
          :documentation "(#$evaluate <anything> <fully-bound>)"
          :example "(#$evaluate ?SUM (#$PlusFn 1 2))")))

;; [Clyc] (#$not (#$evaluate 3 (#$PlusFn 1 1))): true when the expression
;; has a value and it is another one, as on the server (steps-test.sh metafam).
(defun removal-evaluate-neg-expand (asent &optional sense)
  (declare (ignore sense))
  (multiple-value-bind (answer valid? contextualized?)
      (cyc-evaluate (atomic-sentence-arg2 asent))
    (when (and valid?
               (not (term-unify (atomic-sentence-arg1 asent) answer t t)))
      (removal-add-node (make-eval-support (make-negation asent) contextualized?))))
  nil)

(toplevel
  (inference-removal-module :removal-evaluate-neg
    (list :sense :neg
          :predicate #$evaluate
          :required-pattern (list #$evaluate :fully-bound :fully-bound)
          :cost-expression '*default-evaluate-cost*
          :completeness :complete
          :expand 'removal-evaluate-neg-expand
          :documentation "(#$not (#$evaluate <fully-bound> <fully-bound>))"
          :example "(#$not (#$evaluate 3 (#$PlusFn 1 1)))")))

(toplevel
  (register-solely-specific-removal-module-predicate #$evaluate))

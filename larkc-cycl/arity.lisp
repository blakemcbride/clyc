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


(deflexical *kb-arity-table-equality-test* #'eq
  "[Cyc] The equality test used for the KB arity tables.")

(defglobal *kb-arity-table* nil)

;; (defun initialize-arity-table () ...) -- commented declaration, no body

(defun* arity-lookup (relation) (:inline t)
  (declare (type fort-p relation))
  (gethash relation *kb-arity-table*))

(defun* set-arity (relation arity) (:inline t)
  (declare (type fort-p relation))
  (setf (gethash relation *kb-arity-table*) arity))

(defun* rem-arity (relation) (:inline t)
  (remhash relation *kb-arity-table*)
  relation)

(defun arity (relation)
  "[Cyc] Return the arity for relation constant RELATION."
  (cond
    ((fort-p relation) (arity-lookup relation))
    ;; [Clyc] the three cases were stripped (10320, 30572, 30574). A
    ;; relation given by a function term has the arity of its NART, when
    ;; there is one; a #$Kappa or #$Lambda has as many places as variables.
    ((reifiable-nat? relation #'cyc-var? *anect-mt*)
     (let ((nart (ignore-errors (find-nart relation))))
       (and nart (arity-lookup nart))))
    ((kappa-predicate-p relation)
     (and (consp (second relation)) (length (second relation))))
    ((lambda-function-p relation)
     (and (consp (second relation)) (length (second relation))))
    ;; [Clyc] 2026-12-28 (lamfam), ASSUMPTION: a (#$FunctionToArg N PRED)
    ;; term takes one argument (the server has it as a #$UnaryFunction; its
    ;; answer to an #$arity question is an unnamed #$RelationAllExistsFn term)
    ((and (consp relation) (eq (car relation) #$FunctionToArg)
          (proper-list-p relation) (= 3 (length relation)))
     1)))

;; (defun arity-robust (relation) ...) -- commented declaration, no body
;; (defun initialize-all-arities () ...) -- commented declaration, no body
;; (defun initialize-arities () ...) -- commented declaration, no body
;; (defun initialize-arity-from-assertion (assertion) ...) -- commented declaration, no body
;; (defun initialize-arity-for-relation (relation) ...) -- commented declaration, no body
;; (defun initialize-arity-for-relation-guts (relation arity) ...) -- commented declaration, no body

(defun* possibly-simplify-arity (arity) (:inline t)
  arity)

(defun maybe-add-arity-for-relation (relation arity)
  (declare (type integer arity))
  (setf arity (possibly-simplify-arity arity))
  (let ((arity-in-table (arity relation)))
    (when (and arity-in-table
               (not (eql arity-in-table arity)))
      (error "Trying to overload arity for ~a from ~a to ~a" relation arity-in-table arity))
    (set-arity relation arity)
    arity))

(defun maybe-remove-arity-for-relation (relation arity)
  (let ((dont-remove nil)
        (other-arity nil)
        (pred-var #$arity))
    (kmu-do-index-iteration (assertion gaf-arg (relation 1 pred-var) (:gaf :true nil)
                                       :done-place dont-remove)
      (let ((asserted-arity (gaf-arg2 assertion)))
        (if (= arity asserted-arity)
            (setf dont-remove (assertion-still-there? assertion :true))
            (setf other-arity asserted-arity))))
    (unless dont-remove
      (rem-arity relation))
    (when other-arity
      (set-arity relation other-arity))
    relation))

(defglobal *kb-arity-min-table* nil)

;; (defun initialize-arity-min-table () ...) -- commented declaration, no body

(defun* arity-min-lookup (relation) (:inline t)
  (declare (type fort-p relation))
  (gethash relation *kb-arity-min-table*))

;; (defun set-arity-min (relation arity-min) ...) -- commented declaration, no body
;; (defun rem-arity-min (relation) ...) -- commented declaration, no body

(defun arity-min (relation)
  "[Cyc] Return the arity-min for RELATION."
  (or (arity-min-int relation)
      0))

(defun arity-min-int (relation)
  (cond
    ((fort-p relation)
     ;; [Clyc] stripped (12071), by its place INITIALIZE-ARITY-MIN-FOR-RELATION.
     ;; RECONSTRUCTED as for the maximum below: read the value from the KB
     ;; and record it. A relation with no #$arityMin has none.
     (or (arity-min-lookup relation)
         (let ((arity-min (fpred-value-in-any-mt relation #$arityMin)))
           (when (integerp arity-min)
             (when (hash-table-p *kb-arity-min-table*)
               (setf (gethash relation *kb-arity-min-table*) arity-min))
             arity-min))))

    ((reifiable-nat? relation #'cyc-var? *anect-mt*)
     nil))) ; [Clyc] the stripped case (10321), for a function term, gives none

;; (defun initialize-min-arities () ...) -- commented declaration, no body
;; (defun initialize-arity-min-from-assertion (assertion) ...) -- commented declaration, no body
;; (defun initialize-arity-min-for-relation (relation) ...) -- commented declaration, no body
;; (defun initialize-arity-min-for-relation-guts (relation arity-min) ...) -- commented declaration, no body
;; (defun maybe-add-arity-min-for-relation (relation arity-min) ...) -- commented declaration, no body
;; (defun maybe-remove-arity-min-for-relation (relation) ...) -- commented declaration, no body
;; (defun min-arity (relation) ...) -- commented declaration, no body

(defglobal *kb-arity-max-table* nil)

;; (defun initialize-arity-max-table () ...) -- commented declaration, no body

(defun* arity-max-lookup (relation) (:inline t)
  (declare (type fort-p relation))
  (gethash relation *kb-arity-max-table*))

;; (defun set-arity-max (relation arity-max) ...) -- commented declaration, no body
;; (defun rem-arity-max (relation) ...) -- commented declaration, no body

(defun arity-max (relation)
  "[Cyc] Return the arityMax for RELATION."
  (cond
    ((fort-p relation)
     (or (arity-max-lookup relation)
         (initialize-arity-max-for-relation relation)))

    ((reifiable-nat? relation #'cyc-var? *anect-mt*)
     ;; [Clyc] was (missing-larkc 10322). A function term used as a relation,
     ;; such as (#$Milli #$Meter): no maximum is known.
     nil)))

;; (defun initialize-max-arities () ...) -- commented declaration, no body
;; (defun initialize-arity-max-from-assertion (assertion) ...) -- commented declaration, no body

(defun initialize-arity-max-for-relation (relation)
  ;; [Clyc] stripped (12068): INITIALIZE-ARITY-MAX-FOR-RELATION-GUTS, which by
  ;; its name records the value. RECONSTRUCTED: record it and return it.
  (let ((arity-max (fpred-value-in-any-mt relation #$arityMax)))
    (when (integerp arity-max)
      (when (hash-table-p *kb-arity-max-table*)
        (setf (gethash relation *kb-arity-max-table*) arity-max))
      arity-max)))

;; (defun initialize-arity-max-for-relation-guts (relation arity-max) ...) -- commented declaration, no body
;; (defun maybe-add-arity-max-for-relation (relation arity-max) ...) -- commented declaration, no body
;; (defun maybe-remove-arity-max-for-relation (relation) ...) -- commented declaration, no body
;; (defun max-arity (relation) ...) -- commented declaration, no body
;; (defun arity-admits? (relation arity) ...) -- commented declaration, no body
;; (defun any-arity-admits? (relation arity) ...) -- commented declaration, no body
;; (defun arity-admits>= (relation arity) ...) -- commented declaration, no body
;; (defun arity-admits> (relation arity) ...) -- commented declaration, no body
;; (defun arity-admits<= (relation arity) ...) -- commented declaration, no body
;; (defun arity-admits< (relation arity) ...) -- commented declaration, no body

(defun* binary? (relation) (:inline t)
  (eql (arity relation) 2))

(defun binary-arg-swap (arg)
  (case arg
    (1 2)
    (2 1)
    (otherwise arg)))

;; (defun logical-operator-arity (operator) ...) -- commented declaration, no body

(defun variable-arity? (relation)
  (isa-variable-arity-relation? relation *anect-mt*))

;; (defun relation-arity-constraint-sentences (relation) ...) -- commented declaration, no body

(defun* arity-cache-unbuilt? () (:inline t)
  (not *kb-arity-table*))

;; (defun rebuild-arity-cache () ...) -- commented declaration, no body
;; (defun dump-arity-cache-to-stream (stream) ...) -- commented declaration, no body

(defun load-arity-cache-from-stream (stream)
  (setf *kb-arity-table* (cfasl-input stream))
  (setf *kb-arity-min-table* (cfasl-input stream))
  (setf *kb-arity-max-table* (cfasl-input stream))
  (cfasl-input stream)
  nil)


;;; Setup phase

(declare-defglobal '*kb-arity-table*)
(declare-defglobal '*kb-arity-min-table*)
(declare-defglobal '*kb-arity-max-table*)


;;; Cyc API registrations


(register-cyc-api-function 'arity '(relation)
    "Return the arity for relation constant RELATION."
    'nil
    'nil)

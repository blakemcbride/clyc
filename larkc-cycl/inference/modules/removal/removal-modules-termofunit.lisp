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

(defparameter *default-skolemize-cost* 1)

(defparameter *default-nat-unify-cost* 1)

;; Functions in declareFunction order:

;; Orphan constants :disallowed, :preferred likely used by nat-lookup-pos-preference.
;; Orphan constants :equality, :true-mon likely used by make-term-of-unit-support.

;; [Clyc] Stripped. RECONSTRUCTED from the server's answers and the orphan
;; constants :disallowed and :preferred: while another literal can still bind
;; a variable inside the formula, looking up the existing NARTs is not allowed
;; (each binding is answered on its own, see REMOVAL-SKOLEMIZE-CREATE);
;; when nothing else can bind them, the lookup is the way to go.
(defun nat-lookup-pos-preference (asent bindable-vars strategic-context)
  (declare (ignore strategic-context))
  (if (tree-find-any bindable-vars (atomic-sentence-arg2 asent))
      :disallowed
      :preferred))
;; (defun make-term-of-unit-support (nart naut) ...) -- active declareFunction, no body
;; (defun tou-analog-asents? (asent1 asent2) ...) -- active declareFunction, no body
;; (defun tou-sibling-asents? (asent1 asent2) ...) -- active declareFunction, no body
;; [Clyc] The functions of the #$termOfUnit modules were stripped in LarKC.
;; RECONSTRUCTED on top of NART-HL-FORMULA and FIND-NART. The support given for
;; an answer is the #$termOfUnit assertion itself when it can be found, and an
;; :opaque HL support otherwise.
(defun make-term-of-unit-support (nart naut)
  (let ((formula (list #$termOfUnit nart naut)))
    (or (find-gaf-any-mt formula)
        (make-hl-support :opaque formula))))

(defun removal-term-of-unit-add-node (asent nart)
  "Unify ASENT with the #$termOfUnit sentence of NART and add an answer if it fits."
  (let* ((naut (nart-hl-formula nart))
         (formula (list #$termOfUnit nart naut)))
    ;; The canonicalizer reifies a closed second argument, so a question
    ;; such as (#$termOfUnit (#$GroupFn #$Tooth) (#$GroupFn #$Tooth)) arrives
    ;; with the NART in both places; the second is written out again.
    (when (and (consp asent) (nart-p (third asent)))
      (setf asent (list (first asent) (second asent) (nart-hl-formula (third asent)))))
    (when naut
      (multiple-value-bind (v-bindings unify-justification)
          (term-unify asent formula t t)
        (when v-bindings
          (removal-add-node (make-term-of-unit-support nart naut)
                            v-bindings
                            unify-justification))))))

(defun removal-nat-formula-cost (asent &optional sense)
  (declare (ignore asent sense))
  1)

(defun removal-nat-formula-expand (asent &optional sense)
  (declare (ignore sense))
  (let ((nart (atomic-sentence-arg1 asent)))
    (when (nart-p nart)
      (removal-term-of-unit-add-node asent nart)))
  nil)

(defun removal-term-of-unit-unify-impossible? (asent)
  ;; Likely checks if the arg1 and arg2 of a termOfUnit asent could not
  ;; possibly unify -- evidence: used as :test predicate in
  ;; :removal-term-of-unit-fail module's required-pattern.
  ;; [Clyc] stripped (32745). RECONSTRUCTED conservatively: never claim that
  ;; unification is impossible, so the fail-fast module never fires.
  (declare (ignore asent))
  nil)

;; (defun removal-skolemize-create-required (asent &optional sense) ...) -- active declareFunction, no body
;; (defun removal-skolemize-create-expand (asent &optional sense) ...) -- active declareFunction, no body

(defun skolemization-allowed (function)
  (and (current-query-allows-new-terms?)
       (if (within-forward-inference?)
           (or *prefer-forward-skolemization*
               *allow-forward-skolemization*
               (forward-inference-reifiable-function-p function))
           (not *within-assertion-forward-propagation?*))))

;; Orphan constants :complete, :grossly-incomplete likely used by removal-nat-lookup-completeness.
;; Orphan constants :nart-arg, :gaf, :function-extent, :overlap likely used by the lookup/expand functions.

(defun removal-nat-lookup-completeness (asent)
  ;; [Clyc] was always :complete. A closed formula with no NART can still be
  ;; answered with the formula itself, so the lookup is not the whole story
  ;; then (the orphan constant :grossly-incomplete points the same way), nor
  ;; while the formula is still open: each closed instance of it is an answer.
  (let ((naut (atomic-sentence-arg2 asent)))
    (cond ((removal-skolemize-create-required asent) :grossly-incomplete)
          ((and (consp naut)
                (not (fully-bound-p naut))
                (fort-p (nat-functor naut))
                (skolemization-allowed (nat-functor naut)))
           :grossly-incomplete)
          (t :complete))))

(defun removal-nat-lookup-cost (asent &optional sense)
  (declare (ignore sense))
  (if (fully-bound-p (atomic-sentence-arg2 asent))
      1
      (max 1 (length (narts-with-functor (nat-functor (atomic-sentence-arg2 asent)))))))

(defun removal-nat-lookup-expand (asent &optional sense)
  (declare (ignore sense))
  (let ((naut (atomic-sentence-arg2 asent)))
    (if (fully-bound-p naut)
        (let ((nart (find-nart naut)))
          (when (nart-p nart)
            (removal-term-of-unit-add-node asent nart)))
        (dolist (nart (narts-with-functor (nat-functor naut)))
          (removal-term-of-unit-add-node asent nart))))
  nil)
;; [Clyc] The next three were stripped. RECONSTRUCTED from the server's answers:
;; (#$termOfUnit ?X <closed formula>) with no NART for the formula gives ?X the
;; formula itself; no NART is made (the server's NART count stays the same),
;; and with :new-terms-allowed? nil there is no answer. A formula that still
;; has an EL variable in it, as the canonicalizer leaves a #$termOfUnit
;; question asked alone, is given back the same way.
;; [Clyc] 2027-01-01 (steps test skscen). A rule whose conclusion has an
;; existential about the same kind of thing as its antecedent, (#$implies
;; (#$isa ?P Person) (#$thereExists ?M (#$and (#$isa ?M Person) (mother ?P
;; ?M)))), makes terms without end once a skolem term is a Person: the
;; mother of the mother of ... Nothing in the transformation depth stops
;; it, since each step is a restriction and a lookup. The server stops: its
;; answers to (grandmother ?P ?G) at depth 2 hold function terms nested 30
;; deep and none deeper (118 answers). Why 30 is not known; the bound is
;; taken from those answers.
(defparameter *clyc-skolemize-max-nesting* 30)

(defun clyc-function-term-nesting (v-term)
  "How deep function terms nest in V-TERM: 0 for an atom, 1 for (F A)."
  (cond ((nart-p v-term) (clyc-function-term-nesting (nart-hl-formula v-term)))
        ((consp v-term)
         (1+ (loop for arg in (if (listp (cdr (last v-term))) (cdr v-term) nil)
                   maximize (clyc-function-term-nesting arg))))
        (t 0)))

(defun removal-skolemize-create-required (asent &optional sense)
  (declare (ignore sense))
  (let ((naut (atomic-sentence-arg2 asent)))
    (and (consp naut)
         (fully-bound-p naut)
         (fort-p (nat-functor naut))
         (<= (clyc-function-term-nesting naut) *clyc-skolemize-max-nesting*)
         ;; [Clyc] or of a function that is never reified: the server
         ;; answers (#$termOfUnit ?X (U a)) with the term for such a U
         ;; (steps-test.sh fnfam)
         (or (isa-reifiable-function? (nat-functor naut) nil)
             (ignore-errors (isa? (nat-functor naut) #$UnreifiableFunction)))
         (skolemization-allowed (nat-functor naut))
         (not (nart-p (find-nart naut))))))

(defun removal-skolemize-create-expand (asent &optional sense)
  (declare (ignore sense))
  (let ((naut (atomic-sentence-arg2 asent)))
    (multiple-value-bind (v-bindings unify-justification)
        (term-unify (atomic-sentence-arg1 asent) naut t t)
      (when v-bindings
        (removal-add-node (make-hl-support :opaque (list #$termOfUnit naut naut))
                          v-bindings
                          unify-justification))))
  nil)

(defun removal-nat-unify-expand (asent &optional sense)
  (declare (ignore sense))
  (let ((arg1 (atomic-sentence-arg1 asent))
        (arg2 (atomic-sentence-arg2 asent)))
    (multiple-value-bind (v-bindings unify-justification)
        (term-unify arg2 arg1 t t)
      (when v-bindings
        (removal-add-node (make-hl-support :opaque (list #$termOfUnit arg1 arg1))
                          v-bindings
                          unify-justification))))
  nil)

;; Setup phase

(toplevel
  (register-solely-specific-removal-module-predicate #$termOfUnit))

(toplevel
  (inference-removal-module-use-meta-removal
   #$termOfUnit :meta-removal-completely-enumerable-pos))

(toplevel
  (inference-removal-module-use-meta-removal
   #$termOfUnit :meta-removal-completely-decidable-pos))

(toplevel
  (inference-preference-module :nat-lookup-pos
    (list :sense :pos
          :predicate #$termOfUnit
          :required-pattern (list #$termOfUnit
                                  :not-fully-bound
                                  (cons (list :and :fort
                                              (list :test 'skolemization-allowed))
                                        :not-fully-bound))
          :preference 'nat-lookup-pos-preference)))

(toplevel
  (note-funcall-helper-function 'nat-lookup-pos-preference))

(toplevel
  (inference-removal-module :removal-nat-formula
    (list :sense :pos
          :predicate #$termOfUnit
          :required-pattern (list #$termOfUnit :nart :anything)
          :cost 'removal-nat-formula-cost
          :completeness :complete
          :expand 'removal-nat-formula-expand
          :documentation "(#$termOfUnit <reified NAT> <whatever>)
    using the GAF indexing on <reified NAT>"
          :example "(#$termOfUnit (#$JuvenileFn #$Dog) (#$JuvenileFn ?WHAT))")))

(toplevel
  (inference-removal-module :removal-term-of-unit-fail
    (list :sense :pos
          :predicate #$termOfUnit
          :required-pattern (list :and
                                  (list :not (list :test 'removal-abduction-allowed?))
                                  (list :or
                                        (list #$termOfUnit
                                              (list :and
                                                    (list :test 'atom)
                                                    (list :not :nart)
                                                    (list :not :variable))
                                              :anything)
                                        (list :test 'removal-term-of-unit-unify-impossible?)))
          :exclusive t
          :cost-expression 0
          :completeness :complete
          :documentation "(#$termOfUnit <atom> <whatever>)
    in all cases where <atom> is not a reified NAT or variable, should immediately fail.

    (#$termOfUnit <arg1> <arg2>)
    in all cases where ARG1 and ARG2 could not possibly unify, should immediately fail."
          :example "(#$termOfUnit #$Dog (#$JuvenileFn ?WHAT))
    (#$termOfUnit 1 ?WHAT)
    (#$termOfUnit (#$IdentityFn #$Dog) (#$JuvenileFn ?WHAT))")))

;; [Clyc] NEW. (#$termOfUnit ?NAT <reified term>): a function term given in a
;; question is reified when it has a NART, and no module took the NART in the
;; second place: (#$and (#$elementOf ?B (#$TheSet (#$JuvenileFn #$Cougar)
;; #$Dog)) (#$termOfUnit ?NAT ?B)) gave nothing (answers test modjoin). The
;; answer is the term itself.
(defun removal-nat-of-nart-expand (asent &optional sense)
  (declare (ignore sense))
  (let* ((nart (atomic-sentence-arg2 asent))
         (v-bindings (term-unify (atomic-sentence-arg1 asent) nart t t)))
    (when v-bindings
      (let ((tou-assertion (let ((*mt* #$EverythingPSC)
                                 (*relevant-mt-function* #'relevant-mt-is-everything))
                             (first (ignore-errors (gather-gaf-arg-index nart 1 #$termOfUnit))))))
        (when tou-assertion
          (removal-add-node tou-assertion v-bindings)))))
  nil)

(toplevel
  (inference-removal-module :removal-nat-of-nart
    (list :sense :pos
          :predicate #$termOfUnit
          :required-pattern (list #$termOfUnit :not-fully-bound :nart)
          :cost-expression 1
          :completeness :complete
          :expand 'removal-nat-of-nart-expand
          :documentation "(#$termOfUnit <variable> <reified NAT>)"
          :example "(#$termOfUnit ?NAT (#$JuvenileFn #$Dog))")))

(toplevel
  (inference-removal-module :removal-skolemize-create
    (list :sense :pos
          :predicate #$termOfUnit
          :required-pattern (list #$termOfUnit
                                  :not-fully-bound
                                  (cons :fort :fully-bound))
          :required 'removal-skolemize-create-required
          :cost-expression '*default-skolemize-cost*
          :expand 'removal-skolemize-create-expand
          :documentation "(#$termOfUnit <variable> (<fort> . <fully bound>))"
          :example "(#$termOfUnit ?NAT (#$JuvenileFn #$Cougar))")))

(toplevel
  (inference-removal-module :removal-nat-lookup
    (list :sense :pos
          :predicate #$termOfUnit
          :required-pattern (list #$termOfUnit
                                  :not-fully-bound
                                  (cons :fort :anything))
          :cost 'removal-nat-lookup-cost
          :completeness-pattern (list :call 'removal-nat-lookup-completeness :input)
          :expand 'removal-nat-lookup-expand
          :documentation "(#$termOfUnit <not fully-bound> (<fort> . <whatever>))
    using the function-argument indexing on <fort>"
          :example "(#$termOfUnit ?NAT (#$JuvenileFn ?COL))")))

(toplevel
  (inference-removal-module :removal-nat-unify
    (list :sense :pos
          :predicate #$termOfUnit
          :required-pattern (list #$termOfUnit
                                  (cons :fully-bound :fully-bound)
                                  (cons :anything :anything))
          :cost-expression '*default-nat-unify-cost*
          :expand 'removal-nat-unify-expand
          :documentation "(#$termOfUnit (<fully bound> . <fully bound>) (<whatever . <whatever>))
    via unification"
          :example "(#$termOfUnit (#$JuvenileFn #$Dog) (#$JuvenileFn ?WHAT))")))

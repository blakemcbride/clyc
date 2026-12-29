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

;;; [Clyc] LarKC did not ship this file. These modules are NEW and cover only
;;; the syntactic case: two terms are #$equals when they unify. Equality that
;;; has to be derived (from #$rewriteOf, from evaluation and so on) is not
;;; handled here.

(defparameter *default-equals-cost* 1)

(defun removal-equals-unify-expand (asent &optional sense)
  (declare (ignore sense))
  (let ((arg1 (atomic-sentence-arg1 asent))
        (arg2 (atomic-sentence-arg2 asent)))
    (multiple-value-bind (v-bindings unify-justification)
        (term-unify arg1 arg2 t t)
      ;; a NART and its own formula written out are the same term
      (unless v-bindings
        (let ((e1 (nart-expand arg1)) (e2 (nart-expand arg2)))
          (unless (and (equal e1 arg1) (equal e2 arg2))
            (multiple-value-setq (v-bindings unify-justification)
              (term-unify e1 e2 t t)))))
      (when v-bindings
        ;; [Clyc] in #$BaseKB and monotonic, as the server gives it (forms
        ;; test sampsup3)
        (removal-add-node (make-hl-support :equality (subst-bindings v-bindings asent)
                                           #$BaseKB :true-mon)
                          v-bindings
                          unify-justification)))
    ;; terms a #$rewriteOf assertion makes equal to the closed side
    (flet ((try (closed other)
             ;; [Clyc] and the terms of #$equals facts in view, stored either
             ;; way round (the canonical order of the two follows their GUIDs)
             (dolist (equal-term (union (rewrite-equal-terms closed)
                                        (asserted-equal-terms closed)
                                        :test #'equal))
               ;; [Clyc] 2026-12-26: a variable is bound to the NART, not to
               ;; its formula, and the support is (#$equals A B) with the two
               ;; in the order of terms, in #$BaseKB (forms tests and2sup,
               ;; supfam: (#$equals ?X #$LinearAccelerationVectorOfObjectFn)).
               (let ((value (if (and (consp equal-term) (not (consp other)))
                                (or (ignore-errors (find-nart equal-term)) equal-term)
                                equal-term)))
                 (multiple-value-bind (v-bindings unify-justification)
                     (term-unify other value t t)
                   (when v-bindings
                     (let ((sentence (subst-bindings v-bindings asent)))
                       (removal-add-node
                        (make-hl-support :equality
                                         (if (and (= (length sentence) 3) (fully-bound-p sentence))
                                             (cons (first sentence)
                                                   (sort-terms (list (second sentence) (third sentence)) t t))
                                             sentence)
                                         #$BaseKB :true-def)
                        v-bindings
                        unify-justification))))))))
      (cond ((fully-bound-p arg1) (try arg1 arg2))
            ((fully-bound-p arg2) (try arg2 arg1)))))
  nil)

(toplevel
  (inference-removal-module :removal-equals-unify
    (list :sense :pos
          :predicate #$equals
          :required-pattern (list :or
                                  (list #$equals :not-fully-bound :fully-bound)
                                  (list #$equals :fully-bound :not-fully-bound)
                                  (list #$equals :fully-bound :fully-bound))
          :required 'removal-equals-unify-required
          :cost-expression '*default-equals-cost*
          :completeness :complete
          :expand 'removal-equals-unify-expand
          :documentation "(#$equals <term> <term>), where at most one side has variables"
          :example "(#$equals ?X #$Dog)")))

;; [Clyc] NEW 2026-12-29, from the server's tactics (steps test hlrules): for
;; two FORTs the server has one removal tactic, REMOVAL-EQUALS-FORT-CHECK,
;; with productivity 50 and INCOMPLETE, where LarKC's :removal-equals-unify is
;; :complete. The difference shows with a rule that concludes #$equals and
;; :allow-hl-predicate-transformation?: a closed (#$equals A B) whose complete
;; check failed was given up, and the server goes on to the rule. The check
;; itself is the one of the unify module.
(defun removal-equals-unify-required (asent &optional sense)
  (declare (ignore sense))
  (not (and (fort-p (atomic-sentence-arg1 asent))
            (fort-p (atomic-sentence-arg2 asent)))))

(defun removal-equals-fort-check-exclusive (asent &optional sense)
  (declare (ignore asent sense))
  t)

(toplevel
  (inference-removal-module :removal-equals-fort-check
    (list :sense :pos
          :predicate #$equals
          :required-pattern (list #$equals :fort :fort)
          :exclusive 'removal-equals-fort-check-exclusive
          ;; the server's productivity for it is 50 (tacs-sweep.sh tqx)
          :cost-expression 0.5
          :completeness :incomplete
          :expand 'removal-equals-unify-expand
          :documentation "(#$equals <fort> <fort>)"
          :example "(#$equals #$Dog #$Dog)")))

;; Two closed terms that do not unify are taken to be unequal, as the OpenCyc
;; 4.0 server does for (#$not (#$equals #$Dog #$Cat)). Terms that could still be
;; shown equal by a #$rewriteOf assertion are not checked for.
(defun removal-not-equals-expand (asent &optional sense)
  (declare (ignore sense))
  (let ((arg1 (atomic-sentence-arg1 asent))
        (arg2 (atomic-sentence-arg2 asent)))
    (unless (or (term-unify arg1 arg2 t t)
                (rewrite-equal? arg1 arg2)
                (asserted-equal? arg1 arg2)) ; [Clyc] eqfam
      (removal-add-node (make-hl-support :equality (make-negation asent)))))
  nil)

(toplevel
  (inference-removal-module :removal-not-equals
    (list :sense :neg
          :predicate #$equals
          :required-pattern (list #$equals :fully-bound :fully-bound)
          ;; [Clyc] 2026-12-29: complete and alone, as the server's three
          ;; modules for a negated #$equals are (REMOVAL-UNIQUE-NAMES,
          ;; REMOVAL-NOT-EQUALS, REMOVAL-NOT-EQUALS-NON-ATOMIC, read with
          ;; tacs-sweep.sh tqn). While it was incomplete a rule was tried
          ;; after the check failed, and with rules on #$equals allowed
          ;; (#$not (#$equals #$Dog #$Dog)) was proved from two
          ;; contradictory facts of the KB (answers test tqh).
          :exclusive 'removal-equals-fort-check-exclusive
          :completeness :complete
          :cost-expression '*default-equals-cost*
          :expand 'removal-not-equals-expand
          :documentation "(#$not (#$equals <closed term> <closed term>))"
          :example "(#$not (#$equals #$Dog #$Cat))")))

;; [Clyc] NEW. With a variable on both sides there is nothing to unify yet, so
;; the literal waits until another literal has bound one side; without this
;; the planner tried it first, found nothing and gave up on the conjunction
;; ((#$equals ?X (#$TerritoryFn ?Y)), which the canonicalizer turns into
;; #$equals plus #$termOfUnit).
(defun equals-delay-pos-preference (asent bindable-vars strategic-context)
  (declare (ignore asent bindable-vars strategic-context))
  :disallowed)

(toplevel
  (inference-preference-module :equals-delay-pos
    (list :sense :pos
          :predicate #$equals
          :required-pattern (list #$equals :not-fully-bound :not-fully-bound)
          :preference 'equals-delay-pos-preference)))

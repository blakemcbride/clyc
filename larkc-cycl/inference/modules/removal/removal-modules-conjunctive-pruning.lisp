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

;; Variables

(deflexical *conjunctive-pruning-module-names*
    (list :residual-transformation-non-wff
          :prune-unknown-sentence-literal-inconsistency
          :prune-rt-problems-applicable-when-typed-only-when-specialization
          :prune-circular-term-of-unit))

;; [Clyc] T since 2026-12-28 (NIL in the release). The OpenCyc 4.0 server makes
;; the test: for (#$and (r ?X) (s ?X)) with a rule from (t ?X) to (s ?X),
;; where r wants its argument of a collection disjoint with the one t wants,
;; the conjunction the rule leaves, (r ?X) (t ?X), has the one tactic
;; PRUNE-NON-WFF-CONJUNCTION, executed, and is no good.
(defvar *residual-transformation-validation-enabled?* t
  "[Cyc] Temporary control variable, should eventually stay T.
When non-nil, we add a conjuctive removal pruning tactic that will force no-goodness on non-WFF conjunctions.")

(defparameter *gathering-problem-query-semantically-invalid-reasons?* nil
  "[Cyc] dynamic variable bound to T when gathering reasons why a problem query was deemed semantically invalid")

(defparameter *problem-query-semantically-invalid-reason* :uninitialized
  "[Cyc] A dynamically bound string representing the reason a problem was deemed semantically invalid")

;; Functions in declareFunction order

(defun conjunctive-pruning-module-p (hl-module)
  (and (hl-module-p hl-module)
       (member-eq? (hl-module-name hl-module) *conjunctive-pruning-module-names*)))

;; Memoized: supporting-residual-conjunction-problem-minimal-problem-query
;; wraps _internal, capacity 1024, test eql
(defun-memoized supporting-residual-conjunction-problem-minimal-problem-query (problem)
    (:capacity 1024)
  "[Cyc] Return a problem query that is a minimal set of literals suitable for simplification and pruning algorithms that only need to check local literal consistency (wrt residual problem literals) since they can assume the parent problem would have been simplified or pruned had it been required (see problem-query-semantically-invalid?)  Specifically, take a residual problem of some residual transformation link and add the literals from the problem query that share variables with the residual problem."
  (let ((problem-query (problem-query problem))
        (relevant-hl-vars nil)
        (done? nil))
    ;; Inline expansion of do-set-contents over problem-dependent-links
    (let* ((set-contents-var (problem-dependent-links problem))
           (basis-object (do-set-contents-basis-object set-contents-var))
           (state (do-set-contents-initial-state basis-object set-contents-var)))
      (loop until (or done? (do-set-contents-done? basis-object state))
            do (let ((link (do-set-contents-next basis-object state)))
                 (when (do-set-contents-element-valid? state link)
                   (when (problem-link-has-type? link :residual-transformation)
                     (setf done? t)
                     (let ((residual-problem-query
                             (apply-bindings-backwards
                              ;; Likely calls residual-transformation-link-bindings
                              (missing-larkc 35097)
                              (problem-query
                               ;; Likely calls residual-transformation-link-residual-problem or similar
                               (missing-larkc 35087)))))
                       (setf relevant-hl-vars
                             (tree-gather residual-problem-query #'variable-p))))))
               (setf state (do-set-contents-update-state state))))
    ;; [Clyc] 2026-12-28. Clyc has no link of the type
    ;; :residual-transformation: a transformation link noted in
    ;; *CLYC-RESIDUAL-LINK-MOTIVATIONS* stands for one (see
    ;; POSSIBLY-ADD-RESIDUAL-TRANSFORMATION-LINK), and the rule's antecedent
    ;; is kept with it. The variables wanted are those of that antecedent,
    ;; in this problem's own variables.
    (unless relevant-hl-vars
      (do-set (link (problem-dependent-links problem))
        (when (and (null relevant-hl-vars)
                   (clyc-residual-link-motivating-transformation-link link))
          (let* ((antecedent-clause (first (gethash link *clyc-residual-link-literals*)))
                 (mapped-problem (transformation-link-supporting-mapped-problem link))
                 (variable-map (and mapped-problem
                                    (eq problem (mapped-problem-problem mapped-problem))
                                    (mapped-problem-variable-map mapped-problem))))
            (when antecedent-clause
              (setf relevant-hl-vars
                    (tree-gather (apply-bindings-backwards variable-map (copy-tree antecedent-clause))
                                 #'variable-p)))))))
    (when relevant-hl-vars
      (let ((new-problem-query nil))
        ;; Inline expansion of do-problem-query-literals over problem-query
        (dolist (contextualized-clause problem-query)
          ;; neg lits
          (dolist (contextualized-asent (neg-lits contextualized-clause))
            (destructuring-bind (mt asent) contextualized-asent
              (when (tree-find-any relevant-hl-vars asent)
                (push (make-contextualized-asent mt asent) new-problem-query))))
          ;; pos lits
          (dolist (contextualized-asent (pos-lits contextualized-clause))
            (destructuring-bind (mt asent) contextualized-asent
              (when (tree-find-any relevant-hl-vars asent)
                (push (make-contextualized-asent mt asent) new-problem-query)))))
        (when new-problem-query
          (setf problem-query
                (new-problem-query-from-contextualized-clause
                 (make-clause nil new-problem-query))))))
    problem-query))

;; [Clyc] RECONSTRUCTED 2026-12-28 (it had three stripped calls, and the four
;; functions under it no bodies). On the OpenCyc 4.0 server the module is
;; called PRUNE-NON-WFF-CONJUNCTION, and its tactic is seen on a problem that
;; a simplification tactic led to, when the argument places and #$isa literals
;; of that problem ask of one variable two collections that are disjoint:
;; (#$arity #$isa ?X) (#$isa ?X #$Dog), after two #$arity literals were made
;; one, has this tactic alone and no answer; with #$Integer for #$Dog it has
;; the ordinary tactics. The tuples are those of
;; DNF-VARIABLE-CONSTRAINT-TUPLES, which was ported whole.
;; For the conjunction a rule leaves behind, which the name and the
;; documentation speak of, the test is made with
;; *RESIDUAL-TRANSFORMATION-VALIDATION-ENABLED?* (see there: the server makes
;; it).
(defun residual-transformation-non-wff-applicability (contextualized-dnf-clause)
  (let ((problem (currently-active-problem)))
    (when (and problem
               (problem-is-a-topological-merging? problem))
      (let ((residual-conjunction-query
              (supporting-residual-conjunction-problem-minimal-problem-query problem)))
        (when (problem-query-semantically-invalid? residual-conjunction-query)
          (list (clyc-whole-clause-subclause-spec contextualized-dnf-clause)))))))

(defun residual-transformation-non-wff-expand (contextualized-dnf-clause)
  (declare (ignore contextualized-dnf-clause))
  nil)

(defun problem-is-a-topological-merging? (problem)
  (or (problem-is-a-simplification? problem)
      (and *residual-transformation-validation-enabled?*
           (do-set (link (problem-dependent-links problem))
             (when (or (residual-transformation-link-p link)
                       (clyc-residual-link-motivating-transformation-link link))
               (return t))))))

(defun problem-query-variable-constraint-tuples (problem-query)
  (and (singleton? problem-query)
       (dnf-variable-constraint-tuples (first problem-query))))

(defun variable-semantically-invalid? (tuple)
  "[Clyc] Whether two of the collections that TUPLE, (VAR MT COLLECTIONS), asks of its variable are disjoint in MT."
  (destructuring-bind (var mt collections) tuple
    (declare (ignore var))
    (let ((collections (remove-if-not #'fort-p collections)))
      (loop for (col1 . rest) on collections
            thereis (loop for col2 in rest
                          thereis (ignore-errors (disjoint-with? col1 col2 mt)))))))

(defun problem-query-semantically-invalid? (problem-query)
  (some #'variable-semantically-invalid?
        (ignore-errors (problem-query-variable-constraint-tuples problem-query))))

;; (defun why-problem-query-semantically-invalid (problem-query) ...) -- active declareFunction, no body

;; Memoized: dnf-variable-constraint-tuples
;; wraps _internal, capacity 128, test equal
(defun-memoized dnf-variable-constraint-tuples (dnf)
    (:test equal :capacity 128)
  (let ((tuples nil)
        (time nil)
        (time-var (get-internal-real-time)))
    (setf tuples (remove-if #'thing-tuple?
                             (contextualized-dnf-variables-isa-constraint-tuples dnf)))
    (setf time (/ (- (get-internal-real-time) time-var)
                  internal-time-units-per-second))
    tuples))

;; (defun variable-constraint-tuples-for-var (tuples var) ...) -- active declareFunction, no body

(defun thing-tuple? (tuple)
  (let ((collections (third tuple)))
    (equal collections (list #$Thing))))

(defun prune-unknown-sentence-literal-inconsistency-applicability (contextualized-dnf-clause)
  (let* ((problem (currently-active-problem))
         (problem-query (problem-query problem)))
    ;; Inline expansion of do-problem-query-literals over problem-query
    (dolist (contextualized-clause problem-query)
      ;; neg lits
      (dolist (contextualized-asent (neg-lits contextualized-clause))
        (destructuring-bind (mt asent) contextualized-asent
          (when (eq #$unknownSentence (atomic-sentence-predicate asent))
            (let ((unknown-sentence-asent (atomic-sentence-arg1 asent)))
              ;; Inner loop: search all problem-query literals for matching asent2
              (dolist (contextualized-clause-2 problem-query)
                ;; inner neg lits
                (dolist (contextualized-asent-2 (neg-lits contextualized-clause-2))
                  (destructuring-bind (mt2 asent2) contextualized-asent-2
                    (when (equal asent2 unknown-sentence-asent)
                      (return-from prune-unknown-sentence-literal-inconsistency-applicability
                        (list (clyc-whole-clause-subclause-spec contextualized-dnf-clause))))))
                ;; inner pos lits
                (dolist (contextualized-asent-2 (pos-lits contextualized-clause-2))
                  (destructuring-bind (mt2 asent2) contextualized-asent-2
                    (when (equal asent2 unknown-sentence-asent)
                      (return-from prune-unknown-sentence-literal-inconsistency-applicability
                        (list (clyc-whole-clause-subclause-spec contextualized-dnf-clause)))))))))))
      ;; pos lits
      (dolist (contextualized-asent (pos-lits contextualized-clause))
        (destructuring-bind (mt asent) contextualized-asent
          (when (eq #$unknownSentence (atomic-sentence-predicate asent))
            (let ((unknown-sentence-asent (atomic-sentence-arg1 asent)))
              ;; Inner loop: search all problem-query literals for matching asent2
              (dolist (contextualized-clause-2 problem-query)
                ;; inner neg lits
                (dolist (contextualized-asent-2 (neg-lits contextualized-clause-2))
                  (destructuring-bind (mt2 asent2) contextualized-asent-2
                    (when (equal asent2 unknown-sentence-asent)
                      (return-from prune-unknown-sentence-literal-inconsistency-applicability
                        (list (clyc-whole-clause-subclause-spec contextualized-dnf-clause))))))
                ;; inner pos lits
                (dolist (contextualized-asent-2 (pos-lits contextualized-clause-2))
                  (destructuring-bind (mt2 asent2) contextualized-asent-2
                    (when (equal asent2 unknown-sentence-asent)
                      (return-from prune-unknown-sentence-literal-inconsistency-applicability
                        (list (clyc-whole-clause-subclause-spec contextualized-dnf-clause))))))))))))
    nil))

;; [Clyc] 2026-12-28. The four values above were stripped (30270 to 30273)
;; and the expand function had no body, so the planner skipped the module
;; (`*missing-larkc-skipped*`) and a conjunction that asks a literal and
;; #$unknownSentence of the same literal was answered: with the terms a rule
;; proves the literal of, since #$unknownSentence only looks facts up. The
;; server gives none (steps test tmk8; probes in notes/modules.md). The
;; module is exclusive and complete, and it applies to the whole clause; its
;; expansion finds nothing, which is the pruning. As the ported test has it,
;; the sentence under #$unknownSentence is compared with the positive and
;; the negative literals alike: (and (not (p ?X)) (unknownSentence (p ?X)))
;; is empty on the server too, though it need not be.
(defun clyc-whole-clause-subclause-spec (contextualized-dnf-clause)
  (new-subclause-spec
   (loop for i from 0 below (length (neg-lits contextualized-dnf-clause)) collect i)
   (loop for i from 0 below (length (pos-lits contextualized-dnf-clause)) collect i)))

(defun prune-unknown-sentence-literal-inconsistency-expand (contextualized-dnf-clause)
  (declare (ignore contextualized-dnf-clause))
  nil)

(defun prune-rt-problems-applicable-when-typed-only-when-specialization-applicability (contextualized-dnf-clause)
  (let ((problem (currently-active-problem)))
    ;; Inline expansion of do-set-contents over problem-dependent-links
    (let* ((set-contents-var (problem-dependent-links problem))
           (basis-object (do-set-contents-basis-object set-contents-var))
           (state (do-set-contents-initial-state basis-object set-contents-var)))
      (loop until (do-set-contents-done? basis-object state)
            do (let ((link (do-set-contents-next basis-object state)))
                 (when (do-set-contents-element-valid? state link)
                   (when (problem-link-has-type? link :residual-transformation)
                     (let ((jo-link
                             ;; Likely calls residual-transformation-link-supporting-join-ordered-link or similar
                             (missing-larkc 35071))
                           (transformation-link
                             ;; Likely calls join-ordered-link-non-focal-link or similar to get the transformation link
                             (missing-larkc 35084)))
                       (if ;; Likely calls transformation-non-applicable-due-to-rule-type-contraint-meta-assertion?
                           (missing-larkc 32750)
                           (return-from prune-rt-problems-applicable-when-typed-only-when-specialization-applicability
                             (list ;; Likely creates a conjunctive-removal-proof-spec
                              (missing-larkc 30274)))
                           (return-from prune-rt-problems-applicable-when-typed-only-when-specialization-applicability
                             nil))))))
               (setf state (do-set-contents-update-state state)))))
  nil)

;; (defun transformation-non-applicable-due-to-rule-type-contraint-meta-assertion? (transformation-link contextualized-dnf-clause) ...) -- active declareFunction, no body
;; (defun prune-rt-problems-applicable-when-typed-only-when-specialization-expand (contextualized-dnf-clause) ...) -- active declareFunction, no body
;; [Clyc] RECONSTRUCTED 2026-12-28 from the module's documentation and the
;; server's store of (and (termOfUnit ?X (FruitFn ?X)) (isa ?X Collection)),
;; whose one tactic is this, complete, and finds nothing: a term cannot be
;; one of its own arguments. The whole clause is taken, as by the other
;; pruning module.
(defun prune-circular-term-of-unit-applicability (contextualized-dnf-clause)
  (dolist (contextualized-asent (pos-lits contextualized-dnf-clause))
    (destructuring-bind (mt asent) contextualized-asent
      (declare (ignore mt))
      (when (atomic-sentence-with-pred-p asent #$termOfUnit)
        (let ((arg1 (atomic-sentence-arg1 asent))
              (arg2 (atomic-sentence-arg2 asent)))
          (when (and (variable-p arg1) (consp arg2) (simple-tree-find? arg1 arg2))
            (return-from prune-circular-term-of-unit-applicability
              (list (clyc-whole-clause-subclause-spec contextualized-dnf-clause))))))))
  nil)

(defun prune-circular-term-of-unit-expand (contextualized-dnf-clause)
  (declare (ignore contextualized-dnf-clause))
  nil)

;; Setup phase

(toplevel
  (inference-conjunctive-removal-module :residual-transformation-non-wff
    (list :every-predicates nil
          :applicability 'residual-transformation-non-wff-applicability
          :completeness :complete
          :exclusive t
          :cost-expression 0
          :expand 'residual-transformation-non-wff-expand
          :documentation "(#$and <lit0> ... <litN>)
    which has a dependent residual transformation link
    and is non-wff"
          :example "(#$and
      (#$isa ?AGENT #$City)
      (#$spouse ?AGENT ?SPOUSE))")))

(toplevel
  (note-memoized-function 'supporting-residual-conjunction-problem-minimal-problem-query))

(toplevel
  (note-funcall-helper-function 'residual-transformation-non-wff-applicability))

(toplevel
  (note-funcall-helper-function 'residual-transformation-non-wff-expand))

(toplevel
  (note-memoized-function 'dnf-variable-constraint-tuples))

(toplevel
  (inference-conjunctive-removal-module :prune-unknown-sentence-literal-inconsistency
    (list :every-predicates nil
          :applicability 'prune-unknown-sentence-literal-inconsistency-applicability
          :completeness :complete
          :exclusive t
          :cost-expression 0
          :expand 'prune-unknown-sentence-literal-inconsistency-expand
          :documentation "(#$and <lit0> ... <litN> ... (#$unknownSentence <litN>) ...)"
          :example "(#$and
      (#$children ?ANIMAL ?CHILD)
      (#$unknownSentence (#$children ?ANIMAL ?CHILD)))")))

(toplevel
  (note-funcall-helper-function 'prune-unknown-sentence-literal-inconsistency-applicability))

(toplevel
  (note-funcall-helper-function 'prune-unknown-sentence-literal-inconsistency-expand))

(toplevel
  (inference-conjunctive-removal-module :prune-rt-problems-applicable-when-typed-only-when-specialization
    (list :every-predicates nil
          :applicability 'prune-rt-problems-applicable-when-typed-only-when-specialization-applicability
          :completeness :complete
          :exclusive t
          :cost-expression 0
          :expand 'prune-rt-problems-applicable-when-typed-only-when-specialization-expand
          :documentation "Apply to problems created via residual transformation where the rule has a #$applicableWhenTypedOnlyWhenSpecialization assertion on it.")))

(toplevel
  (note-funcall-helper-function 'prune-rt-problems-applicable-when-typed-only-when-specialization-applicability))

(toplevel
  (note-funcall-helper-function 'prune-rt-problems-applicable-when-typed-only-when-specialization-expand))

(toplevel
  (inference-conjunctive-removal-module :prune-circular-term-of-unit
    (list :every-predicates (list #$termOfUnit)
          :applicability 'prune-circular-term-of-unit-applicability
          :completeness :complete
          :exclusive t
          :cost-expression 0
          :expand 'prune-circular-term-of-unit-expand
          :documentation "Applies to syntactically circular termOfUnit literals, for instance (#$termOfUnit ?var0 (#$MotherFn ?var0))")))

(toplevel
  (note-funcall-helper-function 'prune-circular-term-of-unit-applicability))

(toplevel
  (note-funcall-helper-function 'prune-circular-term-of-unit-expand))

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

;; Functions in declareFunction order:

;; (defun additional-genls-supports (genls mt) ...) -- active declareFunction, no body
;; (defun additional-genl-mt-supports (genl-mt mt) ...) -- active declareFunction, no body
;; (defun additional-genlpreds-supports (genlpreds predicate) ...) -- active declareFunction, no body
;; (defun additional-negationpreds-supports (negation-preds predicate) ...) -- active declareFunction, no body
;; (defun additional-asymmetry-supports (predicate) ...) -- active declareFunction, no body

(defun additional-predicate-commutativity-supports (predicate)
  (cond ((inference-symmetric-predicate? predicate)
         (additional-isa-supports predicate #$SymmetricBinaryPredicate))
        ((inference-commutative-predicate-p predicate)
         (additional-isa-supports predicate #$CommutativePredicate))
        ((inference-partially-commutative-predicate-p predicate)
         (append (additional-isa-supports predicate #$PartiallyCommutativePredicate)
                 ;; [Clyc] was (missing-larkc 32752): the
                 ;; #$commutativeInArgs assertions of the predicate
                 (let ((*relevant-mt-function* #'relevant-mt-is-everything)
                       (*mt* #$EverythingPSC))
                   (ignore-errors (gather-gaf-arg-index predicate 1 #$commutativeInArgs)))))
        (t
         (error "Unexpected commutative predicate ~s" predicate))))

;; (defun transformation-gaf-truth-known (asent) ...) -- active declareFunction, no body
;; (defun gaf-truth-known (asent) ...) -- active declareFunction, no body

(defparameter *transformation-gaf-truth-known-disabled* t
  "[Cyc] Temporary control variable; controls whether or not we bother to try to call gaf-truth-known.")

(defun modus-tollens-transformation-module-p (object)
  (and (transformation-module-p object)
       (eq :neg (hl-module-sense object))))

(defun modus-tollens-transformation-proof-p (object)
  (and (transformation-proof-p object)
       (modus-tollens-transformation-module-p (content-proof-hl-module object))))

;; Reconstructed from Internal Constants:
;; $list18 = ((direction-var) &body body) -- arglist
;; $sym19$DO_LIST = DO-LIST
;; $list20 = ((relevant-directions)) -- the do-list list-form
;; Expansion visible in trans-predicate-rule-select-int-internal: iterates over (relevant-directions)
(defmacro do-transformation-relevant-directions ((direction-var) &body body)
  `(dolist (,direction-var (relevant-directions))
     ,@body))

;; Reconstructed from Internal Constants:
;; $list21 = ((rule-asent-var rule sense &key predicate) &body body) -- arglist
;; $sym25$PREDICATE_VAR = gensym PREDICATE-VAR
;; $sym30$RULE_VAR = gensym RULE-VAR
;; $sym26$CLET = CLET (= let)
;; $sym28$PWHEN = PWHEN (= when)
;; $sym29$ATOMIC_SENTENCE_PREDICATE = ATOMIC-SENTENCE-PREDICATE
;; $sym31$RULE_RELEVANT_TO_PROOF = RULE-RELEVANT-TO-PROOF
;; $sym32$DO_ASSERTION_LITERALS = DO-ASSERTION-LITERALS
;; $kw33$SENSE = :SENSE
;; Expansion visible in trans-predicate-rule-filter and trans-predicate-expand:
;;   binds predicate-var, rule-var, checks rule-relevant-to-proof,
;;   gets assertion-cnf, iterates literals by sense, optionally filters by predicate
(defmacro do-transformation-rule-literals ((rule-asent-var rule sense &key predicate) &body body)
  (with-temp-vars (predicate-var rule-var)
    `(let ((,predicate-var ,predicate)
           (,rule-var ,rule))
       (when (rule-relevant-to-proof ,rule-var)
         (do-assertion-literals (,rule-asent-var ,rule-var :sense ,sense)
           (when (eq ,predicate-var (atomic-sentence-predicate ,rule-asent-var))
             ,@body))))))

;; Reconstructed from Internal Constants:
;; $list34 = ((rule-asent-var rule-var predicate sense) &body body) -- arglist
;; $sym35$DIRECTION_VAR = gensym DIRECTION-VAR
;; $sym36$SENSE_VAR = gensym SENSE-VAR
;; $sym37$PREDICATE_VAR = gensym PREDICATE-VAR
;; $sym38$DO_TRANSFORMATION_RELEVANT_DIRECTIONS = DO-TRANSFORMATION-RELEVANT-DIRECTIONS
;; $sym39$DO_PREDICATE_RULE_INDEX = DO-PREDICATE-RULE-INDEX
;; $kw40$DIRECTION = :DIRECTION
;; Expansion visible in trans-predicate-rule-select-int-internal and
;;   trans-predicate-commutativity-rule-select:
;;   iterates over relevant-directions, then do-predicate-rule-index for each direction
(defmacro do-transformation-predicate-rule-index ((rule-asent-var rule-var predicate sense) &body body)
  (with-temp-vars (direction-var sense-var predicate-var)
    `(let ((,sense-var ,sense)
           (,predicate-var ,predicate))
       (do-transformation-relevant-directions (,direction-var)
         (do-predicate-rule-index (,rule-var ,predicate-var
                                   :sense ,sense-var
                                   :direction ,direction-var)
           ,@body)))))

(defun new-selected-rules ()
  (new-set-contents 0 #'eq))

(defun add-selected-rule (rule selected-rules)
  (set-contents-add rule selected-rules))

(defun finalize-selected-rules (selected-rules)
  (let ((rules (set-contents-element-list selected-rules)))
    (sort-rules-via-current-inference-rule-preference rules)))

(defun sort-rules-via-current-inference-rule-preference (rules)
  (if (current-controlling-inference)
      (sort rules #'current-inference-rule-preference->)
      (sort rules #'transformation-rule-utility->)))

(defun current-inference-rule-preference-> (rule1 rule2)
  ;; [Clyc] stripped (36255). RECONSTRUCTED as the plain utility order; any
  ;; per-inference rule preference is ignored.
  (transformation-rule-utility-> rule1 rule2))

(defun trans-predicate-pos-required (asent)
  (trans-predicate-required asent))

(defun trans-predicate-pos-cost (asent)
  (trans-predicate-cost asent :pos))

(defun trans-predicate-pos-rule-select (asent)
  (trans-predicate-rule-select asent :pos))

(defun trans-predicate-pos-rule-filter (asent rule)
  (trans-predicate-rule-filter asent :pos rule))

(defun trans-predicate-pos-expand (asent rule)
  (trans-predicate-expand asent :pos rule))

;; [Clyc] The five functions of the negative module had no bodies, so no
;; rule was ever used to prove a negated literal: neither a rule that
;; concludes (#$not (P ...)) nor one with P in its antecedent read
;; backwards. RECONSTRUCTED as the positive ones above with the other sense;
;; the shared functions they call take the sense as an argument.
(defun trans-predicate-neg-required (asent)
  ;; [Clyc] a stored positive fact is no reason not to look for a proof of
  ;; the negation: the server proves (#$not (P a b)) from a rule read
  ;; backwards though (P a b) is asserted (strenfam)
  (declare (ignore asent))
  t)

(defun trans-predicate-neg-cost (asent)
  (trans-predicate-cost asent :neg))

(defun trans-predicate-neg-rule-select (asent)
  (trans-predicate-rule-select asent :neg))

(defun trans-predicate-neg-rule-filter (asent rule)
  (trans-predicate-rule-filter asent :neg rule))

(defun trans-predicate-neg-expand (asent rule)
  (trans-predicate-expand asent :neg rule))

(defun trans-predicate-required (asent)
  (not (and *unique-inference-result-bindings*
            (fully-bound-p asent)
            ;; [Clyc] was (missing-larkc 32889); see CLOSED-ASENT-KNOWN?
            (closed-asent-known? asent))))

;; [Clyc] NEW: stands for three stripped calls in the REQUIRED functions of
;; this file. When each answer is wanted once only, a closed sentence that
;; is already asserted needs no rule. With the calls stripped, no closed
;; sentence could be proved by a rule at all: (#$arity #$between 3) from
;; (#$isa #$between #$TernaryPredicate) failed, though asking for the arity
;; with a variable worked.
(defun closed-asent-known? (asent)
  (and (ignore-errors (asserted-gafs-matching asent)) t))

(defun trans-predicate-cost (asent sense)
  (relevant-num-predicate-rule-index (atomic-sentence-predicate asent) sense))

(defun trans-predicate-rule-select (asent sense)
  (copy-list (trans-predicate-rule-select-int (atomic-sentence-predicate asent) sense)))

(defun-memoized trans-predicate-rule-select-int (predicate sense) (:test eq)
  (let ((rules (new-selected-rules)))
    (do-transformation-relevant-directions (direction)
      (do-predicate-rule-index (rule predicate :sense sense :direction direction)
        (setf rules (add-selected-rule rule rules))))
    (finalize-selected-rules rules)))

(defun trans-predicate-rule-filter (asent sense rule)
  (let ((predicate (atomic-sentence-predicate asent)))
    (do-transformation-rule-literals (examine rule sense :predicate predicate)
      (when (unify-possible asent examine)
        (return-from trans-predicate-rule-filter t))))
  nil)

(defun trans-predicate-expand (asent sense rule)
  (let ((predicate (atomic-sentence-predicate asent)))
    (do-transformation-rule-literals (examine rule sense :predicate predicate)
      (let ((v-bindings (transformation-asent-unify asent examine)))
        (when v-bindings
          (transformation-add-node rule examine sense v-bindings)))))
  nil)

(defun trans-predicate-genlpreds-pos-required (asent)
  (trans-predicate-genlpreds-required asent))

(defun trans-predicate-genlpreds-pos-cost (asent)
  (let ((predicate (atomic-sentence-predicate asent)))
    (multiple-value-bind (spec-preds cost)
        (inference-all-proper-spec-predicates-with-axiom-index predicate :pos)
      (declare (ignore spec-preds))
      cost)))

(defun trans-predicate-genlpreds-pos-rule-select (asent)
  (copy-list (trans-predicate-genlpreds-pos-rule-select-int (atomic-sentence-predicate asent))))

(defun-memoized trans-predicate-genlpreds-pos-rule-select-int (predicate) (:test eq)
  (let ((rules (new-selected-rules)))
    (dolist (index-pred (inference-all-proper-spec-predicates-with-axiom-index predicate :pos))
      (do-transformation-relevant-directions (direction)
        (do-predicate-rule-index (rule index-pred :sense :pos :direction direction)
          (setf rules (add-selected-rule rule rules)))))
    (finalize-selected-rules rules)))

;; (defun trans-predicate-genlpreds-neg-required (asent) ...) -- active declareFunction, no body
;; (defun trans-predicate-genlpreds-neg-cost (asent) ...) -- active declareFunction, no body
;; (defun trans-predicate-genlpreds-neg-rule-select (asent) ...) -- active declareFunction, no body
;; (defun trans-predicate-genlpreds-pos-expand-int (asent rule) ...) -- active declareFunction, no body
;; (defun trans-predicate-genlpreds-pos-rule-filter (asent rule) ...) -- active declareFunction, no body
;; (defun trans-predicate-genlpreds-pos-expand (asent rule) ...) -- active declareFunction, no body
;; (defun trans-predicate-genlpreds-neg-expand-int (asent rule) ...) -- active declareFunction, no body
;; (defun trans-predicate-genlpreds-neg-rule-filter (asent rule) ...) -- active declareFunction, no body
;; (defun trans-predicate-genlpreds-neg-expand (asent rule) ...) -- active declareFunction, no body

;; [Clyc] RECONSTRUCTED: the filter and expand functions of the positive
;; module had no bodies, so a rule that concludes a more specific predicate
;; was never used for the general one. With one rule step the server gives 79
;; answers for (#$broaderTerm #$RiverBend-NuclearPowerPlant ?X) (answers-test.sh
;; prules); Clyc gave the 6 that are asserted. The literal is unified with the
;; rule's as if it had the more specific predicate, and the #$genlPreds link
;; goes in as a further support.
(defun trans-predicate-genlpreds-pos-rule-filter (asent rule)
  (dolist (spec-pred (inference-all-proper-spec-predicates-with-axiom-index
                      (atomic-sentence-predicate asent) :pos))
    (let ((spec-asent (cons spec-pred (atomic-sentence-args asent))))
      (do-transformation-rule-literals (examine rule :pos :predicate spec-pred)
        (when (unify-possible spec-asent examine)
          (return-from trans-predicate-genlpreds-pos-rule-filter t)))))
  nil)

(defun trans-predicate-genlpreds-pos-expand (asent rule)
  (let ((predicate (atomic-sentence-predicate asent)))
    (dolist (spec-pred (inference-all-proper-spec-predicates-with-axiom-index predicate :pos))
      (let ((spec-asent (cons spec-pred (atomic-sentence-args asent))))
        (do-transformation-rule-literals (examine rule :pos :predicate spec-pred)
          (let ((v-bindings (transformation-asent-unify spec-asent examine)))
            (when v-bindings
              (transformation-add-node
               rule examine :pos v-bindings
               (list (make-hl-support :genlpreds
                                      (list #$genlPreds spec-pred predicate))))
              ;; [Clyc] 2027-01-02 (forms test widecnt; probed on fresh
              ;; terms): only the first conclusion of the rule that fits.
              ;; With (#$implies (T ?X ?Y) (#$or (S ?X ?Y) (S ?Y ?X))), S
              ;; below G, and a proof that goes through the second
              ;; conclusion only, the server proves the S sentence and not
              ;; the G one. Clyc used every conclusion, and so proved
              ;; (#$broaderTerm <individual> <individual>) for any two, by
              ;; the second conclusion of a rule about
              ;; #$SetOrCollectionDifferenceFn and #$elementOf.
              (return-from trans-predicate-genlpreds-pos-expand nil)))))))
  nil)

(defun trans-predicate-genlpreds-required (asent)
  (not (and *unique-inference-result-bindings*
            (fully-bound-p asent)
            ;; [Clyc] was (missing-larkc 32890)
            (closed-asent-known? asent))))

;; (defun inference-proper-genl-predicate? (predicate genl-predicate &optional mt) ...) -- active declareFunction, no body
;; (defun trans-predicate-negationpreds-neg-required (asent) ...) -- active declareFunction, no body
;; (defun trans-predicate-negationpreds-neg-cost (asent) ...) -- active declareFunction, no body
;; (defun trans-predicate-negationpreds-neg-rule-select (asent) ...) -- active declareFunction, no body
;; (defun trans-predicate-negationpreds-neg-expand-int (asent rule) ...) -- active declareFunction, no body
;; (defun trans-predicate-negationpreds-neg-rule-filter (asent rule) ...) -- active declareFunction, no body
;; (defun trans-predicate-negationpreds-neg-expand (asent rule) ...) -- active declareFunction, no body

(defun trans-predicate-commutativity-cost (asent sense)
  (let ((cost 0)
        (source-formula-var asent))
    (if (el-binary-formula-p source-formula-var)
        (let ((permuted-asent (symmetric-asent source-formula-var)))
          (setf cost (+ cost (trans-predicate-cost permuted-asent sense))))
        ;; [Clyc] was (missing-larkc 29753): every order of the
        ;; exchangeable arguments
        (dolist (permuted-asent (commutative-asent-permutations source-formula-var))
          (unless (equal permuted-asent source-formula-var)
            (setf cost (+ cost (trans-predicate-cost permuted-asent sense))))))
    cost))

(defun trans-predicate-commutativity-rule-select (asent sense)
  (let ((predicate (atomic-sentence-predicate asent))
        (rules (new-selected-rules)))
    (do-transformation-relevant-directions (direction)
      (do-predicate-rule-index (rule predicate :sense sense :direction direction)
        (setf rules (add-selected-rule rule rules))))
    (finalize-selected-rules rules)))

(defun trans-predicate-commutativity-expand-int (asent sense rule)
  (let ((predicate (atomic-sentence-predicate asent))
        (source-formula-var asent))
    (if (el-binary-formula-p source-formula-var)
        (let ((permuted-asent (symmetric-asent source-formula-var)))
          (do-transformation-rule-literals (examine rule sense :predicate predicate)
            (let ((v-bindings (transformation-asent-unify permuted-asent examine)))
              (when v-bindings
                (return-from trans-predicate-commutativity-expand-int
                  (values v-bindings examine predicate))))))
        ;; [Clyc] was (missing-larkc 29754): every order of the
        ;; exchangeable arguments
        (dolist (permuted-asent (commutative-asent-permutations source-formula-var))
          (unless (equal permuted-asent source-formula-var)
            (do-transformation-rule-literals (examine rule sense :predicate predicate)
              (let ((v-bindings (transformation-asent-unify permuted-asent examine)))
                (when v-bindings
                  (return-from trans-predicate-commutativity-expand-int
                    (values v-bindings examine predicate)))))))))
  (values nil nil nil))

(defun trans-predicate-commutativity-rule-filter (asent sense rule)
  (multiple-value-bind (v-bindings examine predicate)
      (trans-predicate-commutativity-expand-int asent sense rule)
    (declare (ignore examine predicate))
    (if v-bindings t nil)))

(defun trans-predicate-commutativity-expand (asent sense rule)
  (if (el-binary-formula-p asent)
      (multiple-value-bind (v-bindings examine predicate)
          (trans-predicate-commutativity-expand-int asent sense rule)
        (when v-bindings
          (transformation-add-node rule examine sense v-bindings
                                   (additional-predicate-commutativity-supports predicate))))
      ;; [Clyc] 2026-12-27: with three or more arguments every order that
      ;; unifies is used, not the first one alone. A rule that concludes
      ;; (pred ?X ?Y ?Z) unifies with any order, and the one order tried
      ;; depended on how the arguments of the question were sorted, which
      ;; for new constants is by their random ids: (not (t3 a b d)) from
      ;; (o3 ?X ?Y ?Z) => (not (t3 ?X ?Y ?Z)) and (o3 a b d) was proved in
      ;; one run of four (steps-test.sh commkinds).
      (let ((predicate (atomic-sentence-predicate asent))
            (done nil))
        (dolist (permuted-asent (commutative-asent-permutations asent))
          (unless (equal permuted-asent asent)
            (do-transformation-rule-literals (examine rule sense :predicate predicate)
              (let ((v-bindings (transformation-asent-unify permuted-asent examine)))
                (when (and v-bindings
                           (not (member (cons v-bindings examine) done :test #'equal)))
                  (push (cons v-bindings examine) done)
                  (transformation-add-node rule examine sense v-bindings
                                           (additional-predicate-commutativity-supports predicate)))))))))
  nil)

(defun trans-predicate-symmetry-pos-cost (asent)
  (trans-predicate-commutativity-cost asent :pos))

(defun trans-predicate-symmetry-pos-rule-select (asent)
  (trans-predicate-commutativity-rule-select asent :pos))

(defun trans-predicate-symmetry-pos-rule-filter (asent rule)
  (trans-predicate-commutativity-rule-filter asent :pos rule))

(defun trans-predicate-symmetry-pos-expand (asent rule)
  (trans-predicate-commutativity-expand asent :pos rule))

;; [Clyc] The commutative and partially commutative rule modules had no
;; bodies. Written after the symmetric ones: a rule concluding the predicate
;; with its arguments in another order is used too (steps-test.sh commkinds).
(defmacro define-trans-commutative-functions (&rest prefixes)
  `(progn
     ,@(loop for prefix in prefixes
             append (loop for sense in '(:pos :neg)
                          for name = (lambda (kind) (intern (format nil "~a-~a-~a" prefix sense kind) :clyc))
                          collect `(defun ,(funcall name "COST") (asent)
                                     (trans-predicate-commutativity-cost asent ,sense))
                          collect `(defun ,(funcall name "RULE-SELECT") (asent)
                                     (trans-predicate-commutativity-rule-select asent ,sense))
                          collect `(defun ,(funcall name "RULE-FILTER") (asent rule)
                                     (trans-predicate-commutativity-rule-filter asent ,sense rule))
                          collect `(defun ,(funcall name "EXPAND") (asent rule)
                                     (trans-predicate-commutativity-expand asent ,sense rule))))))

(define-trans-commutative-functions "TRANS-PREDICATE-COMMUTATIVE" "TRANS-PREDICATE-PARTIALLY-COMMUTATIVE")

;; (defun trans-predicate-symmetry-neg-cost (asent) ...) -- active declareFunction, no body
;; (defun trans-predicate-symmetry-neg-rule-select (asent) ...) -- active declareFunction, no body
;; (defun trans-predicate-symmetry-neg-rule-filter (asent rule) ...) -- active declareFunction, no body
;; (defun trans-predicate-symmetry-neg-expand (asent rule) ...) -- active declareFunction, no body
;; (defun trans-predicate-commutative-pos-cost (asent) ...) -- active declareFunction, no body
;; (defun trans-predicate-commutative-neg-cost (asent) ...) -- active declareFunction, no body
;; (defun trans-predicate-commutative-pos-rule-select (asent) ...) -- active declareFunction, no body
;; (defun trans-predicate-commutative-neg-rule-select (asent) ...) -- active declareFunction, no body
;; (defun trans-predicate-commutative-pos-rule-filter (asent rule) ...) -- active declareFunction, no body
;; (defun trans-predicate-commutative-neg-rule-filter (asent rule) ...) -- active declareFunction, no body
;; (defun trans-predicate-commutative-pos-expand (asent rule) ...) -- active declareFunction, no body
;; (defun trans-predicate-commutative-neg-expand (asent rule) ...) -- active declareFunction, no body
;; (defun trans-predicate-partially-commutative-pos-cost (asent) ...) -- active declareFunction, no body
;; (defun trans-predicate-partially-commutative-neg-cost (asent) ...) -- active declareFunction, no body
;; (defun trans-predicate-partially-commutative-pos-rule-select (asent) ...) -- active declareFunction, no body
;; (defun trans-predicate-partially-commutative-neg-rule-select (asent) ...) -- active declareFunction, no body
;; (defun trans-predicate-partially-commutative-pos-rule-filter (asent rule) ...) -- active declareFunction, no body
;; (defun trans-predicate-partially-commutative-neg-rule-filter (asent rule) ...) -- active declareFunction, no body
;; (defun trans-predicate-partially-commutative-pos-expand (asent rule) ...) -- active declareFunction, no body
;; (defun trans-predicate-partially-commutative-neg-expand (asent rule) ...) -- active declareFunction, no body
;; (defun trans-predicate-asymmetry-cost (asent) ...) -- active declareFunction, no body
;; (defun trans-predicate-asymmetry-rule-select (asent) ...) -- active declareFunction, no body
;; (defun trans-predicate-asymmetry-expand-int (asent rule) ...) -- active declareFunction, no body
;; (defun trans-predicate-asymmetry-rule-filter (asent rule) ...) -- active declareFunction, no body
;; (defun trans-predicate-asymmetry-expand (asent rule) ...) -- active declareFunction, no body

;; [Clyc] RECONSTRUCTED, each from its module's documentation string and
;; checked against the server (steps-test.sh transkinds): the functions of
;; four modules that prove a negated literal had no bodies.

;; (#$not (P A B)) for a symmetric P, from a rule concluding (#$not (P ...)):
;; the negative twin of the symmetry module above.
(defun trans-predicate-symmetry-neg-cost (asent)
  (trans-predicate-commutativity-cost asent :neg))

(defun trans-predicate-symmetry-neg-rule-select (asent)
  (trans-predicate-commutativity-rule-select asent :neg))

(defun trans-predicate-symmetry-neg-rule-filter (asent rule)
  (trans-predicate-commutativity-rule-filter asent :neg rule))

(defun trans-predicate-symmetry-neg-expand (asent rule)
  (trans-predicate-commutativity-expand asent :neg rule))

;; (#$not (P A B)) for an asymmetric P, from a rule concluding (P B A).
(defun trans-predicate-asymmetry-cost (asent)
  (trans-predicate-cost asent :pos))

(defun trans-predicate-asymmetry-rule-select (asent)
  (trans-predicate-rule-select asent :pos))

(defun trans-predicate-asymmetry-rule-filter (asent rule)
  (and (el-binary-formula-p asent)
       (trans-predicate-rule-filter (symmetric-asent asent) :pos rule)))

(defun trans-predicate-asymmetry-expand (asent rule)
  (when (el-binary-formula-p asent)
    (let ((predicate (atomic-sentence-predicate asent))
          (swapped (symmetric-asent asent)))
      (do-transformation-rule-literals (examine rule :pos :predicate predicate)
        (let ((v-bindings (transformation-asent-unify swapped examine)))
          (when v-bindings
            (transformation-add-node
             rule examine :pos v-bindings
             (additional-isa-supports predicate #$AsymmetricBinaryPredicate)))))))
  nil)

;; (#$not (P . ARGS)) from a rule concluding (N . ARGS) for a negation
;; predicate N of P, or (N B A) for a negation inverse.
(defun trans-negation-pred-cases (predicate)
  "A list of (N INVERSE? META-PRED) for the predicates that rule PREDICATE out."
  (append (mapcar (lambda (n) (list n nil #$negationPreds))
                  (negation-lookup-predicates predicate #$negationPreds))
          (mapcar (lambda (n) (list n t #$negationInverse))
                  (negation-lookup-predicates predicate #$negationInverse))))

(defun trans-predicate-negationpreds-neg-required (asent)
  ;; [Clyc] 2026-12-27: as TRANS-PREDICATE-NEG-REQUIRED, a stored positive
  ;; fact is no reason not to look for a proof of the negation. The server
  ;; proves (#$not (p2 g)) at depth 1 from (#$negationPreds p2 p3) and a rule
  ;; that gives (p3 g), though (p2 g) is asserted.
  (trans-predicate-neg-required asent))

(defun trans-predicate-negationpreds-neg-cost (asent)
  (let ((cost 0))
    (dolist (case (trans-negation-pred-cases (atomic-sentence-predicate asent)))
      (incf cost (relevant-num-predicate-rule-index (first case) :pos)))
    cost))

(defun trans-predicate-negationpreds-neg-rule-select (asent)
  (let ((rules (new-selected-rules)))
    (dolist (case (trans-negation-pred-cases (atomic-sentence-predicate asent)))
      (do-transformation-relevant-directions (direction)
        (do-predicate-rule-index (rule (first case) :sense :pos :direction direction)
          (setf rules (add-selected-rule rule rules)))))
    (finalize-selected-rules rules)))

(defun trans-negation-pred-asent (asent case)
  "ASENT rewritten with the negation predicate of CASE, or NIL."
  (destructuring-bind (n inverse? meta-pred) case
    (declare (ignore meta-pred))
    (cond ((not inverse?) (cons n (atomic-sentence-args asent)))
          ((el-binary-formula-p asent) (cons n (atomic-sentence-args (symmetric-asent asent))))
          (t nil))))

(defun trans-predicate-negationpreds-neg-rule-filter (asent rule)
  (dolist (case (trans-negation-pred-cases (atomic-sentence-predicate asent)))
    (let ((n-asent (trans-negation-pred-asent asent case)))
      (when n-asent
        (do-transformation-rule-literals (examine rule :pos :predicate (first case))
          (when (unify-possible n-asent examine)
            (return-from trans-predicate-negationpreds-neg-rule-filter t))))))
  nil)

(defun trans-predicate-negationpreds-neg-expand (asent rule)
  (let ((predicate (atomic-sentence-predicate asent)))
    (dolist (case (trans-negation-pred-cases predicate))
      (let ((n-asent (trans-negation-pred-asent asent case)))
        (when n-asent
          (do-transformation-rule-literals (examine rule :pos :predicate (first case))
            (let ((v-bindings (transformation-asent-unify n-asent examine)))
              (when v-bindings
                (transformation-add-node
                 rule examine :pos v-bindings
                 (list (make-hl-support :opaque
                                        (list (third case) predicate (first case))))))))))))
  nil)

;; (#$not (P . ARGS)) from a rule concluding (#$not (G . ARGS)) for a proper
;; genl-pred G of P.
(defun trans-proper-genl-predicates (predicate)
  (remove predicate (ignore-errors (all-genl-predicates predicate))))

(defun trans-predicate-genlpreds-neg-required (asent)
  ;; [Clyc] 2026-12-27: the same (see TRANS-PREDICATE-NEGATIONPREDS-NEG-REQUIRED)
  (trans-predicate-neg-required asent))

(defun trans-predicate-genlpreds-neg-cost (asent)
  (let ((cost 0))
    (dolist (genl (trans-proper-genl-predicates (atomic-sentence-predicate asent)))
      (incf cost (relevant-num-predicate-rule-index genl :neg)))
    cost))

(defun trans-predicate-genlpreds-neg-rule-select (asent)
  (let ((rules (new-selected-rules)))
    (dolist (genl (trans-proper-genl-predicates (atomic-sentence-predicate asent)))
      (do-transformation-relevant-directions (direction)
        (do-predicate-rule-index (rule genl :sense :neg :direction direction)
          (setf rules (add-selected-rule rule rules)))))
    (finalize-selected-rules rules)))

(defun trans-predicate-genlpreds-neg-rule-filter (asent rule)
  (dolist (genl (trans-proper-genl-predicates (atomic-sentence-predicate asent)))
    (let ((genl-asent (cons genl (atomic-sentence-args asent))))
      (do-transformation-rule-literals (examine rule :neg :predicate genl)
        (when (unify-possible genl-asent examine)
          (return-from trans-predicate-genlpreds-neg-rule-filter t)))))
  nil)

(defun trans-predicate-genlpreds-neg-expand (asent rule)
  (let ((predicate (atomic-sentence-predicate asent)))
    (dolist (genl (trans-proper-genl-predicates predicate))
      (let ((genl-asent (cons genl (atomic-sentence-args asent))))
        (do-transformation-rule-literals (examine rule :neg :predicate genl)
          (let ((v-bindings (transformation-asent-unify genl-asent examine)))
            (when v-bindings
              (transformation-add-node
               rule examine :neg v-bindings
               (list (make-hl-support :genlpreds
                                      (list #$genlPreds predicate genl))))))))))
  nil)

(deflexical *unbound-predicate-transformation-required-modules*
  '(:trans-unbound-predicate-pos :trans-unbound-predicate-neg)
  "[Cyc] Modules which require :allow-unbound-predicate-transformation? to be t to be used")

(defun trans-unbound-predicate-module-p (hl-module)
  (let ((name (hl-module-name hl-module)))
    (member-eq? name *unbound-predicate-transformation-required-modules*)))

;; (defun module-requires-unbound-predicate-transformation? (hl-module) ...) -- active declareFunction, no body

(defun trans-unbound-predicate-pos-required (asent)
  (trans-unbound-predicate-required asent))

(defun trans-unbound-predicate-pos-cost (asent)
  (declare (ignore asent))
  (trans-unbound-predicate-cost :pos))

;; (defun trans-unbound-predicate-neg-required (asent) ...) -- active declareFunction, no body
;; (defun trans-unbound-predicate-neg-cost (asent) ...) -- active declareFunction, no body
;; (defun trans-unbound-predicate-pos-rule-select (asent) ...) -- active declareFunction, no body
;; (defun trans-unbound-predicate-neg-rule-select (asent) ...) -- active declareFunction, no body
;; (defun trans-unbound-predicate-pos-rule-filter (asent rule) ...) -- active declareFunction, no body
;; (defun trans-unbound-predicate-neg-rule-filter (asent rule) ...) -- active declareFunction, no body
;; (defun trans-unbound-predicate-pos-expand (asent rule) ...) -- active declareFunction, no body
;; (defun trans-unbound-predicate-neg-expand (asent rule) ...) -- active declareFunction, no body

(defun trans-unbound-predicate-required (asent)
  (and *unbound-rule-backchain-enabled*
       (not (and *unique-inference-result-bindings*
                 (fully-bound-p asent)
                 ;; [Clyc] was (missing-larkc 32891)
                 (closed-asent-known? asent)))))

(defun trans-unbound-predicate-cost (sense)
  (relevant-num-unbound-rule-index sense))

;; (defun trans-unbound-predicate-rule-select (asent) ...) -- active declareFunction, no body
;; (defun trans-unbound-predicate-rule-filter (asent rule) ...) -- active declareFunction, no body
;; (defun trans-unbound-predicate-expand (asent sense rule) ...) -- active declareFunction, no body

;; [Clyc] RECONSTRUCTED from the modules' documentation: a rule with a
;; variable in the predicate place of a literal, as in
;; (#$implies (#$and (#$isa ?P C) (?P ?X ?Y)) (?P ?Y ?X)), is used for a
;; literal of any predicate when the query says
;; :allow-unbound-predicate-transformation? t. The server does the same
;; (steps-test.sh transkinds, step :UNBOUND2).
(defun unbound-predicate-rules (sense)
  "The rules with a variable predicate in a SENSE literal, in the relevant
microtheories. The index is walked directly: sense, microtheory, direction.
(The iterator of do-unbound-predicate-rule-index was not shipped.)"
  (let ((rules nil)
        (by-mt (get-unbound-rule-subindex sense)))
    (when (intermediate-index-p by-mt)
      (dolist (mt (intermediate-index-keys by-mt))
        (when (relevant-mt? mt)
          (let ((by-direction (intermediate-index-lookup by-mt mt)))
            (when (intermediate-index-p by-direction)
              (dolist (direction (intermediate-index-keys by-direction))
                (let ((final (intermediate-index-lookup by-direction direction)))
                  (when (final-index-p final)
                    (do-set (rule (final-index-set final))
                      (when (assertion-p rule)
                        (push rule rules)))))))))))
    rules))

(defun trans-unbound-predicate-rule-select (sense)
  (let ((rules (new-selected-rules)))
    (dolist (rule (unbound-predicate-rules sense))
      (setf rules (add-selected-rule rule rules)))
    (finalize-selected-rules rules)))

(defun trans-unbound-predicate-rule-filter (asent sense rule)
  (when (rule-relevant-to-proof rule)
    (do-assertion-literals (examine rule :sense sense)
      (when (and (unbound-predicate-literal examine)
                 (unify-possible asent examine))
        (return-from trans-unbound-predicate-rule-filter t))))
  nil)

(defun trans-unbound-predicate-expand (asent sense rule)
  (when (rule-relevant-to-proof rule)
    (do-assertion-literals (examine rule :sense sense)
      (when (unbound-predicate-literal examine)
        (let ((v-bindings (transformation-asent-unify asent examine)))
          (when v-bindings
            (transformation-add-node rule examine sense v-bindings))))))
  nil)

(defun trans-unbound-predicate-pos-rule-select (asent)
  (declare (ignore asent))
  (trans-unbound-predicate-rule-select :pos))

(defun trans-unbound-predicate-pos-rule-filter (asent rule)
  (trans-unbound-predicate-rule-filter asent :pos rule))

(defun trans-unbound-predicate-pos-expand (asent rule)
  (trans-unbound-predicate-expand asent :pos rule))

(defun trans-unbound-predicate-neg-required (asent)
  (trans-unbound-predicate-required asent))

(defun trans-unbound-predicate-neg-cost (asent)
  (declare (ignore asent))
  (trans-unbound-predicate-cost :neg))

(defun trans-unbound-predicate-neg-rule-select (asent)
  (declare (ignore asent))
  (trans-unbound-predicate-rule-select :neg))

(defun trans-unbound-predicate-neg-rule-filter (asent rule)
  (trans-unbound-predicate-rule-filter asent :neg rule))

(defun trans-unbound-predicate-neg-expand (asent rule)
  (trans-unbound-predicate-expand asent :neg rule))

(deflexical *hl-predicate-transformation-required-modules*
  '(:trans-isa-pos :trans-isa-neg :trans-genls-pos :trans-genls-neg
    :trans-genl-mt-pos :trans-genl-mt-neg)
  "[Cyc] Transformation modules which require :allow-hl-predicate-transformation? to be t to be used. Exception is trans-isa-pos - which can be used when #$collectionBackchainEncouraged.")

;; (defun module-requires-hl-predicate-transformation? (hl-module) ...) -- active declareFunction, no body

;;; [Clyc] RECONSTRUCTED 2026-12-29 (steps test isabc). The functions of
;;; :TRANS-ISA-POS and :TRANS-GENLS-POS had no bodies, so a backward rule
;;; that concludes (#$isa ?X COL) or (#$genls ?C COL) was never used: such a
;;; rule is filed under COL in the isa (genls) rule index, not under the
;;; predicate. From the modules' documentation and the server's answers: the
;;; literal (#$isa T COL) is proved from a rule that concludes #$isa of COL
;;; or of a spec of COL, and the #$genls link goes in as a further support.
;;; The planner uses these tactics only when the query allows it
;;; (:allow-hl-predicate-transformation?) or the collection is marked for
;;; backchaining (INFERENCE-CHOOSES-TO-THROW-AWAY-ALL-TRANSFORMATIONS-ON-
;;; PROBLEM-INT). The #$genlMt pair works the same way over the genlMt rule
;;; index and the microtheory hierarchy (steps test mtrule).
;;; 2026-12-29, later (steps test isaneg): the negative modules too. The
;;; literal (#$not (#$isa T COL)) is proved from a rule that has
;;; (#$isa ?X G) as a negative literal, G being COL or a genl of COL: a rule
;;; that concludes (#$not (#$isa ?X G)), or one with (#$isa ?X G) in its
;;; antecedent read backwards.
(defvar *clyc-hl-rule-collections-cache* nil
  "[Clyc] (STAMP . TABLE): TABLE maps (PREDICATE . SENSE) to the terms C such
that some rule has the literal (PREDICATE <whatever> C) with SENSE, PREDICATE
being #$isa, #$genls or #$genlMt, for the state of the KB named by STAMP.")

(defun clyc-hl-rule-collections (predicate &optional (sense :pos))
  "[Clyc] The terms C such that some rule has the literal
(PREDICATE <whatever> C) with SENSE; PREDICATE is #$isa, #$genls or #$genlMt."
  (let ((stamp (list (assertion-count) (and *rule-set* (set-size *rule-set*)))))
    (unless (equal stamp (car *clyc-hl-rule-collections-cache*))
      (let ((table (make-hash-table :test #'equal)))
        (when *rule-set*
          (do-set (rule *rule-set*)
            (when (and (assertion-p rule) (valid-assertion? rule))
              (let ((cnf (ignore-errors (assertion-cnf rule))))
                (flet ((note (asent lit-sense)
                         (when (and (consp asent) (proper-list-p asent) (= 3 (length asent))
                                    (fort-p (third asent))
                                    (member (first asent) (list #$isa #$genls #$genlMt)))
                           (pushnew (third asent) (gethash (cons (first asent) lit-sense) table)))))
                  (dolist (asent (ignore-errors (pos-lits cnf))) (note asent :pos))
                  (dolist (asent (ignore-errors (neg-lits cnf))) (note asent :neg)))))))
        (setf *clyc-hl-rule-collections-cache* (cons stamp table))))
    (values (gethash (cons predicate sense) (cdr *clyc-hl-rule-collections-cache*)))))

(defun clyc-hl-rule-specs (asent &optional (sense :pos))
  "[Clyc] The terms whose rules bear on ASENT: for a positive literal its
collection (microtheory) and the specs of it that some rule concludes the
predicate of; for a negative one its collection and the genls of it that some
rule has in a negative literal."
  (let ((predicate (atomic-sentence-predicate asent))
        (collection (atomic-sentence-arg2 asent)))
    (when (fort-p collection)
      (flet ((below? (lower upper)
               (if (eq predicate #$genlMt)
                   (ignore-errors (genl-mt? lower upper))
                   (ignore-errors (genl? lower upper)))))
        (remove-if-not (lambda (other)
                         (or (eq other collection)
                             (if (eq sense :pos)
                                 (below? other collection)
                                 (below? collection other))))
                       (clyc-hl-rule-collections predicate sense))))))

(defmacro clyc-do-hl-rule-index ((rule-var predicate collection sense direction) &body body)
  `(cond ((eq ,predicate #$isa)
          (do-isa-rule-index (,rule-var ,collection :sense ,sense :direction ,direction) ,@body))
         ((eq ,predicate #$genls)
          (do-genls-rule-index (,rule-var ,collection :sense ,sense :direction ,direction) ,@body))
         (t
          (do-genl-mt-rule-index (,rule-var ,collection :sense ,sense :direction ,direction) ,@body))))

(defun clyc-trans-hl-cost (asent sense)
  (let ((predicate (atomic-sentence-predicate asent))
        (count 0))
    (dolist (other (clyc-hl-rule-specs asent sense))
      (do-transformation-relevant-directions (direction)
        (clyc-do-hl-rule-index (rule predicate other sense direction)
          (when rule (incf count)))))
    count))

(defun clyc-trans-hl-required (asent sense)
  (and (fort-p (atomic-sentence-arg2 asent))
       (or (eq sense :neg) (trans-predicate-required asent))
       (clyc-hl-rule-specs asent sense)
       t))

(defun clyc-trans-hl-rule-select (asent sense)
  (let ((predicate (atomic-sentence-predicate asent))
        (rules (new-selected-rules)))
    (dolist (other (clyc-hl-rule-specs asent sense))
      (do-transformation-relevant-directions (direction)
        (clyc-do-hl-rule-index (rule predicate other sense direction)
          (setf rules (add-selected-rule rule rules)))))
    (finalize-selected-rules rules)))

(defun clyc-trans-hl-rule-filter (asent sense rule)
  (let ((predicate (atomic-sentence-predicate asent)))
    (dolist (other (clyc-hl-rule-specs asent sense))
      (let ((other-asent (list predicate (atomic-sentence-arg1 asent) other)))
        (do-transformation-rule-literals (examine rule sense :predicate predicate)
          (when (and (eq (atomic-sentence-arg2 examine) other)
                     (unify-possible other-asent examine))
            (return-from clyc-trans-hl-rule-filter t))))))
  nil)

(defun clyc-trans-hl-expand (asent sense rule)
  (let ((predicate (atomic-sentence-predicate asent))
        (collection (atomic-sentence-arg2 asent)))
    (dolist (other (clyc-hl-rule-specs asent sense))
      (let ((other-asent (list predicate (atomic-sentence-arg1 asent) other)))
        (do-transformation-rule-literals (examine rule sense :predicate predicate)
          (when (eq (atomic-sentence-arg2 examine) other)
            (let ((v-bindings (transformation-asent-unify other-asent examine)))
              (when v-bindings
                (if (eq other collection)
                    (transformation-add-node rule examine sense v-bindings)
                    (transformation-add-node
                     rule examine sense v-bindings
                     (list (if (eq predicate #$genlMt)
                               (make-hl-support
                                :genlmt (if (eq sense :pos)
                                            (list #$genlMt other collection)
                                            (list #$genlMt collection other)))
                               (make-hl-support
                                :genls (if (eq sense :pos)
                                           (list #$genls other collection)
                                           (list #$genls collection other))))))))))))))
  nil)

(defun trans-isa-pos-required (asent) (clyc-trans-hl-required asent :pos))
(defun trans-isa-pos-cost (asent) (clyc-trans-hl-cost asent :pos))
(defun trans-isa-pos-rule-select (asent) (clyc-trans-hl-rule-select asent :pos))
(defun trans-isa-pos-rule-filter (asent rule) (clyc-trans-hl-rule-filter asent :pos rule))
(defun trans-isa-pos-expand (asent rule) (clyc-trans-hl-expand asent :pos rule))
(defun trans-genls-pos-required (asent) (clyc-trans-hl-required asent :pos))
(defun trans-genls-pos-cost (asent) (clyc-trans-hl-cost asent :pos))
(defun trans-genls-pos-rule-select (asent) (clyc-trans-hl-rule-select asent :pos))
(defun trans-genls-pos-rule-filter (asent rule) (clyc-trans-hl-rule-filter asent :pos rule))
(defun trans-genls-pos-expand (asent rule) (clyc-trans-hl-expand asent :pos rule))
(defun trans-isa-neg-required (asent) (clyc-trans-hl-required asent :neg))
(defun trans-isa-neg-cost (asent) (clyc-trans-hl-cost asent :neg))
(defun trans-isa-neg-rule-select (asent) (clyc-trans-hl-rule-select asent :neg))
(defun trans-isa-neg-rule-filter (asent rule) (clyc-trans-hl-rule-filter asent :neg rule))
(defun trans-isa-neg-expand (asent rule) (clyc-trans-hl-expand asent :neg rule))
(defun trans-genls-neg-required (asent) (clyc-trans-hl-required asent :neg))
(defun trans-genls-neg-cost (asent) (clyc-trans-hl-cost asent :neg))
(defun trans-genls-neg-rule-select (asent) (clyc-trans-hl-rule-select asent :neg))
(defun trans-genls-neg-rule-filter (asent rule) (clyc-trans-hl-rule-filter asent :neg rule))
(defun trans-genls-neg-expand (asent rule) (clyc-trans-hl-expand asent :neg rule))
(defun trans-genl-mt-pos-required (asent) (clyc-trans-hl-required asent :pos))
(defun trans-genl-mt-pos-cost (asent) (clyc-trans-hl-cost asent :pos))
(defun trans-genl-mt-pos-rule-select (asent) (clyc-trans-hl-rule-select asent :pos))
(defun trans-genl-mt-pos-rule-filter (asent rule) (clyc-trans-hl-rule-filter asent :pos rule))
(defun trans-genl-mt-pos-expand (asent rule) (clyc-trans-hl-expand asent :pos rule))
(defun trans-genl-mt-neg-required (asent) (clyc-trans-hl-required asent :neg))
(defun trans-genl-mt-neg-cost (asent) (clyc-trans-hl-cost asent :neg))
(defun trans-genl-mt-neg-rule-select (asent) (clyc-trans-hl-rule-select asent :neg))
(defun trans-genl-mt-neg-rule-filter (asent rule) (clyc-trans-hl-rule-filter asent :neg rule))
(defun trans-genl-mt-neg-expand (asent rule) (clyc-trans-hl-expand asent :neg rule))

;; (defun inference-memoized-all-specs-internal (collection &optional mt) ...) -- active declareFunction, no body
;; (defun inference-memoized-all-specs (collection &optional mt) ...) -- active declareFunction, no body
;; (defun trans-isa-pos-rule-select-count-internal (collection mt) ...) -- active declareFunction, no body
;; (defun trans-isa-pos-rule-select-count (collection mt) ...) -- active declareFunction, no body
;; (defun trans-isa-pos-expand-int (asent rule) ...) -- active declareFunction, no body
;; (defun trans-isa-neg-expand-int (asent rule) ...) -- active declareFunction, no body
;; (defun trans-genls-pos-expand-int (asent rule) ...) -- active declareFunction, no body
;; (defun trans-genls-neg-expand-int (asent rule) ...) -- active declareFunction, no body
;; (defun inference-memoized-all-spec-mts-internal (mt &optional mt-mt) ...) -- active declareFunction, no body
;; (defun inference-memoized-all-spec-mts (mt &optional mt-mt) ...) -- active declareFunction, no body
;; (defun trans-genl-mt-pos-expand-int (asent rule) ...) -- active declareFunction, no body
;; (defun trans-genl-mt-neg-expand-int (asent rule) ...) -- active declareFunction, no body
;; [Clyc] The functions of the #$abnormal module had no bodies.
;; RECONSTRUCTED: (#$abnormal <values> <rule>) is proved from the rules that
;; conclude #$abnormal of that rule, which is how an #$exceptWhen is stored;
;; they are kept in the rule's exception index, not under the predicate.
(defun trans-abnormal-rules (asent)
  (let ((rule (atomic-sentence-arg2 asent)))
    (when (assertion-p rule)
      (ignore-errors (gather-exception-rule-index rule)))))

(defun trans-abnormal-cost (asent)
  (length (trans-abnormal-rules asent)))

(defun trans-abnormal-rule-select (asent)
  (copy-list (trans-abnormal-rules asent)))

(defun trans-abnormal-expand-int (asent rule)
  (do-transformation-rule-literals (examine rule :pos :predicate #$abnormal)
    (let ((v-bindings (transformation-asent-unify asent examine)))
      (when v-bindings
        (transformation-add-node rule examine :pos v-bindings))))
  nil)

(defun trans-abnormal-rule-filter (asent rule)
  (do-transformation-rule-literals (examine rule :pos :predicate #$abnormal)
    (when (unify-possible asent examine)
      (return-from trans-abnormal-rule-filter t)))
  nil)

(defun trans-abnormal-expand (asent rule)
  (trans-abnormal-expand-int asent rule))
;; (defun transformation-abduction-to-specs-required (asent &optional mt) ...) -- active declareFunction, no body
;; (defun find-genls-definitional-rules () ...) -- active declareFunction, no body
;; (defun transformation-abduction-to-specs-rule-select (asent) ...) -- active declareFunction, no body
;; (defun transformation-abduction-to-specs-rule-filter (asent rule) ...) -- active declareFunction, no body
;; (defun transformation-abduction-to-specs-expand (asent rule) ...) -- active declareFunction, no body

(defparameter *genls-definitional-sentence*
  (list #$implies
        (list #$and
              (list #$isa '?obj '?subset)
              (list #$genls '?subset '?superset))
        (list #$isa '?obj '?superset)))

(defparameter *genls-definitional-rules* nil)

;; Setup phase (toplevel forms)

(toplevel
  (inference-transformation-module :trans-predicate-pos
    (list :sense :pos
          :required-pattern (cons :fort :anything)
          :required 'trans-predicate-pos-required
          :cost 'trans-predicate-pos-cost
          :rule-select 'trans-predicate-pos-rule-select
          :rule-filter 'trans-predicate-pos-rule-filter
          :expand 'trans-predicate-pos-expand
          :documentation "(<predicate> . <whatever>)
where <predicate> is a FORT
from a rule concluding to <predicate>
using the predicate rule indexing in the KB"
          :example "(#$likesAsFriend #$AbrahamLincoln ?WHO)
from a rule concluding to #$likesAsFriend")))

(toplevel
  (inference-transformation-module :trans-predicate-neg
    (list :sense :neg
          :required-pattern (cons :fort :anything)
          :required 'trans-predicate-neg-required
          :cost 'trans-predicate-neg-cost
          :rule-select 'trans-predicate-neg-rule-select
          :rule-filter 'trans-predicate-neg-rule-filter
          :expand 'trans-predicate-neg-expand
          :documentation "(#$not (<predicate> . <whatever>))
where <predicate> is a FORT
from a rule concluding from <predicate>
using the predicate rule indexing in the KB"
          :example "(#$not (#$likesAsFriend #$AbrahamLincoln ?WHO))
from a rule concluding from #$likesAsFriend")))

(toplevel (note-memoized-function 'trans-predicate-rule-select-int))
(toplevel (note-memoized-function 'trans-predicate-genlpreds-pos-rule-select-int))

(toplevel
  (inference-transformation-module :trans-predicate-genlpreds-pos
    (list :sense :pos
          :required-pattern (cons (list :and :fort (list :test 'inference-some-spec-pred-or-inverse?)) :anything)
          :required 'trans-predicate-genlpreds-pos-required
          :cost 'trans-predicate-genlpreds-pos-cost
          :rule-select 'trans-predicate-genlpreds-pos-rule-select
          :rule-filter 'trans-predicate-genlpreds-pos-rule-filter
          :expand 'trans-predicate-genlpreds-pos-expand
          :documentation "(<predicate> . <whatever>)
where <predicate> is a FORT with some spec-preds
from a rule concluding to a spec-pred of <predicate>
using the predicate rule indexing in the KB"
          :example "(#$acquaintedWith #$AbrahamLincoln ?WHO)
from (#$genlPreds #$likesAsFriend #$acquaintedWith)
and a rule concluding to #$likesAsFriend")))

;; [Clyc] NEW 2026-12-28: the module of the server that LarKC does not have at
;; all, known from the tactics of its problem store (TRANS-PREDICATE-GENLINVERSE-POS
;; on (r0 ?X ?Y), where (#$genlInverse r1 r0) holds and a rule concludes r1;
;; probe tc4s). A rule that concludes a spec-inverse of the predicate is used
;; with the two arguments exchanged, and the #$genlInverse link goes in as a
;; further support, as the #$genlPreds link does in the module above.
(defun clyc-spec-inverses-with-rules (predicate)
  "The spec-inverses of PREDICATE that some rule concludes, and the number of
those rules."
  (let ((result nil) (count 0))
    ;; 2026-12-29: not the predicate itself. With (#$genlInverse R R) the
    ;; server does not turn round what a rule concludes of R (nor a stored
    ;; fact of R); Clyc did the first (steps tests selfinv, toq4).
    (dolist (spec-inverse (remove predicate (ignore-errors (inference-all-spec-inverses predicate))))
      (let ((n 0))
        (do-transformation-relevant-directions (direction)
          (do-predicate-rule-index (rule spec-inverse :sense :pos :direction direction)
            (when rule (incf n))))
        (when (plusp n)
          (push spec-inverse result)
          (incf count n))))
    (values (nreverse result) count)))

(defun trans-predicate-genlinverse-pos-required (asent)
  (and (el-binary-formula-p asent)
       (trans-predicate-genlpreds-required asent)))

(defun trans-predicate-genlinverse-pos-cost (asent)
  (multiple-value-bind (spec-inverses cost)
      (clyc-spec-inverses-with-rules (atomic-sentence-predicate asent))
    (declare (ignore spec-inverses))
    cost))

(defun trans-predicate-genlinverse-pos-rule-select (asent)
  (let ((rules (new-selected-rules)))
    (dolist (spec-inverse (clyc-spec-inverses-with-rules (atomic-sentence-predicate asent)))
      (do-transformation-relevant-directions (direction)
        (do-predicate-rule-index (rule spec-inverse :sense :pos :direction direction)
          (setf rules (add-selected-rule rule rules)))))
    (finalize-selected-rules rules)))

(defun trans-predicate-genlinverse-pos-rule-filter (asent rule)
  (dolist (spec-inverse (clyc-spec-inverses-with-rules (atomic-sentence-predicate asent)))
    (let ((inverse-asent (list spec-inverse (atomic-sentence-arg2 asent) (atomic-sentence-arg1 asent))))
      (do-transformation-rule-literals (examine rule :pos :predicate spec-inverse)
        (when (unify-possible inverse-asent examine)
          (return-from trans-predicate-genlinverse-pos-rule-filter t)))))
  nil)

(defun trans-predicate-genlinverse-pos-expand (asent rule)
  (let ((predicate (atomic-sentence-predicate asent)))
    (dolist (spec-inverse (clyc-spec-inverses-with-rules predicate))
      (let ((inverse-asent (list spec-inverse (atomic-sentence-arg2 asent) (atomic-sentence-arg1 asent))))
        (do-transformation-rule-literals (examine rule :pos :predicate spec-inverse)
          (let ((v-bindings (transformation-asent-unify inverse-asent examine)))
            (when v-bindings
              (transformation-add-node
               rule examine :pos v-bindings
               (list (make-hl-support :genlpreds
                                      (list #$genlInverse spec-inverse predicate))))))))))
  nil)

(toplevel
  (inference-transformation-module :trans-predicate-genlinverse-pos
    (list :sense :pos
          :required-pattern (list (list :and :fort (list :test 'inference-some-spec-pred-or-inverse?))
                                  :anything :anything)
          :required 'trans-predicate-genlinverse-pos-required
          :cost 'trans-predicate-genlinverse-pos-cost
          :rule-select 'trans-predicate-genlinverse-pos-rule-select
          :rule-filter 'trans-predicate-genlinverse-pos-rule-filter
          :expand 'trans-predicate-genlinverse-pos-expand
          :documentation "(<predicate> <arg1> <arg2>)
where <predicate> is a FORT with some spec-inverses
from a rule concluding to a spec-inverse of <predicate>, the arguments exchanged"
          :example "(#$parents ?WHO #$AbrahamLincoln)
from (#$genlInverse #$children #$parents)
and a rule concluding to #$children")))

(toplevel
  (inference-transformation-module :trans-predicate-genlpreds-neg
    (list :sense :neg
          :required-pattern (cons (list :and :fort (list :test 'inference-some-genl-pred-or-inverse?)) :anything)
          :required 'trans-predicate-genlpreds-neg-required
          :cost 'trans-predicate-genlpreds-neg-cost
          :rule-select 'trans-predicate-genlpreds-neg-rule-select
          :rule-filter 'trans-predicate-genlpreds-neg-rule-filter
          :expand 'trans-predicate-genlpreds-neg-expand
          :documentation "(#$not (<predicate> . <whatever>))
where <predicate> is a FORT with some genl-preds
from a rule concluding from a genl-pred of <predicate>
using the predicate rule indexing in the KB"
          :example "(#$not (#$likesAsFriend #$AbrahamLincoln ?WHO))
from (#$genlPreds #$likesAsFriend #$acquaintedWith)
and a rule concluding from #$acquaintedWith")))

(toplevel
  (inference-transformation-module :trans-predicate-negationpreds-neg
    (list :sense :neg
          :required-pattern (cons (list :and :fort (list :test 'inference-some-negation-pred-or-inverse?)) :anything)
          :required 'trans-predicate-negationpreds-neg-required
          :cost 'trans-predicate-negationpreds-neg-cost
          :rule-select 'trans-predicate-negationpreds-neg-rule-select
          :rule-filter 'trans-predicate-negationpreds-neg-rule-filter
          :expand 'trans-predicate-negationpreds-neg-expand
          :documentation "(#$not (<predicate> . <whatever>))
where <predicate> is a FORT with some negationPreds,
either asserted or inferrable via genlPreds,
from a rule concluding to a negationPred of <predicate>
using the predicate rule indexing in the KB"
          :example "(#$not (#$likesAsFriend #$AbrahamLincoln ?WHO))
from (#$negationPreds #$likesAsFriend #$hates)
and a rule concluding to #$hates")))

(toplevel
  (inference-transformation-module :trans-predicate-symmetry-pos
    (list :sense :pos
          :required-pattern (list :and
                                  (list :fort :anything :anything)
                                  (cons (list :test 'inference-symmetric-predicate?) :anything))
          :cost 'trans-predicate-symmetry-pos-cost
          :rule-select 'trans-predicate-symmetry-pos-rule-select
          :rule-filter 'trans-predicate-symmetry-pos-rule-filter
          :expand 'trans-predicate-symmetry-pos-expand
          :documentation "(<predicate> <whatever> <whatever>)
where <predicate> is a FORT
and (#$isa <predicate> #$SymmetricBinaryPredicate)
from a rule concluding to <predicate>
using the predicate rule indexing in the KB"
          :example "(#$bordersOn #$Canada ?WHAT)
from (#$isa #$bordersOn #$SymmetricBinaryPredicate)
and a rule concluding to #$bordersOn")))

(toplevel
  (inference-transformation-module :trans-predicate-symmetry-neg
    (list :sense :neg
          :required-pattern (list :and
                                  (list :fort :anything :anything)
                                  (cons (list :test 'inference-symmetric-predicate?) :anything))
          :cost 'trans-predicate-symmetry-neg-cost
          :rule-select 'trans-predicate-symmetry-neg-rule-select
          :rule-filter 'trans-predicate-symmetry-neg-rule-filter
          :expand 'trans-predicate-symmetry-neg-expand
          :documentation "(#$not (<predicate> <whatever> <whatever>))
where <predicate> is a FORT
and (#$isa <predicate> #$SymmetricBinaryPredicate)
from a rule concluding from <predicate>
using the predicate rule indexing in the KB"
          :example "(#$not (#$bordersOn #$Canada ?WHAT))
from (#$isa #$bordersOn #$SymmetricBinaryPredicate)
and a rule concluding from #$bordersOn")))

(toplevel
  (inference-transformation-module :trans-predicate-commutative-pos
    (list :sense :pos
          :required-pattern (list :and
                                  (list* :fort :anything :anything :anything :anything)
                                  (cons (list :test 'inference-commutative-predicate-p) :anything))
          :cost 'trans-predicate-commutative-pos-cost
          :rule-select 'trans-predicate-commutative-pos-rule-select
          :rule-filter 'trans-predicate-commutative-pos-rule-filter
          :expand 'trans-predicate-commutative-pos-expand
          :documentation "(<predicate> . <args>)
where <predicate> is a FORT
there are at least 3 args in <args>
and (#$isa <predicate> #$CommutativePredicate)
from a rule concluding to <predicate>
using the predicate rule indexing in the KB"
          :example "(#$collinear <point A> <point B> <point C>)
from (#$isa #$collinear #$CommutativePredicate)
and a rule concluding to #$collinear")))

(toplevel
  (inference-transformation-module :trans-predicate-commutative-neg
    (list :sense :neg
          :required-pattern (list :and
                                  (list* :fort :anything :anything :anything :anything)
                                  (cons (list :test 'inference-commutative-predicate-p) :anything))
          :cost 'trans-predicate-commutative-neg-cost
          :rule-select 'trans-predicate-commutative-neg-rule-select
          :rule-filter 'trans-predicate-commutative-neg-rule-filter
          :expand 'trans-predicate-commutative-neg-expand
          :documentation "(#$not (<predicate> . <args>))
where <predicate> is a FORT
there are at least 3 args in <args>
and (#$isa <predicate> #$CommutativePredicate)
from a rule concluding from <predicate>
using the predicate rule indexing in the KB"
          :example "(#$not (#$collinear <point A> <point B> <point C>))
from (#$isa #$collinear #$CommutativePredicate)
and a rule concluding from #$collinear")))

(toplevel
  (inference-transformation-module :trans-predicate-partially-commutative-pos
    (list :sense :pos
          :required-pattern (list :and
                                  (list* :fort :anything :anything :anything :anything)
                                  (cons (list :test 'inference-partially-commutative-predicate-p) :anything))
          :cost 'trans-predicate-partially-commutative-pos-cost
          :rule-select 'trans-predicate-partially-commutative-pos-rule-select
          :rule-filter 'trans-predicate-partially-commutative-pos-rule-filter
          :expand 'trans-predicate-partially-commutative-pos-expand
          :documentation "(<predicate> <whatever> <whatever>)
where <predicate> is a FORT
and (#$isa <predicate> #$PartiallyCommutativePredicate)
from a rule concluding to <predicate>
using the predicate rule indexing in the KB"
          :example "(distanceBetween PlanetEarth Sun ((Mega Mile) 93))
from (#$isa #$distanceBetween #$PartiallyCommutativePredicate)
and  (#$commutativeInArgs #$distanceBetween 1 2)
and a rule concluding to #$distanceBetween")))

(toplevel
  (inference-transformation-module :trans-predicate-partially-commutative-neg
    (list :sense :neg
          :required-pattern (list :and
                                  (list* :fort :anything :anything :anything :anything)
                                  (cons (list :test 'inference-partially-commutative-predicate-p) :anything))
          :cost 'trans-predicate-partially-commutative-neg-cost
          :rule-select 'trans-predicate-partially-commutative-neg-rule-select
          :rule-filter 'trans-predicate-partially-commutative-neg-rule-filter
          :expand 'trans-predicate-partially-commutative-neg-expand
          :documentation "(#$not (<predicate> <whatever> <whatever>))
where <predicate> is a FORT
and (#$isa <predicate> #$PartiallyCommutativePredicate)
from a rule concluding from <predicate>
using the predicate rule indexing in the KB"
          :example "(not (distanceBetween PlanetEarth Sun (Inch 93)))
from (#$isa #$distanceBetween #$PartiallyCommutativePredicate)
and  (#$commutativeInArgs #$distanceBetween 1 2)
and a rule concluding from #$distanceBetween")))

(toplevel
  (inference-transformation-module :trans-predicate-asymmetry
    (list :sense :neg
          :required-pattern (list :and
                                  (list :fort :anything :anything)
                                  (cons (list :test 'inference-asymmetric-predicate?) :anything))
          :cost 'trans-predicate-asymmetry-cost
          :rule-select 'trans-predicate-asymmetry-rule-select
          :rule-filter 'trans-predicate-asymmetry-rule-filter
          :expand 'trans-predicate-asymmetry-expand
          :documentation "(#$not (<predicate> <whatever> <whatever>))
where <predicate> is a FORT
and (#$isa <predicate> #$AsymmetricBinaryPredicate)
from a rule concluding to <predicate>
using the predicate rule indexing in the KB"
          :example "(#$not (#$northOf ?WHAT #$Canada))
from (#$isa #$northOf #$AsymmetricBinaryPredicate)
and a rule concluding to #$northOf")))

(toplevel
  (inference-transformation-module :trans-unbound-predicate-pos
    (list :sense :pos
          :required 'trans-unbound-predicate-pos-required
          :cost 'trans-unbound-predicate-pos-cost
          :rule-select 'trans-unbound-predicate-pos-rule-select
          :rule-filter 'trans-unbound-predicate-pos-rule-filter
          :expand 'trans-unbound-predicate-pos-expand
          :documentation "(<whatever> . <whatever>)
from a rule concluding to a sentence with a variable as the predicate
using the unbound predicate rule indexing in the KB"
          :example "(#$implies
      (#$and (#$isa ?ORDER #$MathematicalOrdering) (#$baseSet ?ORDER ?SET)
       (#$orderingRelations ?ORDER ?PRED) (#$elementOf ?X ?SET)
       (#$elementOf ?Y ?SET) (?PRED ?X ?Y) (#$elementOf ?Z ?SET)
       (?PRED ?Y ?Z))
      (?PRED ?X ?Z))")))

(toplevel
  (inference-transformation-module :trans-unbound-predicate-neg
    (list :sense :neg
          :required 'trans-unbound-predicate-neg-required
          :cost 'trans-unbound-predicate-neg-cost
          :rule-select 'trans-unbound-predicate-neg-rule-select
          :rule-filter 'trans-unbound-predicate-neg-rule-filter
          :expand 'trans-unbound-predicate-neg-expand
          :documentation "(#$not (<whatever> . <whatever>))
from a rule concluding from a sentence with a variable as the predicate
using the unbound predicate rule indexing in the KB"
          :example "no current example")))

(toplevel (note-memoized-function 'inference-memoized-all-specs))
(toplevel (note-memoized-function 'trans-isa-pos-rule-select-count))

(toplevel
  (inference-transformation-module :trans-isa-pos
    (list :sense :pos
          :predicate #$isa
          :required-pattern (list #$isa :anything :fort)
          :required 'trans-isa-pos-required
          :cost 'trans-isa-pos-cost
          :rule-select 'trans-isa-pos-rule-select
          :rule-filter 'trans-isa-pos-rule-filter
          :expand 'trans-isa-pos-expand
          :documentation "(#$isa <whatever> <collection>)
where <collection> is a FORT
from a rule concluding to a spec of <collection>
using the isa rule indexing in the KB"
          :example "(#$isa #$AbrahamLincoln #$FamousPerson)
from (#$genls #$UnitedStatesPresident #$FamousPerson)
and a rule concluding to #$isa #$UnitedStatesPresident")))

(toplevel
  (inference-transformation-module :trans-isa-neg
    (list :sense :neg
          :predicate #$isa
          :required-pattern (list #$isa :anything :fort)
          :required 'trans-isa-neg-required
          :cost 'trans-isa-neg-cost
          :rule-select 'trans-isa-neg-rule-select
          :rule-filter 'trans-isa-neg-rule-filter
          :expand 'trans-isa-neg-expand
          :documentation "(#$not (#$isa <whatever> <collection>))
where <collection> is a FORT
from a rule concluding from a genl of <collection>
using the isa rule indexing in the KB"
          :example "(#$not (#$isa #$AbrahamLincoln #$FrenchPerson))
from (#$genls #$FrenchPerson #$EuropeanPerson)
and a rule concluding from #$isa #$EuropeanPerson")))

(toplevel
  (inference-transformation-module :trans-genls-pos
    (list :sense :pos
          :predicate #$genls
          :required-pattern (list #$genls :anything :fort)
          :required 'trans-genls-pos-required
          :cost 'trans-genls-pos-cost
          :rule-select 'trans-genls-pos-rule-select
          :rule-filter 'trans-genls-pos-rule-filter
          :expand 'trans-genls-pos-expand
          :documentation "(#$genls <whatever> <collection>)
where <collection> is a FORT
from a rule concluding to a spec of <collection>
using the genls rule indexing in the KB"
          :example "(#$genls #$UnitedStatesPresident #$FamousPerson)
from (#$genls #$WorldLeader #$FamousPerson)
and a rule concluding to (#$genls ?X #$WorldLeader)")))

(toplevel
  (inference-transformation-module :trans-genls-neg
    (list :sense :neg
          :predicate #$genls
          :required-pattern (list #$genls :anything :fort)
          :required 'trans-genls-neg-required
          :cost 'trans-genls-neg-cost
          :rule-select 'trans-genls-neg-rule-select
          :rule-filter 'trans-genls-neg-rule-filter
          :expand 'trans-genls-neg-expand
          :documentation "(#$not (#$genls <whatever> <collection>))
where <collection> is a FORT
from a rule concluding from a genl of <collection>
using the genls rule indexing in the KB"
          :example "(#$not (#$genls #$UnitedStatesPresident #$FrenchPerson))
from (#$genls #$FrenchPerson #$EuropeanPerson)
and a rule concluding from (#$genls ?X #$EuropeanPerson)")))

(toplevel (note-memoized-function 'inference-memoized-all-spec-mts))

(toplevel
  (inference-transformation-module :trans-genl-mt-pos
    (list :sense :pos
          :predicate #$genlMt
          :required-pattern (list #$genlMt :anything (list :test 'hlmt-p))
          :required 'trans-genl-mt-pos-required
          :cost 'trans-genl-mt-pos-cost
          :rule-select 'trans-genl-mt-pos-rule-select
          :rule-filter 'trans-genl-mt-pos-rule-filter
          :expand 'trans-genl-mt-pos-expand
          :documentation "(#$genlMt <whatever> <microtheory>)
where <microtheory> is a FORT
from a rule concluding to a spec of <microtheory>
using the genlMt rule indexing in the KB"
          :example "(#$genlMt #$UnitedStatesPresidentsMt #$FamousPeopleMt)
from (#$genlMt #$WorldLeadersMt #$FamousPeopleMt)
and a rule concluding to (#$genlMt ?X #$WorldLeadersMt)")))

(toplevel
  (inference-transformation-module :trans-genl-mt-neg
    (list :sense :neg
          :predicate #$genlMt
          :required-pattern (list #$genlMt :anything (list :test 'hlmt-p))
          :required 'trans-genl-mt-neg-required
          :cost 'trans-genl-mt-neg-cost
          :rule-select 'trans-genl-mt-neg-rule-select
          :rule-filter 'trans-genl-mt-neg-rule-filter
          :expand 'trans-genl-mt-neg-expand
          :documentation "(#$not (#$genlMt <whatever> <microtheory>))
where <microtheory> is a FORT
from a rule concluding from a genl of <microtheory>
using the genlMt rule indexing in the KB"
          :example "(#$not (#$genlMt #$UnitedStatesPresidentsMt #$FrenchPeopleMt))
from (#$genlMt #$FrenchPeopleMt #$EuropeanPeopleMt)
and a rule concluding from (#$genlMt ?X #$EuropeanPeopleMt)")))

(toplevel
  (inference-transformation-module :trans-abnormal
    (list :sense :pos
          :predicate #$abnormal
          :required-pattern (list #$abnormal :anything :assertion)
          :exclusive t
          :cost 'trans-abnormal-cost
          :rule-select 'trans-abnormal-rule-select
          :rule-filter 'trans-abnormal-rule-filter
          :expand 'trans-abnormal-expand)))

(toplevel
  (inference-transformation-module :transformation-abduction-to-specs
    (list :sense :pos
          :arity 2
          :predicate #$isa
          :required-pattern (list #$isa :fort :fully-bound)
          :required 'transformation-abduction-to-specs-required
          :cost-expression '*default-abduction-cost*
          :rule-select 'transformation-abduction-to-specs-rule-select
          :rule-filter 'transformation-abduction-to-specs-rule-filter
          :expand 'transformation-abduction-to-specs-expand
          :documentation "(#$isa <fort> <fully-bound>)
   where the asent is deemed abducible, and the problem store allows abduction,
   using #$genls rules."
          :example "(#$isa #$GeorgeWBush #$Parent)")))

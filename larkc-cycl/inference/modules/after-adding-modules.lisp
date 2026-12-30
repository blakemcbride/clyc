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

(deflexical *cycl-functions-used-as-after-addings* '(clear-paraphrase-caches))

(defparameter *inside-clear-genls-dependent-caches?* nil
  "[Cyc] Protection against infinite recursion.")

(defparameter *inside-clear-isa-dependent-caches?* nil
  "[Cyc] Protection against infinite recursion.")

(defparameter *inside-clear-quoted-isa-dependent-caches?* nil
  "[Cyc] Protection against infinite recursion.")

(defparameter *true-rule-template* (list #$implies
                                         (list #$trueRule '?template '?formula)
                                         '?formula))

(defglobal *true-rule-defining-mt* #$CoreCycLMt)

;; Functions in declareFunction order:

;; [Clyc] The bodies of the four hooks below were stripped. RECONSTRUCTED from
;; their names: an #$afterAdding or #$afterRemoving assertion has changed, so
;; the table that maps a predicate to its hooks is dropped and is built again
;; when next wanted.
(defun decache-after-addings (argument assertion)
  (declare (ignore argument assertion))
  (setf *gaf-after-addings-hash* nil)
  nil)
(defun decache-after-removings (argument assertion)
  (declare (ignore argument assertion))
  (setf *gaf-after-removings-hash* nil)
  nil)
(defun decache-rule-after-addings (argument assertion)
  (declare (ignore argument assertion))
  (clear-rule-after-addings)
  nil)
(defun decache-rule-after-removings (argument assertion)
  (declare (ignore argument assertion))
  (clear-rule-after-removings)
  nil)

(defun clear-mt-dependent-caches (argument assertion)
  "[Cyc] possibly clear all mt dependent caches"
  (possibly-clear-mt-dependent-caches argument assertion))

(defun possibly-clear-mt-dependent-caches (argument assertion)
  (when (clear-mt-dependent-caches?)
    (clear-mt-dependent-caches-int argument assertion))
  nil)

(defun clear-mt-dependent-caches-int (argument assertion)
  (clear-all-base-mts)
  (update-mt-relevance-cache argument assertion)
  (clear-predicate-relevance-cache)
  (clear-cached-all-isa-sdct)
  (clear-cached-some-tva-for-predicate)
  (dolist (callback *mt-dependent-cache-clear-callbacks*)
    (when (fboundp callback)
      (funcall callback)))
  nil)

(defun clear-genls-dependent-caches (argument assertion)
  "[Cyc] clear all genls dependent caches"
  (unless *inside-clear-genls-dependent-caches?*
    (let ((*inside-clear-genls-dependent-caches?* t))
      (dolist (callback *genls-dependent-cache-clear-callbacks*)
        (when (fboundp callback)
          (funcall callback)))
      (clear-isa-dependent-caches-internal)
      (clear-quoted-isa-dependent-caches-internal)))
  nil)

(defun clear-isa-dependent-caches (argument assertion)
  "[Cyc] clear all isa dependent caches"
  (clear-isa-dependent-caches-internal)
  nil)

(defun clear-isa-dependent-caches-internal ()
  "[Cyc] clear all isa dependent caches"
  (unless *inside-clear-isa-dependent-caches?*
    (let ((*inside-clear-isa-dependent-caches?* t))
      (clear-cached-all-isa-sdct)
      (dolist (callback *isa-dependent-cache-clear-callbacks*)
        (when (fboundp callback)
          (funcall callback)))))
  nil)

(defun clear-quoted-isa-dependent-caches (argument assertion)
  "[Cyc] clear all quotedIsa dependent caches"
  (clear-quoted-isa-dependent-caches-internal)
  nil)

(defun clear-quoted-isa-dependent-caches-internal ()
  "[Cyc] clear all quotedIsa dependent caches"
  (unless *inside-clear-quoted-isa-dependent-caches?*
    (let ((*inside-clear-quoted-isa-dependent-caches?* t))
      (dolist (callback *quoted-isa-dependent-cache-clear-callbacks*)
        (when (fboundp callback)
          (funcall callback)))))
  nil)

(defun clear-genl-pred-dependent-caches (argument assertion)
  "[Cyc] clear all genlPreds and genlInverse dependent caches"
  (clear-predicate-relevance-cache)
  (clear-cached-some-tva-for-predicate)
  (dolist (callback *genl-preds-dependent-cache-clear-callbacks*)
    (when (fboundp callback)
      (funcall callback)))
  nil)

;; (defun add-transitive-via-arg (argument assertion) ...) -- active declareFunction, no body
;; (defun remove-transitive-via-arg (argument assertion) ...) -- active declareFunction, no body
;; (defun add-transitive-via-arg-inverse (argument assertion) ...) -- active declareFunction, no body
;; (defun remove-transitive-via-arg-inverse (argument assertion) ...) -- active declareFunction, no body
;; [Clyc] The bodies of the four hooks below were stripped. RECONSTRUCTED from
;; their names. The only such caches here are the two "is there any
;; transitive-via assertion for this predicate" tables.
(defun clear-cached-tva-checks (argument assertion)
  (declare (ignore argument assertion))
  (clear-cached-some-tva-for-predicate)
  nil)
(defun clear-cached-some-tva-checks (argument assertion)
  (declare (ignore argument assertion))
  (clear-cached-some-tva-for-predicate)
  nil)
(defun clear-cached-cva-checks (argument assertion)
  (declare (ignore argument assertion))
  (clear-cached-some-cva-for-predicate)
  nil)
(defun clear-cached-some-cva-checks (argument assertion)
  (declare (ignore argument assertion))
  (clear-cached-some-cva-for-predicate)
  nil)
;; (defun skolem-after-removing (argument assertion) ...) -- active declareFunction, no body

(defun add-old-constant-name (argument assertion)
  "[Cyc] Update the cache after an oldConstantName assertion is added."
  (when (gaf-assertion? assertion)
    (let ((constant (gaf-arg assertion 1))
          (string (gaf-arg assertion 2)))
      (cache-old-constant-name string constant)
      (return-from add-old-constant-name nil)))
  nil)

(defun remove-old-constant-name (argument assertion)
  "[Cyc] Update the cache after an oldConstantName assertion is removed."
  (when (gaf-assertion? assertion)
    (let ((constant (gaf-arg assertion 1))
          (string (gaf-arg assertion 2)))
      (decache-old-constant-name string constant)
      (return-from remove-old-constant-name nil)))
  nil)

;;; [Clyc] The propagate hooks. The KB names them as the #$afterAdding functions
;;; of predicates that specialize a taxonomy predicate (222 predicates name
;;; PROPAGATE-TO-ISA alone); LarKC has the names without bodies. Written to give
;;; what the OpenCyc 4.0 server gives: asserting (#$coExtensional A B) adds
;;; (#$genls A B) and (#$genls B A) as deductions in the same microtheory, each
;;; with two supports, the assertion and the predicate relation. The deduced
;;; assertion's own hook then updates the SBHL graph, and truth maintenance
;;; withdraws it when the assertion goes.

(defun propagate-sbhl-spec-pred-use (assertion target-pred inverse?)
  (when (and (valid-assertion assertion)
             (gaf-assertion? assertion)
             (eq :true (assertion-truth assertion))
             (= 2 (length (gaf-args assertion))))
    (let* ((pred (gaf-predicate assertion))
           (arg1 (gaf-arg1 assertion))
           (arg2 (gaf-arg2 assertion))
           (mt (assertion-mt assertion))
           (sentence (if inverse?
                         (list target-pred arg2 arg1)
                         (list target-pred arg1 arg2)))
           ;; [Clyc] 2026-12-29 (tools/tests/deds.sh on fwdjoin2 lines 21
           ;; and 64): the link is :true-mon when the predicate relation is
           ;; asserted monotonically, as (#$genlPreds
           ;; #$uniquelyIdentifiedInType #$isa) and (#$genlPreds
           ;; #$coExtensional #$genls) are; the server has it so for the
           ;; exchanged direction of #$coExtensional too. It was always
           ;; :true-def.
           (link (make-hl-support :genlpreds
                                  (list (if inverse? #$genlInverse #$genlPreds) pred target-pred)
                                  mt
                                  (if (some (lambda (relation)
                                              (some (lambda (stated)
                                                      (and (assertion-p stated)
                                                           (eq target-pred
                                                               (ignore-errors (gaf-arg stated 2)))
                                                           (eq :monotonic
                                                               (ignore-errors
                                                                (assertion-strength stated)))))
                                                    (ignore-errors
                                                     (gather-gaf-arg-index pred 1 relation))))
                                            (list #$genlPreds #$genlInverse))
                                      :true-mon
                                      :true-def))))
      ;; [Clyc] 2026-12-29 (assertcount-test.sh hookfam2, hookfam3): the
      ;; KB names these hooks also for 29 predicates that are no spec
      ;; predicate (or inverse) of the target, #$typicalOdorOfType and
      ;; #$objectShapeType among them, and for those the server derives
      ;; nothing and refuses nothing: (#$typicalOdorOfType #$Dog #$NoOdor)
      ;; adds one assertion, not also (#$genls #$Dog #$NoOdor). Predicates
      ;; with a link through others (#$socialClass) do derive.
      (when (and (not (eq pred target-pred))
                 (ignore-errors (if inverse?
                                    (genl-inverse? pred target-pred mt)
                                    (genl-predicate? pred target-pred mt))))
        ;; [Clyc] From the server (2026-12-25, sampassert2 and 3): when the
        ;; derived sentence is one it refuses if asserted directly, such as
        ;; (#$genls #$Anaeroplasmataceae-Family #$Plant) from a #$superTaxons
        ;; fact, the fact stays, nothing is derived, no forward rule runs
        ;; and CYC-ASSERT returns NIL. So the derived sentence is checked as
        ;; an asserted one is and a failure is an error of the operation.
        ;; Not so for the exchanged direction (INVERSE?): with
        ;; (#$coExtensional #$CycLExpression #$List) the server derives the
        ;; one #$genls, drops the refused other and returns T.
        ;; [Clyc] The check must not change the KB: CANONICALIZE-ASSERT-SENTENCE
        ;; reifies a function term in the sentence, and for a stored fact
        ;; about (#$ProtectingFn (#$Lambda ...)) that made a new term, which
        ;; a forward rule then gave more facts (steps test sampcount2 line
        ;; 104 and six assertions left behind in ruleassert-sweep). So the
        ;; sentence is tested for well-formedness only, as within an assert
        ;; (that mode has the refusals this check is for).
        ;; [Clyc] 2026-12-29 (asrtsweep7 to 13): but not held against
        ;; sibling disjointness. (#$highAmountOf #$Sustainability
        ;; #$Inefficient) gives (#$isa #$Inefficient #$Sustainability) on
        ;; the server, which a direct assert of that sentence would not
        ;; where the term has a sibling type (16 predicates of the sweep).
        ;; [Clyc] 2026-12-29 (countforms-test.sh fwdisa2): that holds for
        ;; the exchanged direction, which all 16 were. In the straight
        ;; direction the near sibling test of a direct assert applies: with
        ;; (#$genlPreds P #$isa), (P B #$Cat) for a B that is a #$Dog keeps
        ;; the fact, derives nothing and returns NIL, and so does
        ;; #$AsexualBLO for a #$Hermaphrodite.
        (if (ignore-errors (let ((*within-assert* t)
                                 (*clyc-hook-derivation?* t))
                             (declare (special *clyc-hook-derivation?*))
                             (and (el-wff? sentence mt)
                                  (not (and (not inverse?)
                                            (eq target-pred #$isa)
                                            (fort-p arg1)
                                            (fort-p arg2)
                                            (some (lambda (type) (clyc-near-sibling? type arg2 mt))
                                                  (ignore-errors (min-isa arg1 mt))))))))
            (hl-add-argument (create-deduction-spec (list assertion link))
                             (make-gaf-cnf sentence)
                             mt
                             :forward)
            ;; [Clyc] 2026-12-29 (hookfam3): the exchanged direction is
            ;; refused in the same way when nothing has been derived from
            ;; the fact yet: (#$specs #$Dog #$Planet), (#$nearestSpecs ...)
            ;; and (#$somehood #$Dog #$PlanetMars) return NIL with the fact
            ;; kept. The #$coExtensional case above is the other one: its
            ;; first #$genls was derived before the second was refused.
            (unless (and inverse? (assertion-dependents assertion))
              (signal-fi-error (fi-not-wff-assert-error sentence mt)))))))
  nil)

(defun propagate-to-isa (argument assertion)
  (declare (ignore argument))
  (propagate-sbhl-spec-pred-use assertion #$isa nil))
(defun propagate-to-genls (argument assertion)
  (declare (ignore argument))
  (propagate-sbhl-spec-pred-use assertion #$genls nil))
(defun propagate-to-disjointwith (argument assertion)
  (declare (ignore argument))
  (propagate-sbhl-spec-pred-use assertion #$disjointWith nil))
(defun propagate-to-genlmt (argument assertion)
  (declare (ignore argument))
  (propagate-sbhl-spec-pred-use assertion #$genlMt nil))
(defun propagate-to-genlpreds (argument assertion)
  (declare (ignore argument))
  (propagate-sbhl-spec-pred-use assertion #$genlPreds nil))
(defun propagate-to-negationpreds (argument assertion)
  (declare (ignore argument))
  (propagate-sbhl-spec-pred-use assertion #$negationPreds nil))
;; [Clyc] These two swapped the arguments at first. The KB shows otherwise:
;; (#$typedGenlInverse #$wife #$spouse) supports (#$genlInverse #$wife #$spouse),
;; through (#$genlPreds #$typedGenlInverse #$genlInverse). Only the
;; PROPAGATE-INVERSE-TO- hooks swap.
(defun propagate-to-genlinverse (argument assertion)
  (declare (ignore argument))
  (propagate-sbhl-spec-pred-use assertion #$genlInverse nil))
(defun propagate-to-negationinverse (argument assertion)
  (declare (ignore argument))
  (propagate-sbhl-spec-pred-use assertion #$negationInverse nil))
(defun propagate-inverse-to-isa (argument assertion)
  (declare (ignore argument))
  (propagate-sbhl-spec-pred-use assertion #$isa t))
(defun propagate-inverse-to-genls (argument assertion)
  (declare (ignore argument))
  (propagate-sbhl-spec-pred-use assertion #$genls t))
(defun propagate-inverse-to-genlmt (argument assertion)
  (declare (ignore argument))
  (propagate-sbhl-spec-pred-use assertion #$genlMt t))
(defun propagate-inverse-to-genlpreds (argument assertion)
  (declare (ignore argument))
  (propagate-sbhl-spec-pred-use assertion #$genlPreds t))
(defun propagate-inverse-to-genlinverse (argument assertion)
  (declare (ignore argument))
  (propagate-sbhl-spec-pred-use assertion #$genlInverse t))
;; (defun add-gen-keyword (argument assertion) ...) -- active declareFunction, no body
;; (defun add-ist (argument assertion) ...) -- active declareFunction, no body
;; (defun add-ist-el-support (support) ...) -- active declareFunction, no body
;; [Clyc] Stripped. RECONSTRUCTED from the sixteen rule assertions the OpenCyc
;; KB holds that came from it: for (#$trueRule TEMPLATE FORMULA) each rule in
;; FORMULA (a rule or a conjunction of rules) is an assertion in the same
;; microtheory, forward, deduced from the #$trueRule fact and the code support
;; (#$implies (#$trueRule ?TEMPLATE ?FORMULA) ?FORMULA). The rules that tie
;; #$arg3Isa to (#$argIsa ... 3 ...) come this way, and with them about five
;; thousand facts for each argument place.
(defun add-true-rule (argument assertion)
  (declare (ignore argument))
  (when (and (valid-assertion assertion)
             (gaf-assertion? assertion)
             (eq :true (assertion-truth assertion)))
    (let* ((formula (gaf-arg assertion 2))
           (mt (assertion-mt assertion))
           (rules (if (and (consp formula) (eq (first formula) #$and))
                      (rest formula)
                      (list formula)))
           (supports (list (make-hl-support :code
                                            (list #$implies
                                                  (list #$trueRule '?template '?formula)
                                                  '?formula)
                                            #$BaseKB :true-mon)
                           assertion)))
      (dolist (rule rules)
        (multiple-value-bind (canon-cnfs canon-mt)
            (canonicalize-wf-assert-sentence rule mt)
          (unless (cycl-truth-value-p canon-cnfs)
            (let ((*forward-inference-assertibles-queue* (create-queue)))
              (declare (special *forward-inference-assertibles-queue*))
              (dolist (pair canon-cnfs)
                (destructuring-bind (canon-cnf &optional binding-list) pair
                  (handle-forward-deduction-in-mt-as-assertible-int canon-cnf canon-mt supports binding-list)))
              (dolist (hl-assertible (do-queue-elements-queue-elements
                                      *forward-inference-assertibles-queue*))
                (hl-add-assertible hl-assertible))))))))
  nil)
;; (defun true-rule-el-support () ...) -- active declareFunction, no body
;; (defun true-rule-support-p (support) ...) -- active declareFunction, no body
;; (defun rule-template-direction (rule-template &optional mt) ...) -- active declareFunction, no body
;; (defun add-rule-template-direction (argument assertion) ...) -- active declareFunction, no body
;; (defun remove-rule-template-direction (argument assertion) ...) -- active declareFunction, no body
;; (defun rule-template-instantiations (rule-template &optional mt) ...) -- active declareFunction, no body
;; (defun rule-template-instantiation-deduction (assertion) ...) -- active declareFunction, no body
;; (defun remove-dependent-term (argument assertion) ...) -- active declareFunction, no body

(defun add-arity (argument assertion)
  (when (and (true-assertion? assertion)
             (only-argument-of-assertion-p assertion argument))
    (let ((relation (gaf-arg1 assertion))
          (v-arity (gaf-arg2 assertion)))
      (maybe-add-arity-for-relation relation v-arity)))
  assertion)

(defun remove-arity (argument assertion)
  (unless (assertion-still-there? assertion :true)
    (let ((relation (gaf-arg1 assertion))
          (v-arity (gaf-arg2 assertion)))
      (maybe-remove-arity-for-relation relation v-arity)))
  assertion)

;; [Clyc] The bodies of the eight hooks below were stripped. RECONSTRUCTED from
;; their names and from ADD-ARITY above. The arity tables are refilled from
;; the KB when next asked (see arity.lisp), so a change only has to drop the
;; stale entry. The inter-argument caches record which relations have such a
;; constraint at all; a relation is added when one is asserted and is left in
;; when one is removed, which costs a wasted check and no wrong answer.
(defun add-arity-min (argument assertion)
  (declare (ignore argument))
  (when (hash-table-p *kb-arity-min-table*)
    (remhash (gaf-arg1 assertion) *kb-arity-min-table*))
  assertion)
(defun remove-arity-min (argument assertion)
  (add-arity-min argument assertion))
(defun add-arity-max (argument assertion)
  (declare (ignore argument))
  (when (hash-table-p *kb-arity-max-table*)
    (remhash (gaf-arg1 assertion) *kb-arity-max-table*))
  assertion)
(defun remove-arity-max (argument assertion)
  (add-arity-max argument assertion))
(defun inter-arg-isa-after-adding (argument assertion)
  (declare (ignore argument))
  (when (inter-arg-isa-cache-initialized?)
    (some-inter-arg-isa-assertion-somewhere-cache-add-int (gaf-arg1 assertion)))
  assertion)
(defun inter-arg-isa-after-removing (argument assertion)
  (declare (ignore argument))
  assertion)
(defun inter-arg-format-after-adding (argument assertion)
  (declare (ignore argument))
  (when (inter-arg-format-cache-initialized?)
    (set-add (gaf-arg1 assertion) *some-inter-arg-format-assertion-somewhere-cache*))
  assertion)
(defun inter-arg-format-after-removing (argument assertion)
  (declare (ignore argument))
  assertion)
;; (defun add-to-contraction-ht (argument assertion) ...) -- active declareFunction, no body
;; (defun remove-from-contraction-ht (argument assertion) ...) -- active declareFunction, no body
;; (defun add-gen-template-expansion (argument assertion) ...) -- active declareFunction, no body
;; (defun remove-gen-template-expansion (argument assertion) ...) -- active declareFunction, no body
;; (defun add-expansion-axiom (argument assertion) ...) -- active declareFunction, no body
;; (defun cyc-add-reformulation-assertion (argument assertion) ...) -- active declareFunction, no body
;; (defun cyc-remove-reformulation-assertion (argument assertion) ...) -- active declareFunction, no body
;; (defun cyc-add-element-of (argument assertion) ...) -- active declareFunction, no body
;; (defun cyc-add-known-antecedent-rule (argument assertion) ...) -- active declareFunction, no body
;; (defun cyc-remove-known-antecedent-rule (argument assertion) ...) -- active declareFunction, no body
;; (defun add-merged-constant-guid (argument assertion) ...) -- active declareFunction, no body
;; (defun remove-merged-constant-guid (argument assertion) ...) -- active declareFunction, no body
;; (defun cyc-except-added (argument assertion) ...) -- active declareFunction, no body
;; (defun cyc-except-removed (argument assertion) ...) -- active declareFunction, no body
;; (defun add-relation-instance-all (argument assertion) ...) -- active declareFunction, no body
;; (defun remove-relation-instance-all (argument assertion) ...) -- active declareFunction, no body
;; (defun add-relation-all-instance (argument assertion) ...) -- active declareFunction, no body
;; (defun remove-relation-all-instance (argument assertion) ...) -- active declareFunction, no body

;; Setup phase

(toplevel
  (dolist (symbol *cycl-functions-used-as-after-addings*)
    (register-kb-function symbol)))

(toplevel (register-kb-function 'decache-after-addings))
(toplevel (register-kb-function 'decache-after-removings))
(toplevel (register-kb-function 'decache-rule-after-addings))
(toplevel (register-kb-function 'decache-rule-after-removings))
(toplevel (register-kb-function 'clear-mt-dependent-caches))
(toplevel (register-kb-function 'clear-genls-dependent-caches))
(toplevel (register-kb-function 'clear-isa-dependent-caches))
(toplevel (register-kb-function 'clear-quoted-isa-dependent-caches))
(toplevel (register-kb-function 'clear-genl-pred-dependent-caches))
(toplevel (register-kb-function 'add-transitive-via-arg))
(toplevel (register-kb-function 'remove-transitive-via-arg))
(toplevel (register-kb-function 'add-transitive-via-arg-inverse))
(toplevel (register-kb-function 'remove-transitive-via-arg-inverse))
(toplevel (register-kb-function 'clear-cached-tva-checks))
(toplevel (register-kb-function 'clear-cached-some-tva-checks))
(toplevel (register-kb-function 'clear-cached-cva-checks))
(toplevel (register-kb-function 'clear-cached-some-cva-checks))
(toplevel (register-kb-function 'skolem-after-removing))
(toplevel (register-kb-function 'add-old-constant-name))
(toplevel (register-kb-function 'remove-old-constant-name))
(toplevel (register-kb-function 'propagate-to-isa))
(toplevel (register-kb-function 'propagate-to-genls))
(toplevel (register-kb-function 'propagate-to-disjointwith))
(toplevel (register-kb-function 'propagate-to-genlmt))
(toplevel (register-kb-function 'propagate-to-genlpreds))
(toplevel (register-kb-function 'propagate-to-negationpreds))
(toplevel (register-kb-function 'propagate-to-genlinverse))
(toplevel (register-kb-function 'propagate-to-negationinverse))
(toplevel (register-kb-function 'propagate-inverse-to-isa))
(toplevel (register-kb-function 'propagate-inverse-to-genls))
(toplevel (register-kb-function 'propagate-inverse-to-genlmt))
(toplevel (register-kb-function 'propagate-inverse-to-genlpreds))
(toplevel (register-kb-function 'propagate-inverse-to-genlinverse))
(toplevel (register-kb-function 'add-gen-keyword))
(toplevel (register-kb-function 'add-ist))
(toplevel (register-kb-function 'add-true-rule))
(toplevel (declare-defglobal '*true-rule-defining-mt*))
(toplevel (note-mt-var '*true-rule-defining-mt* #$trueRule))
(toplevel (register-kb-function 'add-rule-template-direction))
(toplevel (register-kb-function 'remove-rule-template-direction))
(toplevel (register-kb-function 'remove-dependent-term))
(toplevel (register-kb-function 'add-arity))
(toplevel (register-kb-function 'remove-arity))
(toplevel (register-kb-function 'add-arity-min))
(toplevel (register-kb-function 'remove-arity-min))
(toplevel (register-kb-function 'add-arity-max))
(toplevel (register-kb-function 'remove-arity-max))
(toplevel (register-kb-function 'inter-arg-isa-after-adding))
(toplevel (register-kb-function 'inter-arg-isa-after-removing))
(toplevel (register-kb-function 'inter-arg-format-after-adding))
(toplevel (register-kb-function 'inter-arg-format-after-removing))
(toplevel (register-kb-function 'add-to-contraction-ht))
(toplevel (register-kb-function 'remove-from-contraction-ht))
(toplevel (register-kb-function 'add-gen-template-expansion))
(toplevel (register-kb-function 'remove-gen-template-expansion))
(toplevel (register-kb-function 'add-expansion-axiom))
(toplevel (register-kb-function 'cyc-add-reformulation-assertion))
(toplevel (register-kb-function 'cyc-remove-reformulation-assertion))
(toplevel (register-kb-function 'cyc-add-element-of))
(toplevel (register-kb-function 'cyc-add-known-antecedent-rule))
(toplevel (register-kb-function 'cyc-remove-known-antecedent-rule))
(toplevel (register-kb-function 'add-merged-constant-guid))
(toplevel (register-kb-function 'remove-merged-constant-guid))
(toplevel (register-kb-function 'cyc-except-added))
(toplevel (register-kb-function 'cyc-except-removed))
(toplevel (register-kb-function 'add-relation-instance-all))
(toplevel (register-kb-function 'remove-relation-instance-all))
(toplevel (register-kb-function 'add-relation-all-instance))
(toplevel (register-kb-function 'remove-relation-all-instance))

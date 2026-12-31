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

(deflexical *isa-fort-collection-cost* (- *cheap-hl-module-check-cost* 0.1)
  "[Cyc] Slightly favor SBHL isa checking for forts.")

(deflexical *isa-non-fort-collection-cost* *cheap-hl-module-check-cost*
  "[Cyc] Do not favor SBHL isa checking for non-forts.")

(defparameter *default-not-isa-collection-check-cost* 1)

(deflexical *isa-fort-defn-cost* *cheap-hl-module-check-cost*
  "[Cyc] Do not favor defn checking for forts.")

(deflexical *isa-non-fort-defn-cost* (- *cheap-hl-module-check-cost* 0.1)
  "[Cyc] Slightly favor defn checking for non-forts.")

(defparameter *all-instances-lazy-iteration-threshold* 2300)

(deflexical *subcollection-functors* (list #$SubcollectionOfWithRelationToFn
                                           #$SubcollectionOfWithRelationFromFn
                                           #$SubcollectionOfWithRelationToTypeFn
                                           #$SubcollectionOfWithRelationFromTypeFn
                                           #$SubcollectionOccursAtFn
                                           #$CollectionSubsetFn
                                           #$CollectionIntersection2Fn
                                           #$CollectionDifferenceFn))

(deflexical *quoted-isa-fort-collection-cost* (- *cheap-hl-module-check-cost* 0.1)
  "[Cyc] Slightly favor SBHL quoted isa checking for forts.")

(deflexical *quoted-isa-non-fort-collection-cost* *cheap-hl-module-check-cost*
  "[Cyc] Do not favor SBHL quoted isa checking for non-forts.")

(defparameter *default-not-quoted-isa-collection-check-cost* 1)

(deflexical *quoted-isa-fort-defn-cost* *cheap-hl-module-check-cost*
  "[Cyc] Do not favor quoted defn checking for forts.")

(deflexical *quoted-isa-non-fort-defn-cost* (- *cheap-hl-module-check-cost* 0.1)
  "[Cyc] Slightly favor quoted defn checking for non-forts.")

;; Functions in declareFunction order:

(defun all-instances-pos-preference (asent bindable-vars strategic-context)
  (declare (ignore bindable-vars strategic-context))
  (let ((col (atomic-sentence-arg2 asent)))
    (cond ((and (cycl-nat-p col)
                ;; [Clyc] was (missing-larkc 32825). ASSUMPTION: the test is
                ;; for a function term that is not reified, which has no
                ;; instances to list. A NART is treated as any collection.
                (not (nart-p col)))
           :preferred)
          ((collection-p col)
           (completeness-to-preference-level
            (inference-collection-iteration-completeness col)))
          (t :grossly-dispreferred))))

;; (defun inference-all-isas-of-type (arg1 arg2 &optional arg3) ...) -- active declareFunction, no body

(defun removal-isa-collection-check-pos-cost (asent &optional sense)
  (declare (ignore sense))
  (if (fort-p (atomic-sentence-arg1 asent))
      *isa-fort-collection-cost*
      *isa-non-fort-collection-cost*))

;; [Clyc] The negative module's cost and expand functions were stripped.
;; RECONSTRUCTED after the positive ones.
(defun removal-isa-collection-check-neg-cost (asent &optional sense)
  (removal-isa-collection-check-pos-cost asent sense))

(defun removal-isa-collection-check-pos-expand (asent &optional sense)
  (declare (ignore sense))
  (removal-isa-collection-check-expand asent))

(defun removal-isa-collection-check-neg-expand (asent &optional sense)
  (declare (ignore sense))
  (let ((object (atomic-sentence-arg1 asent))
        (collection (atomic-sentence-arg2 asent)))
    (unless (>= (term-functional-complexity object) 30)
      (if (and (not (isa? object collection))   ; NOT-ISA? alone is true also of an instance
               (not-isa? object collection))
          (removal-add-node (make-hl-support :isa (make-negation asent)))
          ;; [Clyc] or it is asserted so (steps-test.sh negfam)
          (let ((stored (first (gaf-lookup-unify asent :neg))))
            (when stored
              (removal-add-node (second stored)))))))
  nil)

(defun removal-isa-collection-check-expand (asent)
  (let ((object (atomic-sentence-arg1 asent))
        (collection (atomic-sentence-arg2 asent)))
    (unless (>= (term-functional-complexity object) 30)
      (when (or (isa? object collection)
                ;; [Clyc] everything is a #$Thing (its #$defnIff is the
                ;; function TRUE): a new term whose collection has no #$genls
                ;; yet is one too, as on the server; a term that is in no
                ;; collection at all is not (forall set)
                (and (eq collection #$Thing) (fort-p object)
                     (ignore-errors (all-isa object))))
        (removal-add-node (make-hl-support :isa asent)))))
  nil)

;; (defun removal-not-isa-collection-check-cost (asent) ...) -- active declareFunction, no body
;; (defun removal-not-isa-collection-check-expand (asent) ...) -- active declareFunction, no body
;; [Clyc] RECONSTRUCTED 2026-12-28 (steps test cachefam2): the four functions
;; of the two modules for a collection that is a function term without a NART
;; had no bodies, so a stored (#$isa Y (F X)) for a function F that is not
;; reifiable was found only with the collection open. The server answers
;; (#$isa Y (F X)) and (#$isa ?W (F X)) from the stored fact. Such facts are
;; kept, by their first argument, in *ISA-ARG2-NAUT-TABLE*.
(defun clyc-isa-naut-collection-assertions (naut &optional (object nil object?))
  "[Clyc] The true #$isa facts in view whose collection is the function term
NAUT; of OBJECT only, when one is given."
  (let ((result nil))
    (flet ((of-term (v-term)
             (when (indexed-term-p v-term)
               (dolist (assertion (ignore-errors (gather-gaf-arg-index v-term 1 #$isa)))
                 (when (and (gaf-assertion? assertion)
                            (assertion-has-truth assertion :true)
                            (equal (gaf-arg2 assertion) naut)
                            (relevant-mt? (assertion-mt assertion)))
                   (pushnew assertion result))))))
      (cond (object? (of-term object))
            ((hash-table-p *isa-arg2-naut-table*)
             (maphash (lambda (v-term tuples)
                        (when (member naut tuples :key #'first :test #'equal)
                          (of-term v-term)))
                      *isa-arg2-naut-table*))))
    (nreverse result)))

(defun removal-isa-naut-collection-check-pos-cost (asent &optional sense)
  (declare (ignore asent sense))
  *hl-module-check-cost*)

(defun removal-isa-naut-collection-check-pos-expand (asent &optional sense)
  (declare (ignore sense))
  (let ((assertion (first (clyc-isa-naut-collection-assertions (atomic-sentence-arg2 asent)
                                                               (atomic-sentence-arg1 asent)))))
    (when assertion
      (removal-add-node assertion)))
  nil)

(defun removal-isa-naut-collection-lookup-pos-cost (asent &optional sense)
  (declare (ignore sense))
  (max 1 (length (clyc-isa-naut-collection-assertions (atomic-sentence-arg2 asent)))))

(defun removal-isa-naut-collection-lookup-pos-expand (asent &optional sense)
  (declare (ignore sense))
  (let ((arg1 (atomic-sentence-arg1 asent))
        (seen nil))
    (dolist (assertion (clyc-isa-naut-collection-assertions (atomic-sentence-arg2 asent)))
      (let ((object (gaf-arg1 assertion)))
        (unless (member object seen :test #'equal)
          (push object seen)
          (multiple-value-bind (v-bindings unify-justification)
              (term-unify arg1 object t t)
            (when v-bindings
              (removal-add-node assertion v-bindings unify-justification)))))))
  nil)

;; [Clyc] The positive defn module's three functions had no bodies.
;; RECONSTRUCTED 2026-12-28 from the server's tactics (tacs-sweep.sh tqz,
;; eleven closed #$isa literals): it has this tactic wherever the collection
;; has a definition of any kind (#$Individual, #$Thing, #$Integer,
;; #$CharacterString, #$CycLConstant; not #$Planet or #$Collection), also
;; for a constant as the term, and it costs 0.5 for a FORT and 0.4 for
;; another term, the other way round from the collection check beside it.
;; Here it is made for a FORT only and finds nothing: a number, string or
;; function term is answered by :REMOVAL-ISA-NON-FORT, and no definition in
;; the KB admits a constant or NART that #$isa does not give already. So it
;; is in the plan as on the server (a problem store's counts of tactics
;; agree again, forms test gap2) and changes no answer.
(defun removal-isa-defn-pos-required (asent &optional sense)
  (declare (ignore sense))
  (let ((v-term (atomic-sentence-arg1 asent))
        (collection (atomic-sentence-arg2 asent)))
    (and (fort-p v-term)
         (fort-p collection)
         (or (ignore-errors (defining-defns collection))
             (ignore-errors (necessary-defns collection))
             (ignore-errors (sufficient-defns collection)))
         t)))

(defun removal-isa-defn-pos-cost (asent &optional sense)
  (declare (ignore sense))
  (if (fort-p (atomic-sentence-arg1 asent))
      *isa-non-fort-collection-cost*
      *isa-fort-collection-cost*))

;; [Clyc] 2026-12-31 (answers tests defnsweep1 to 3): there are such
;; definitions after all. The server says (#$isa #$BaseKB #$MonadicMicrotheory)
;; and (#$isa #$Dog #$SubLTemplate) with the support (:DEFN ...): a constant
;; that the collection's #$defnIff admits and #$isa does not give. Only an
;; if-and-only-if definition is used here, and none of those the server lacks.
(defun clyc-fort-admitted-by-iff-defn? (v-term collection)
  (and (fort-p v-term)
       (fort-p collection)
       (ignore-errors (iff-defn collection nil))
       (not (ignore-errors (clyc-defn-the-server-lacks? collection)))
       t))

(defun removal-isa-defn-pos-expand (asent &optional sense)
  (declare (ignore sense))
  (let ((v-term (atomic-sentence-arg1 asent))
        (collection (atomic-sentence-arg2 asent)))
    (when (and (clyc-fort-admitted-by-iff-defn? v-term collection)
               (not (ignore-errors (isa? v-term collection)))
               (ignore-errors (defns-admit? collection v-term)))
      (removal-add-node (make-hl-support :defn asent))))
  nil)
;; [Clyc] The negative defn module's two functions had no bodies, so
;; (#$not (#$isa "a" #$Integer)) had no answer. RECONSTRUCTED from the module's
;; documentation: the sentence holds when the collection's #$defnIff or a
;; #$defnNecessary fails for the term. The server answers such questions,
;; also for a collection whose defn was asserted a moment before.
(defun removal-isa-defn-neg-cost (asent &optional sense)
  (declare (ignore asent sense))
  *cheap-hl-module-check-cost*)

(defun removal-isa-defn-neg-expand (asent &optional sense)
  (declare (ignore sense))
  (let ((v-term (atomic-sentence-arg1 asent))
        (collection (atomic-sentence-arg2 asent)))
    ;; The server denies (#$isa 5 #$Dog) and (#$isa "a" #$Collection), but
    ;; not (#$isa 5 C) for a new collection C whose only definition is a
    ;; sufficient one that 5 fails (declscen): see
    ;; CLYC-NON-FORT-ISA-EXCLUDED?.
    (when (or (and (not (fort-p v-term))
                   (or (ignore-errors (defns-reject? collection v-term))
                       (and (or (numberp v-term) (stringp v-term))
                            (fort-p collection)
                            (clyc-non-fort-isa-excluded? v-term collection *mt*))))
              ;; [Clyc] 2026-12-31: a constant that the collection's #$defnIff
              ;; rejects: the server affirms
              ;; (#$not (#$isa #$Dog #$MonadicMicrotheory))
              (and (clyc-fort-admitted-by-iff-defn? v-term collection)
                   (not (ignore-errors (isa? v-term collection)))
                   (ignore-errors (defns-reject? collection v-term))))
      (removal-add-node (make-hl-support :defn (make-negation asent)))))
  nil)
;; (defun removal-isa-defn-check-expand (asent) ...) -- active declareFunction, no body
;; (defun removal-isa-defn-reject-expand (asent) ...) -- active declareFunction, no body

(defun removal-all-isa-expand (asent &optional sense)
  (declare (ignore sense))
  (let* ((predicate (atomic-sentence-predicate asent))
         (object (atomic-sentence-arg1 asent))
         (arg2 (atomic-sentence-arg2 asent))
         (collections (all-isa object)))
    (dolist (collection collections)
      (multiple-value-bind (v-bindings unify-justification)
          (term-unify arg2 collection t t)
        (when v-bindings
          (let* ((unified-arg2 (subst-bindings v-bindings arg2))
                 (formula (make-binary-formula predicate object unified-arg2)))
            (removal-add-node (make-hl-support :isa formula)
                              v-bindings
                              unify-justification)))))
    ;; [Clyc] 2026-12-28 (colfnscen): what lies directly above a function
    ;; term without a NART through #$resultGenl: with (#$resultGenl F C) and
    ;; (#$isa X (F A)) stored, the server's (#$isa X ?C) includes C (and not
    ;; the genls of C).
    (dolist (collection (copy-list collections))
      (when (and (consp collection) (not (ignore-errors (find-nart collection))))
        (dolist (genl (ignore-errors (naut-direct-genls collection)))
          (when (and (fort-p genl) (not (member genl collections :test #'equal)))
            (setf collections (append collections (list genl)))
            (multiple-value-bind (v-bindings unify-justification)
                (term-unify arg2 genl t t)
              (when v-bindings
                (removal-add-node
                 (make-hl-support :isa (make-binary-formula predicate object genl))
                 v-bindings unify-justification)))))))
    ;; [Clyc] NEW. A stored (#$isa OBJECT NAUT) whose function term has no
    ;; NART is not in the SBHL graph, so ALL-ISA leaves it out; the server
    ;; lists it: (#$isa #$Afghani-Afghanistan ?X) gives
    ;; (#$UnitOfMoneyOfGeopoliticalEntityFn #$Afghanistan) (answers test
    ;; sampand). The closed question is false on both systems, because
    ;; asking it reifies the term.
    (when (indexed-term-p object)
      (dolist (assertion (ignore-errors (gather-gaf-arg-index object 1 #$isa)))
        (let ((collection (gaf-arg2 assertion)))
          (when (and (consp collection)
                     (eq :true (assertion-truth assertion))
                     (not (member collection collections :test #'equal)))
            (multiple-value-bind (v-bindings unify-justification)
                (term-unify arg2 collection t t)
              (when v-bindings
                (removal-add-node assertion v-bindings unify-justification)))
            ;; When the term does have a NART (the assertion was stored
            ;; before it), the server also gives what lies above the NART:
            ;; (#$isa #$DollarsPerUnit ?X) includes #$UnitOfMoney.
            (let ((nart (find-nart collection)))
              (when nart
                (dolist (genl (ignore-errors (all-genls nart)))
                  (unless (or (eq genl nart) (member genl collections :test #'equal))
                    (push genl collections)
                    (multiple-value-bind (v-bindings unify-justification)
                        (term-unify arg2 genl t t)
                      (when v-bindings
                        (removal-add-node
                         (make-hl-support :isa (make-binary-formula predicate object genl))
                         v-bindings
                         (cons assertion unify-justification)))))))))))))
  nil)

(defun removal-all-instances-cost (asent &optional sense)
  (declare (ignore sense))
  (let ((collection (atomic-sentence-arg2 asent)))
    (inference-all-instances-cost collection)))

(defun removal-all-instances-completeness (asent)
  (inference-collection-iteration-completeness (atomic-sentence-arg2 asent)))

(defun inference-collection-iteration-completeness (collection)
  "[Cyc] @return completeness-p ; the inferential completness of iterating over all instances of COLLECTION."
  (cond ((not (fort-p collection))
         :grossly-incomplete)
        ((or (any-sufficient-defn-anywhere? collection)
             (any-sufficient-quoted-defn-anywhere? collection))
         :grossly-incomplete)
        ((completely-enumerable-collection? collection)
         :complete)
        (t :grossly-incomplete)))

(defun removal-all-instances-iterator (collection)
  ;; [Clyc] Above *ALL-INSTANCES-LAZY-ITERATION-THRESHOLD* the original made
  ;; a lazy iterator, which was stripped (288), so a collection with many
  ;; instances, such as #$Person, had none. The list is made at once.
  (new-list-iterator (all-instances collection)))

(defun inference-all-instances-cost (collection)
  (let ((instance-iteration-cost (instance-iteration-cost collection)))
    (if (zerop instance-iteration-cost)
        (relevant-num-gaf-arg-index collection 2 #$isa)
        instance-iteration-cost)))

;; [Clyc] The #$elementOf functions over an explicit (#$TheSet ...) were stripped.
;; RECONSTRUCTED: membership is by EQUAL on the listed elements.
(defun removal-elementof-check-expand (asent &optional sense)
  (declare (ignore sense))
  (let ((element (atomic-sentence-arg1 asent))
        (set (atomic-sentence-arg2 asent)))
    (when (member element (formula-args set) :test #'equal)
      (removal-add-node (make-hl-support :opaque asent))))
  nil)
;; (defun removal-not-elementof-check-expand (asent &optional sense) ...) -- active declareFunction, no body
;; (defun removal-elementof-collection-check-expand (asent &optional sense) ...) -- active declareFunction, no body
;; (defun removal-elementof-collection-defn-check-expand (asent &optional sense) ...) -- active declareFunction, no body
;; [Clyc] NEW; both iterators were declared without a body, so the modules
;; for a set that is a term of its own (not a collection, not a #$TheSet)
;; were skipped (swallowed.sh seqscen). They give the stored #$elementOf
;; facts in view that match.
(defun removal-elementof-set-check-iterator (asent)
  (new-list-iterator (asserted-gafs-matching asent)))

(defun removal-elementof-set-unify-iterator (asent)
  (new-list-iterator (asserted-gafs-matching asent)))
;; (defun removal-not-elementof-collection-check-cost (asent &optional sense) ...) -- active declareFunction, no body
;; (defun removal-not-elementof-collection-check-expand (asent &optional sense) ...) -- active declareFunction, no body
;; (defun removal-not-elementof-collection-defn-check-expand (asent &optional sense) ...) -- active declareFunction, no body
;; (defun removal-not-elementof-set-check-cost (asent &optional sense) ...) -- active declareFunction, no body
;; (defun removal-not-elementof-set-check-completeness (asent) ...) -- active declareFunction, no body
;; (defun removal-not-elementof-set-check-iterator (asent) ...) -- active declareFunction, no body
;; (defun removal-elementof-thesetof-check-expand (asent &optional sense) ...) -- active declareFunction, no body
;; (defun inference-elementof-thesetof-check (element setof-expr &optional mt) ...) -- active declareFunction, no body
;; (defun removal-isa-thecollectionof-check-expand (asent &optional sense) ...) -- active declareFunction, no body
;; (defun removal-not-elementof-thesetof-check-expand (asent &optional sense) ...) -- active declareFunction, no body
;; (defun removal-not-isa-thecollectionof-check-expand (asent &optional sense) ...) -- active declareFunction, no body
;; (defun removal-all-elementof-expand (asent &optional sense) ...) -- active declareFunction, no body
;; (defun removal-nat-all-elementof-expand (asent &optional sense) ...) -- active declareFunction, no body
(defun removal-elementof-unify-cost (asent &optional sense)
  (declare (ignore sense))
  (length (formula-args (atomic-sentence-arg2 asent))))

(defun removal-elementof-unify-expand (asent &optional sense)
  (declare (ignore sense))
  (let ((element (atomic-sentence-arg1 asent))
        (set (atomic-sentence-arg2 asent)))
    (dolist (item (remove-duplicates (formula-args set) :test #'equal))
      (multiple-value-bind (v-bindings unify-justification)
          (term-unify element item t t)
        (when v-bindings
          (removal-add-node (make-hl-support :opaque (list #$elementOf item set))
                            v-bindings
                            unify-justification)))))
  nil)
;; (defun removal-elementof-collection-unify-cost (asent &optional sense) ...) -- active declareFunction, no body
;; (defun removal-elementof-collection-unify-completeness (asent) ...) -- active declareFunction, no body
;; (defun removal-elementof-collection-unify-iterator (asent) ...) -- active declareFunction, no body
;; [Clyc] was declared without a body, so the module was skipped and
;; (#$elementOf ?X S) found no stored element of a set S that is a term of its
;; own; the server lists them (forms test gap12). RECONSTRUCTED 2026-12-28:
;; the number of #$elementOf facts with the set in second place.
(defun removal-elementof-set-unify-cost (asent &optional sense)
  (declare (ignore sense))
  (let ((set (atomic-sentence-arg2 asent)))
    (if (fort-p set)
        (num-gaf-arg-index set 2 #$elementOf)
        0)))
;; (defun removal-elementof-thesetof-unify-cost (asent &optional sense) ...) -- active declareFunction, no body
;; (defun removal-elementof-thesetof-unify-cost-smart (asent v-bindings) ...) -- active declareFunction, no body
;; (defun removal-elementof-thesetof-unify-expand (asent &optional sense) ...) -- active declareFunction, no body
;; (defun removal-isa-thecollectionof-unify-cost (asent &optional sense) ...) -- active declareFunction, no body
;; (defun removal-isa-thecollectionof-unify-expand (asent &optional sense) ...) -- active declareFunction, no body
;; (defun removal-collection-subset-fn-cost (asent &optional sense) ...) -- active declareFunction, no body
;; (defun removal-isa-subcollection-cost (asent &optional sense) ...) -- active declareFunction, no body
;; (defun removal-isa-subcollection-unify-expand (asent &optional sense) ...) -- active declareFunction, no body
;; (defun removal-isa-subcollection-construct-query (functor-formula object) ...) -- active declareFunction, no body
;; (defun subcollection-functor-p (functor) ...) -- active declareFunction, no body
;; [Clyc] RECONSTRUCTED 2026-12-28 with the cost and expand functions below;
;; the server's tactic for (and (isa A ?T) (isa ?T TYPE)) is incomplete.
(defun removal-all-isa-of-type-completeness (asent1 mt1 asent2 mt2)
  (declare (ignore asent1 mt1 asent2 mt2))
  :incomplete)

(defun removal-all-isa-of-type-applicability (contextualized-dnf-clause)
  (removal-sbhl-between-applicability contextualized-dnf-clause #$isa))

;; [Clyc] The server's cost was seen as 23 for #$AbrahamLincoln with
;; #$PersonTypeByOccupation and 17 for #$Dog with #$CollectionType; no count
;; found gives both. ASSUMPTION: the number of collections the thing is
;; directly an instance of, times the genls each has on average, is near
;; enough: the number of genls of the type.
(defun removal-all-isa-of-type-cost (contextualized-dnf-clause)
  (multiple-value-bind (lower upper) (clyc-sbhl-between-parts contextualized-dnf-clause #$isa)
    (declare (ignore lower))
    (if upper (max 1 (genl-cardinality upper)) 1)))

(defun removal-all-isa-of-type-expand (contextualized-dnf-clause)
  (clyc-sbhl-between-expand contextualized-dnf-clause #$isa #'all-isa #'isa? :isa))
;; (defun removal-all-isa-of-type-categorize-asents (asent1 asent2) ...) -- active declareFunction, no body
;; (defun all-quoted-instances-pos-preference (asent bindable-vars strategic-context) ...) -- active declareFunction, no body
;; (defun removal-quoted-isa-collection-check-pos-cost (asent &optional sense) ...) -- active declareFunction, no body
;; (defun removal-quoted-isa-collection-check-neg-cost (asent &optional sense) ...) -- active declareFunction, no body
;; (defun removal-quoted-isa-collection-check-pos-expand (asent &optional sense) ...) -- active declareFunction, no body
;; (defun removal-quoted-isa-collection-check-neg-expand (asent &optional sense) ...) -- active declareFunction, no body
;; (defun removal-quoted-isa-collection-check-expand (asent) ...) -- active declareFunction, no body
;; (defun removal-not-quoted-isa-collection-check-cost (asent) ...) -- active declareFunction, no body
;; (defun removal-not-quoted-isa-collection-check-expand (asent) ...) -- active declareFunction, no body
;; (defun removal-quoted-isa-defn-pos-cost (asent &optional sense) ...) -- active declareFunction, no body
;; (defun removal-quoted-isa-defn-neg-cost (asent &optional sense) ...) -- active declareFunction, no body
;; (defun removal-quoted-isa-defn-pos-expand (asent &optional sense) ...) -- active declareFunction, no body
;; (defun removal-quoted-isa-defn-neg-expand (asent &optional sense) ...) -- active declareFunction, no body
;; (defun removal-quoted-isa-defn-pos-required (asent &optional sense) ...) -- active declareFunction, no body
;; (defun removal-quoted-isa-defn-check-expand (asent) ...) -- active declareFunction, no body
;; (defun removal-quoted-isa-defn-reject-expand (asent) ...) -- active declareFunction, no body
;; (defun removal-nat-quoted-isa-expand (asent &optional sense) ...) -- active declareFunction, no body
;; (defun removal-all-quoted-isa-expand (asent &optional sense) ...) -- active declareFunction, no body
;; (defun removal-fort-all-quoted-isa-expand (asent) ...) -- active declareFunction, no body
;; (defun removal-nat-all-quoted-isa-expand (asent &optional sense) ...) -- active declareFunction, no body
;; (defun removal-all-quoted-instances-cost (asent &optional sense) ...) -- active declareFunction, no body
;; (defun removal-all-quoted-instances-completeness (asent) ...) -- active declareFunction, no body
;; (defun inference-quoted-collection-iteration-completeness (collection) ...) -- active declareFunction, no body
;; (defun removal-all-quoted-instances-iterator (collection) ...) -- active declareFunction, no body
;; (defun inference-all-quoted-instances-cost (collection) ...) -- active declareFunction, no body

;; Setup phase (toplevel forms)

(toplevel
  (register-solely-specific-removal-module-predicate #$isa))

(toplevel
  (inference-removal-module-use-meta-removal #$isa :meta-removal-completely-enumerable-pos))
(toplevel
  (inference-removal-module-use-meta-removal #$isa :meta-removal-completely-decidable-pos))
(toplevel
  (inference-removal-module-use-generic #$isa :removal-completely-decidable-neg))
(toplevel
  (inference-removal-module-use-generic #$isa :removal-abduction-pos-check))
(toplevel
  (inference-removal-module-use-generic #$isa :removal-abduction-pos-unify))
(toplevel
  (inference-removal-module-use-generic #$isa :removal-relation-all-exists-check))
(toplevel
  (inference-removal-module-use-generic #$isa :removal-relation-all-exists-unify))
(toplevel
  (inference-removal-module-use-generic #$isa :removal-relation-exists-all-check))
(toplevel
  (inference-removal-module-use-generic #$isa :removal-backchain-required-prune))

(toplevel
  (inference-preference-module :isa-x-y-pos
    (list :sense :pos
          :predicate #$isa
          :required-pattern (list #$isa :not-fully-bound :not-fully-bound)
          :preference-level :disallowed)))

(toplevel
  (inference-preference-module :all-instances-pos
    (list :sense :pos
          :predicate #$isa
          :required-pattern (list #$isa :not-fully-bound :fully-bound)
          :preference 'all-instances-pos-preference)))

(toplevel
  (inference-preference-module :all-isa-pos
    (list :sense :pos
          :predicate #$isa
          :required-pattern (list #$isa :fully-bound :not-fully-bound)
          :preference-level :dispreferred)))

(toplevel
  (inference-preference-module :all-elementof-pos
    (list :sense :pos
          :predicate #$elementOf
          :required-pattern (list #$elementOf :fully-bound :not-fully-bound)
          :preference-level :grossly-dispreferred)))

(toplevel
  (inference-removal-module :removal-isa-collection-check-pos
    (list :sense :pos
          :predicate #$isa
          :required-pattern (list #$isa :fully-bound :fort)
          :cost 'removal-isa-collection-check-pos-cost
          :expand 'removal-isa-collection-check-pos-expand
          :documentation "(#$isa <fully-bound> <fort>)"
          :example "(#$isa #$Dog #$Collection)
(#$isa (#$JuvenileFn #$Dog) #$Collection)")))

(toplevel
  (inference-removal-module :removal-isa-collection-check-neg
    (list :sense :neg
          :predicate #$isa
          :required-pattern (list #$isa :fort :fort)
          :cost 'removal-isa-collection-check-neg-cost
          :expand 'removal-isa-collection-check-neg-expand
          :documentation "(#$not (#$isa <fort> <fort>))"
          :example "(#$not (#$isa #$Dog #$Predicate))")))

(toplevel
  (inference-removal-module :removal-isa-naut-collection-check-pos
    (list :sense :pos
          :predicate #$isa
          :required-pattern (list #$isa :fort :closed-naut)
          :cost 'removal-isa-naut-collection-check-pos-cost
          :expand 'removal-isa-naut-collection-check-pos-expand
          :documentation ""
          :example "")))

(toplevel
  (inference-removal-module :removal-isa-naut-collection-lookup-pos
    (list :sense :pos
          :predicate #$isa
          :required-pattern (list #$isa (list :not :fort) :closed-naut)
          :completeness :grossly-incomplete
          :cost 'removal-isa-naut-collection-lookup-pos-cost
          :expand 'removal-isa-naut-collection-lookup-pos-expand
          :documentation ""
          :example "")))

(toplevel
  (inference-removal-module :removal-isa-defn-pos
    (list :sense :pos
          :predicate #$isa
          :required-pattern (list #$isa :fully-bound :fort)
          :required 'removal-isa-defn-pos-required
          :cost 'removal-isa-defn-pos-cost
          :expand 'removal-isa-defn-pos-expand
          :documentation "(#$isa <fully-bound> <fort>)
via passing a #$defnIff or a #$defnSufficient"
          :example "(#$isa 42 #$Integer)")))

(toplevel
  (inference-removal-module :removal-isa-defn-neg
    (list :sense :neg
          :predicate #$isa
          :required-pattern (list #$isa :fully-bound :fort)
          :cost 'removal-isa-defn-neg-cost
          :expand 'removal-isa-defn-neg-expand
          :documentation "(#$not (#$isa <fully-bound> <fort>))
via failing a #$defnIff or a #$defnNecessary"
          :example "(#$not (#$isa 42 #$SubLString))")))

(toplevel
  (inference-removal-module :removal-all-isa
    (list :sense :pos
          :predicate #$isa
          :required-pattern (list #$isa :fully-bound :not-fully-bound)
          :cost-expression '*average-all-isa-count*
          :expand 'removal-all-isa-expand
          :documentation "(#$isa <fort> <not fully-bound>)"
          :example "(#$isa #$Dog ?COL)
(#$isa (#$JuvenileFn #$Cougar) ?COL)")))

(toplevel
  (note-funcall-helper-function 'removal-all-isa-expand))

(toplevel
  (inference-removal-module :removal-all-instances
    (list :sense :pos
          :predicate #$isa
          :required-pattern (list #$isa :not-fully-bound :fort)
          :cost 'removal-all-instances-cost
          :completeness-pattern (list :call 'removal-all-instances-completeness :input)
          :input-extract-pattern (list :template
                                       (list #$isa :anything (list :bind 'collection))
                                       (list :value 'collection))
          :output-generate-pattern (list :call 'removal-all-instances-iterator :input)
          :output-construct-pattern (list #$isa :input (list :value 'collection))
          :support-module :isa
          :support-strength :default
          :documentation "(#$isa <not fully-bound> <fort>)"
          :example "(#$isa ?DOG #$Dog)")))

(toplevel
  (register-solely-specific-removal-module-predicate #$elementOf))

(toplevel
  (inference-removal-module :removal-elementof-check
    (list :sense :pos
          :predicate #$elementOf
          :required-pattern (list #$elementOf :fully-bound (cons #$TheSet :fully-bound))
          :cost-expression '*hl-module-check-cost*
          :completeness :complete
          :expand 'removal-elementof-check-expand
          :documentation "(#$elementOf <fully-bound> (#$TheSet . <fully-bound>))"
          :example "(#$elementOf #$Dog (#$TheSet #$Dog #$Cat))")))

(toplevel
  (inference-removal-module :removal-not-elementof-check
    (list :sense :neg
          :predicate #$elementOf
          :required-pattern (list #$elementOf :fully-bound (cons #$TheSet :fully-bound))
          :cost-expression '*hl-module-check-cost*
          :completeness :complete
          :expand 'removal-not-elementof-check-expand
          :documentation "(#$not (#$elementOf <fully-bound> (#$TheSet . <fully-bound>)))"
          :example "(#$not (#$elementOf #$Bird (#$TheSet #$Dog #$Cat)))")))

(toplevel
  (inference-removal-module :removal-elementof-collection-check
    (list :sense :pos
          :predicate #$elementOf
          :required-pattern (list #$elementOf :fort :collection-fort)
          :cost-expression '*hl-module-check-cost*
          :expand 'removal-elementof-collection-check-expand
          :documentation "(#$elementOf <fort> <fort>)
 where <fort> is a collection "
          :example "(#$elementOf #$Dog #$Collection)")))

(toplevel
  (inference-removal-module :removal-elementof-collection-defn-check
    (list :sense :pos
          :predicate #$elementOf
          :required-pattern (list #$elementOf :fully-bound :collection-fort)
          :cost-expression '*hl-module-check-cost*
          :expand 'removal-elementof-collection-defn-check-expand
          :documentation "(#$elementOf <fully-bound> <fort>)
 where <fort> is a collection"
          :example "(#$elementOf 42 #$Integer))
via passing a #$defnIff or a #$defnSufficient")))

(toplevel
  (inference-removal-module :removal-elementof-set-check
    (list :sense :pos
          :predicate #$elementOf
          :required-pattern (list #$elementOf :fully-bound
                                  (list :and :fort (list :not (list :test 'collection-p))))
          :cost-expression '*hl-module-check-cost*
          :complete-pattern (list :test 'removal-completely-asserted-asent?)
          :input-extract-pattern (list :template
                                       (list :bind 'asent)
                                       (list :value 'asent))
          :output-generate-pattern (list :call 'removal-elementof-set-check-iterator :input)
          :output-decode-pattern (list :template
                                       (list :bind 'assertion)
                                       (list :value 'assertion))
          :output-construct-pattern (list :call 'gaf-formula :input)
          :support-pattern (list (list :value 'assertion))
          :documentation "(#$elementOf <fully-bound> <fort>)
 where <fort> is fort set but not a collection"
          :example "(#$elementOf #$GrayColor #$BlackAndWhiteColorScheme)
via the KB assertion (#$elementOf #$GrayColor #$BlackAndWhiteColorScheme)")))

(toplevel
  (inference-removal-module :removal-not-elementof-collection-check
    (list :sense :neg
          :predicate #$elementOf
          :required-pattern (list #$elementOf :fort :collection-fort)
          :cost 'removal-not-elementof-collection-check-cost
          :expand 'removal-not-elementof-collection-check-expand
          :documentation "(#$not (#$elementOf <fort> <fort>))
where arg2 is a collection"
          :example "(#$not (#$elementOf #$Dog #$Predicate))")))

(toplevel
  (inference-removal-module :removal-not-elementof-collection-defn-check
    (list :sense :neg
          :predicate #$elementOf
          :required-pattern (list #$elementOf :fully-bound :collection-fort)
          :cost-expression '*hl-module-check-cost*
          :expand 'removal-not-elementof-collection-defn-check-expand
          :documentation "(#$not (#$elementOf <fully-bound> <fort>))
where arg2 is a collection"
          :example "(#$not (#$elementOf 42 #$SubLString))
via failing a #$defnIff or a #$defnNecessary")))

(toplevel
  (inference-removal-module :removal-not-elementof-set-check
    (list :sense :neg
          :predicate #$elementOf
          :required-pattern (list #$elementOf :fully-bound
                                  (list :and :fort (list :not (list :test 'collection-p))))
          :cost 'removal-not-elementof-set-check-cost
          :completeness-pattern (list :call 'removal-not-elementof-set-check-completeness :input)
          :input-extract-pattern (list :template
                                       (list :bind 'asent)
                                       (list :value 'asent))
          :output-generate-pattern (list :call 'removal-not-elementof-set-check-iterator :input)
          :output-decode-pattern (list :template
                                       (list :bind 'assertion)
                                       (list :value 'assertion))
          :output-construct-pattern (list :call 'gaf-formula :input)
          :support-pattern (list (list :value 'assertion))
          :documentation "(#$not (#$elementOf <fully-bound> <fort>))
where <fort> is a set but not a collection"
          :example "(#$not (#$elementOf #$RedColor #$BlackAndWhiteColorScheme))
via the KB assertion
 (#$not (#$elementOf #$RedColor #$BlackAndWhiteColorScheme))")))

(toplevel
  (inference-removal-module :removal-elementof-thesetof-check
    (list :sense :pos
          :predicate #$elementOf
          :required-pattern (list #$elementOf :fully-bound (cons #$TheSetOf :fully-bound))
          :cost-expression '*expensive-hl-module-check-cost*
          :expand 'removal-elementof-thesetof-check-expand
          :documentation "(#$elementOf <fully-bound> (#$TheSetOf <variable> <fully-bound>))"
          :example "(#$elementOf #$France
  (#$TheSetOf ?COUNTRY
    (#$bordersOn ?COUNTRY #$Germany)))")))

(toplevel
  (inference-removal-module :removal-isa-thecollectionof-check
    (list :sense :pos
          :predicate #$isa
          :required-pattern (list #$isa :fully-bound
                                  (list :nat (cons #$TheCollectionOf :fully-bound)))
          :exclusive 'removal-always-exclusive ; [Clyc] was T, which is no function
          :supplants (list :removal-all-instances)
          :cost-expression '*expensive-hl-module-check-cost*
          :expand 'removal-isa-thecollectionof-check-expand
          :documentation "(#$isa <fully-bound> (#$TheCollectionOf <variable> <fully-bound>))"
          :example "(#$isa #$France
  (#$TheCollectionOf ?COUNTRY
    (#$politiesBorderEachOther ?COUNTRY #$Germany)))")))

(toplevel
  (inference-removal-module :removal-not-elementof-thesetof-check
    (list :sense :neg
          :predicate #$elementOf
          :required-pattern (list #$elementOf :fully-bound (cons #$TheSetOf :fully-bound))
          :cost-expression '*inference-recursive-query-overhead*
          :expand 'removal-not-elementof-thesetof-check-expand
          :documentation "(#$not (#$elementOf <fully-bound> (#$TheSetOf <variable> <fully-bound>)))"
          :example "(#$not
  (#$elementOf #$Spain
    (#$TheSetOf ?COUNTRY
      (#$bordersOn ?COUNTRY #$Germany))))")))

(toplevel
  (inference-removal-module :removal-not-isa-thecollectionof-check
    (list :sense :neg
          :predicate #$isa
          :required-pattern (list #$isa :fully-bound
                                  (list :nat (cons #$TheCollectionOf :fully-bound)))
          :cost-expression '*inference-recursive-query-overhead*
          :expand 'removal-not-isa-thecollectionof-check-expand
          :documentation "(#$not (#$isa <fully-bound> (#$TheCollectionOf <variable> <fully-bound>)))"
          :example "(#$not
  (#$elementOf #$Spain
    (#$TheSetOf ?COUNTRY
      (#$politiesBorderEachOther ?COUNTRY #$Germany))))")))

(toplevel
  (inference-removal-module :removal-all-elementof
    (list :sense :pos
          :predicate #$elementOf
          :required-pattern (list #$elementOf :fort :not-fully-bound)
          :cost-expression '*average-all-isa-count*
          :completeness :grossly-incomplete
          :expand 'removal-all-elementof-expand
          :documentation "(#$elementOf <fort> <not fully-bound>)"
          :example "(#$elementOf #$Dog ?WHAT)")))

(toplevel
  (inference-removal-module :removal-nat-all-elementof
    (list :sense :pos
          :predicate #$elementOf
          :required-pattern (list #$elementOf (cons :fully-bound :fully-bound) :not-fully-bound)
          :cost-expression '*average-all-isa-count*
          :completeness :grossly-incomplete
          :expand 'removal-nat-all-elementof-expand
          :documentation "(#$elementOf (<fully-bound> . <fully-bound>) <not fully-bound>)
via #$resultIsa and #$resultIsaArg"
          :example "(#$elementOf (#$JuvenileFn #$Cougar) ?WHAT)")))

(toplevel
  (inference-removal-module :removal-elementof-unify
    (list :sense :pos
          :predicate #$elementOf
          :required-pattern (list #$elementOf :not-fully-bound (cons #$TheSet :fully-bound))
          :cost 'removal-elementof-unify-cost
          :completeness :complete
          :expand 'removal-elementof-unify-expand
          :documentation "(#$elementOf <not fully-bound> (#$TheSet . <fully-bound>))"
          :example "(#$elementOf ?WHAT (#$TheSet #$Dog #$Cat))")))

(toplevel
  (inference-removal-module :removal-elementof-collection-unify
    (list :sense :pos
          :predicate #$elementOf
          :required-pattern (list #$elementOf :not-fully-bound :collection-fort)
          :cost 'removal-elementof-collection-unify-cost
          :completeness-pattern (list :call 'removal-elementof-collection-unify-completeness :input)
          :input-extract-pattern (list :template
                                       (list #$elementOf :anything (list :bind 'collection))
                                       (list :value 'collection))
          :output-generate-pattern (list :call 'removal-elementof-collection-unify-iterator :input)
          :output-construct-pattern (list #$elementOf :input (list :value 'collection))
          :support-module :isa
          :support-strength :default
          :documentation "(#$elementOf <not fully-bound> <fort>)
where arg2 is a collection"
          :example "(#$elementOf ?DOG #$Dog)")))

(toplevel
  (inference-removal-module :removal-elementof-set-unify
    (list :sense :pos
          :predicate #$elementOf
          :required-pattern (list #$elementOf :not-fully-bound
                                  (list :and :fort (list :not (list :test 'collection-p))))
          :cost 'removal-elementof-set-unify-cost
          :complete-pattern (list :test 'removal-completely-asserted-asent?)
          :input-extract-pattern (list :template
                                       (list :bind 'asent)
                                       (list :value 'asent))
          :output-generate-pattern (list :call 'removal-elementof-set-unify-iterator :input)
          :output-decode-pattern (list :template
                                       (list :bind 'assertion)
                                       (list :value 'assertion))
          :output-construct-pattern (list :call 'gaf-formula :input)
          :support-pattern (list (list :value 'assertion))
          :documentation "(#$elementOf <not fully-bound> <fort>)
where arg2 is not a collection"
          :example "(#$elementOf ?ELEM #$BlackAndWhiteColorScheme)")))

(toplevel
  (inference-removal-module :removal-elementof-thesetof-unify
    (list :sense :pos
          :predicate #$elementOf
          :required-pattern (list #$elementOf :not-fully-bound (cons #$TheSetOf :fully-bound))
          :cost 'removal-elementof-thesetof-unify-cost
          :expand 'removal-elementof-thesetof-unify-expand
          :documentation "(#$elementOf <not fully-bound> (#$TheSetOf <variable> <fully-bound>))"
          :example "(#$elementOf ?WHAT
  (#$TheSetOf ?COUNTRY
    (#$bordersOn ?COUNTRY #$Germany)))")))

(toplevel
  (inference-removal-module :removal-isa-thecollectionof-unify
    (list :sense :pos
          :predicate #$isa
          :required-pattern (list #$isa :not-fully-bound
                                  (list :nat (cons #$TheCollectionOf :fully-bound)))
          :exclusive 'removal-always-exclusive ; [Clyc] was T
          :supplants (list :removal-all-instances)
          :cost 'removal-isa-thecollectionof-unify-cost
          :expand 'removal-isa-thecollectionof-unify-expand
          :documentation "(#$isa <not fully-bound> (#$TheCollectionOf <variable> <fully-bound>))"
          :example "(#$isa ?WHAT
  (#$TheCollectionOf ?COUNTRY
    (#$politiesBorderEachOther ?COUNTRY #$Germany)))")))

(toplevel
  (inference-removal-module :removal-isa-subcollection-of-with-relation-to-fn-unify
    (list :sense :pos
          :predicate #$isa
          :required-pattern (list #$isa :not-fully-bound
                                  (list :nat (cons #$SubcollectionOfWithRelationToFn :fully-bound)))
          :cost 'removal-isa-subcollection-cost
          :completeness :grossly-incomplete
          :expand 'removal-isa-subcollection-unify-expand
          :documentation "(#$isa <not fully-bound> (#$SubcollectionOfWithRelationToFn . <fully-bound>))")))

(toplevel
  (inference-removal-module :removal-isa-subcollection-of-with-relation-to-fn-check
    (list :sense :pos
          :predicate #$isa
          :required-pattern (list #$isa :fully-bound
                                  (list :nat (cons #$SubcollectionOfWithRelationToFn :fully-bound)))
          :cost-expression '*expensive-hl-module-check-cost*
          :completeness :grossly-incomplete
          :expand 'removal-isa-subcollection-unify-expand
          :documentation "(#$isa <fully-bound> (#$SubcollectionOfWithRelationToFn . <fully-bound>))")))

(toplevel
  (inference-removal-module :removal-isa-subcollection-of-with-relation-from-fn-unify
    (list :sense :pos
          :predicate #$isa
          :required-pattern (list #$isa :not-fully-bound
                                  (list :nat (cons #$SubcollectionOfWithRelationFromFn :fully-bound)))
          :cost 'removal-isa-subcollection-cost
          :completeness :grossly-incomplete
          :expand 'removal-isa-subcollection-unify-expand
          :documentation "(#$isa <not fully-bound> (#$SubcollectionOfWithRelationFromFn . <fully-bound>))")))

(toplevel
  (inference-removal-module :removal-isa-subcollection-of-with-relation-from-fn-check
    (list :sense :pos
          :predicate #$isa
          :required-pattern (list #$isa :fully-bound
                                  (list :nat (cons #$SubcollectionOfWithRelationFromFn :fully-bound)))
          :cost-expression '*expensive-hl-module-check-cost*
          :completeness :grossly-incomplete
          :expand 'removal-isa-subcollection-unify-expand
          :documentation "(#$isa <fully-bound> (#$SubcollectionOfWithRelationFromFn . <fully-bound>))")))

(toplevel
  (inference-removal-module :removal-isa-subcollection-of-with-relation-to-type-fn-unify
    (list :sense :pos
          :predicate #$isa
          :required-pattern (list #$isa :not-fully-bound
                                  (list :nat (cons #$SubcollectionOfWithRelationToTypeFn :fully-bound)))
          :cost 'removal-isa-subcollection-cost
          :completeness :grossly-incomplete
          :expand 'removal-isa-subcollection-unify-expand
          :documentation "(#$isa <not fully-bound> (#$SubcollectionOfWithRelationToTypeFn . <fully-bound>))")))

(toplevel
  (inference-removal-module :removal-isa-subcollection-of-with-relation-to-type-fn-check
    (list :sense :pos
          :predicate #$isa
          :required-pattern (list #$isa :fully-bound
                                  (list :nat (cons #$SubcollectionOfWithRelationToTypeFn :fully-bound)))
          :cost-expression '*expensive-hl-module-check-cost*
          :completeness :grossly-incomplete
          :expand 'removal-isa-subcollection-unify-expand
          :documentation "(#$isa <fully-bound> (#$SubcollectionOfWithRelationToTypeFn . <fully-bound>))")))

(toplevel
  (inference-removal-module :removal-isa-subcollection-of-with-relation-from-type-fn-unify
    (list :sense :pos
          :predicate #$isa
          :required-pattern (list #$isa :not-fully-bound
                                  (list :nat (cons #$SubcollectionOfWithRelationFromTypeFn :fully-bound)))
          :cost 'removal-isa-subcollection-cost
          :completeness :grossly-incomplete
          :expand 'removal-isa-subcollection-unify-expand
          :documentation "(#$isa <not fully-bound> (#$SubcollectionOfWithRelationFromTypeFn . <fully-bound>))")))

(toplevel
  (inference-removal-module :removal-isa-subcollection-of-with-relation-from-type-fn-check
    (list :sense :pos
          :predicate #$isa
          :required-pattern (list #$isa :fully-bound
                                  (list :nat (cons #$SubcollectionOfWithRelationFromTypeFn :fully-bound)))
          :cost-expression '*expensive-hl-module-check-cost*
          :completeness :grossly-incomplete
          :expand 'removal-isa-subcollection-unify-expand
          :documentation "(#$isa <fully-bound> (#$SubcollectionOfWithRelationFromTypeFn . <fully-bound>))")))

(toplevel
  (inference-removal-module :removal-isa-subcollection-occurs-at-fn-unify
    (list :sense :pos
          :predicate #$isa
          :required-pattern (list #$isa :not-fully-bound
                                  (list :nat (cons #$SubcollectionOccursAtFn :fully-bound)))
          :cost 'removal-isa-subcollection-cost
          :completeness :grossly-incomplete
          :expand 'removal-isa-subcollection-unify-expand
          :documentation "(#$isa <not fully-bound> (#$SubcollectionOccursAtFn . <fully-bound>))")))

(toplevel
  (inference-removal-module :removal-isa-subcollection-occurs-at-fn-check
    (list :sense :pos
          :predicate #$isa
          :required-pattern (list #$isa :fully-bound
                                  (list :nat (cons #$SubcollectionOccursAtFn :fully-bound)))
          :cost-expression '*expensive-hl-module-check-cost*
          :completeness :grossly-incomplete
          :expand 'removal-isa-subcollection-unify-expand
          :documentation "(#$isa <fully-bound> (#$SubcollectionOccursAtFn . <fully-bound>))")))

(toplevel
  (inference-removal-module :removal-isa-collection-subset-fn-unify
    (list :sense :pos
          :predicate #$isa
          :required-pattern (list #$isa :not-fully-bound
                                  (list :nat (cons #$CollectionSubsetFn :fully-bound)))
          :cost 'removal-collection-subset-fn-cost
          :completeness :grossly-incomplete
          :expand 'removal-isa-subcollection-unify-expand
          :documentation "(#$isa <not fully-bound> (#$CollectionSubsetFn . <fully-bound>))")))

(toplevel
  (inference-removal-module :removal-isa-collection-subset-fn-check
    (list :sense :pos
          :predicate #$isa
          :required-pattern (list #$isa :fully-bound
                                  (list :nat (cons #$CollectionSubsetFn :fully-bound)))
          :cost-expression '*expensive-hl-module-check-cost*
          :completeness :grossly-incomplete
          :expand 'removal-isa-subcollection-unify-expand
          :documentation "(#$isa <fully-bound> (#$CollectionSubsetFn . <fully-bound>))")))

(toplevel
  (inference-removal-module :removal-isa-collection-intersection-2-fn-unify
    (list :sense :pos
          :predicate #$isa
          :required-pattern (list #$isa :not-fully-bound
                                  (list :nat (cons #$CollectionIntersection2Fn :fully-bound)))
          :cost 'removal-isa-subcollection-cost
          :completeness :grossly-incomplete
          :expand 'removal-isa-subcollection-unify-expand
          :documentation "(#$isa <not fully-bound> (#$CollectionIntersection2Fn . <fully-bound>))")))

(toplevel
  (inference-removal-module :removal-isa-collection-intersection-2-fn-check
    (list :sense :pos
          :predicate #$isa
          :required-pattern (list #$isa :fully-bound
                                  (list :nat (cons #$CollectionIntersection2Fn :fully-bound)))
          :cost-expression '*expensive-hl-module-check-cost*
          :completeness :grossly-incomplete
          :expand 'removal-isa-subcollection-unify-expand
          :documentation "(#$isa <fully-bound> (#$CollectionIntersection2Fn . <fully-bound>))")))

(toplevel
  (inference-removal-module :removal-isa-collection-difference-fn-unify
    (list :sense :pos
          :predicate #$isa
          :required-pattern (list #$isa :not-fully-bound
                                  (list :nat (cons #$CollectionDifferenceFn :fully-bound)))
          :cost 'removal-isa-subcollection-cost
          :completeness :grossly-incomplete
          :expand 'removal-isa-subcollection-unify-expand
          :documentation "(#$isa <not fully-bound> (#$CollectionDifferenceFn . <fully-bound>))")))

(toplevel
  (inference-removal-module :removal-isa-collection-difference-fn-check
    (list :sense :pos
          :predicate #$isa
          :required-pattern (list #$isa :fully-bound
                                  (list :nat (cons #$CollectionDifferenceFn :fully-bound)))
          :cost-expression '*expensive-hl-module-check-cost*
          :completeness :grossly-incomplete
          :expand 'removal-isa-subcollection-unify-expand
          :documentation "(#$isa <fully-bound> (#$CollectionDifferenceFn . <fully-bound>))")))

(toplevel
  (inference-conjunctive-removal-module :removal-all-isa-of-type
    (list :every-predicates (list #$isa)
          :applicability 'removal-all-isa-of-type-applicability
          :completeness-pattern (list :template
                                      (list nil
                                            (list (list (list :bind 'mt-1)
                                                        (list :bind 'asent-1))
                                                  (list (list :bind 'mt-2)
                                                        (list :bind 'asent-2))))
                                      (list :call 'removal-all-isa-of-type-completeness
                                            (list :value 'asent-1)
                                            (list :value 'mt-1)
                                            (list :value 'asent-2)
                                            (list :value 'mt-2)))
          :cost 'removal-all-isa-of-type-cost
          :expand 'removal-all-isa-of-type-expand
          :documentation "(#$and (#$isa <fort1> <varN>)
           (#$isa <varN> <fort2>))"
          :example "(#$and (#$isa #$AbrahamLincoln ?OCCUPATION)
           (#$isa ?OCCUPATION #$PersonTypeByOccupation))")))

;; quotedIsa modules

(toplevel
  (register-solely-specific-removal-module-predicate #$quotedIsa))

(toplevel
  (inference-removal-module-use-meta-removal #$quotedIsa :meta-removal-completely-enumerable-pos))
(toplevel
  (inference-removal-module-use-meta-removal #$quotedIsa :meta-removal-completely-decidable-pos))
(toplevel
  (inference-removal-module-use-generic #$quotedIsa :removal-completely-decidable-neg))

(toplevel
  (inference-preference-module :quoted-isa-x-y-pos
    (list :sense :pos
          :predicate #$quotedIsa
          :required-pattern (list #$quotedIsa :not-fully-bound :not-fully-bound)
          :preference-level :disallowed)))

(toplevel
  (inference-preference-module :all-quoted-instances-pos
    (list :sense :pos
          :predicate #$quotedIsa
          :required-pattern (list #$quotedIsa :not-fully-bound :fully-bound)
          :preference 'all-quoted-instances-pos-preference)))

(toplevel
  (inference-preference-module :all-quoted-isa-pos
    (list :sense :pos
          :predicate #$quotedIsa
          :required-pattern (list #$quotedIsa :fully-bound :not-fully-bound)
          :preference-level :dispreferred)))

(toplevel
  (inference-removal-module :removal-quoted-isa-collection-check-pos
    (list :sense :pos
          :predicate #$quotedIsa
          :required-pattern (list #$quotedIsa :fort :fort)
          :cost 'removal-quoted-isa-collection-check-pos-cost
          :expand 'removal-quoted-isa-collection-check-pos-expand
          :documentation "(#$quotedIsa <fort> <fort>)")))

(toplevel
  (inference-removal-module :removal-quoted-isa-collection-check-neg
    (list :sense :neg
          :predicate #$quotedIsa
          :required-pattern (list #$quotedIsa :fort :fort)
          :cost 'removal-quoted-isa-collection-check-neg-cost
          :expand 'removal-quoted-isa-collection-check-neg-expand
          :documentation "(#$not (#$quotedIsa <fort> <fort>))"
          :example "(#$not (#$quotedIsa #$Dog #$Predicate))")))

(toplevel
  (inference-removal-module :removal-quoted-isa-defn-pos
    (list :sense :pos
          :predicate #$quotedIsa
          :required-pattern (list #$quotedIsa :fully-bound :fort)
          :required 'removal-quoted-isa-defn-pos-required
          :cost 'removal-quoted-isa-defn-pos-cost
          :expand 'removal-quoted-isa-defn-pos-expand
          :documentation "(#$quotedIsa <fully-bound> <fort>)
via passing a #$defnIff or a #$defnSufficient"
          :example "(#$quotedIsa 42 #$SubLInteger)")))

(toplevel
  (inference-removal-module :removal-quoted-isa-defn-neg
    (list :sense :neg
          :predicate #$quotedIsa
          :required-pattern (list #$quotedIsa :fully-bound :fort)
          :cost 'removal-quoted-isa-defn-neg-cost
          :expand 'removal-quoted-isa-defn-neg-expand
          :documentation "(#$not (#$quotedIsa <fully-bound> <fort>))
via failing a #$defnIff or a #$defnNecessary"
          :example "(#$not (#$quotedIsa 42 #$SubLString))")))

(toplevel
  (inference-removal-module :removal-nat-quoted-isa
    (list :sense :pos
          :predicate #$quotedIsa
          :required-pattern (list #$quotedIsa (cons :fully-bound :fully-bound) :fort)
          :cost-expression '*hl-module-check-cost*
          :expand 'removal-nat-quoted-isa-expand
          :documentation "(#$quotedIsa (<fully-bound> . <fully-bound>) <fort>)")))

(toplevel
  (inference-removal-module :removal-all-quoted-isa
    (list :sense :pos
          :predicate #$quotedIsa
          :required-pattern (list #$quotedIsa :fort :not-fully-bound)
          :cost-expression '*average-all-isa-count*
          :expand 'removal-all-quoted-isa-expand
          :documentation "(#$quotedIsa <fort> <not fully-bound>)"
          :example "(#$quotedIsa #$Dog ?COL)")))

(toplevel
  (inference-removal-module :removal-nat-all-quoted-isa
    (list :sense :pos
          :predicate #$quotedIsa
          :required-pattern (list #$quotedIsa (cons :fully-bound :fully-bound) :not-fully-bound)
          :cost-expression '*average-all-isa-count*
          :expand 'removal-nat-all-quoted-isa-expand
          :documentation "(#$quotedIsa (<fully-bound> . <fully-bound>) <not fully-bound>)"
          :example "(#$quotedIsa (#$JuvenileFn #$Cougar) ?COL)")))

(toplevel
  (inference-removal-module :removal-all-quoted-instances
    (list :sense :pos
          :predicate #$quotedIsa
          :required-pattern (list #$quotedIsa :not-fully-bound :fort)
          :cost 'removal-all-quoted-instances-cost
          :completeness-pattern (list :call 'removal-all-quoted-instances-completeness :input)
          :input-extract-pattern (list :template
                                       (list #$quotedIsa :anything (list :bind 'collection))
                                       (list :value 'collection))
          :output-generate-pattern (list :call 'removal-all-quoted-instances-iterator :input)
          :output-construct-pattern (list #$quotedIsa :input (list :value 'collection))
          :support-module :isa
          :support-strength :default
          :documentation "(#$quotedIsa <not fully-bound> <fort>)")))

#|
  Copyright (c) 2026 Clyc contributors

  This file is part of Clyc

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

;; [Clyc] 2026-12-30: *removal-recursive-ask-depth* is defined in a file (or at a place) that loads
;; later; without this the LET below bound it as a lexical variable, so the
;; binding reached nothing outside its own form (notes/port-bugs.md).
(declaim (special *removal-recursive-ask-depth*))

;;; [Clyc] Removal modules for predicates whose module files LarKC did not ship
;;; (removal-modules-ist, -true-sentence, -nearest-isa, -genlinverse,
;;; -negationpreds, -admitted-formula; see the MISSING-LARKC lines in
;;; clyc.asd) and for three lookups whose functions were stripped from files it
;;; did ship (#$natFunction, #$quotedIsa). Everything here is NEW, written from
;;; the meaning of each predicate and checked against the answer counts of the
;;; OpenCyc 4.0 server (tools/tests/queries4-*). They are simple: each computes
;;; its answers directly and gives one :opaque or SBHL support per answer.

(defparameter *clyc-core-module-cost* 2)

(defun removal-unify-and-add (asent values argnum support-module)
  "Add one answer for each of VALUES that unifies with argument ARGNUM of ASENT."
  (let ((arg (formula-arg asent argnum)))
    (dolist (value values)
      (let ((v-bindings (term-unify arg value t t)))
        (when v-bindings
          (removal-add-node (make-hl-support support-module
                                             (clyc-support-sentence-in-order
                                              support-module (subst-bindings v-bindings asent)))
                            v-bindings)))))
  nil)

;; [Clyc] The server writes a :negationpreds or :disjointwith support found
;; with one argument open with its two arguments in the order of terms
;; (forms test sampsup3: 104 of 104 supports of #$disjointWith,
;; #$negationPreds and #$negationInverse questions), whichever was asked,
;; and with both given too (supfam).
(defun clyc-support-sentence-in-order (support-module sentence)
  (if (and (member support-module '(:negationpreds :disjointwith :sibling-disjoint))
           (consp sentence) (= (length sentence) 3))
      (cons (first sentence) (sort-terms (list (second sentence) (third sentence)) t t))
      sentence))

(defun minimal-collections (cols)
  "The members of COLS that have no proper spec in COLS."
  (remove-if (lambda (col)
               (some (lambda (other)
                       (and (not (eq other col))
                            (genl? other col)
                            (not (genl? col other))))
                     cols))
             cols))

;;; #$nearestIsa, #$nearestGenls

(defun removal-nearest-isa-expand (asent &optional sense)
  (declare (ignore sense))
  (let ((term (atomic-sentence-arg1 asent)))
    (when (fort-p term)
      (removal-unify-and-add asent (minimal-collections (asserted-isa term)) 2 :isa)))
  nil)

(defun removal-nearest-genls-expand (asent &optional sense)
  (declare (ignore sense))
  (let ((col (atomic-sentence-arg1 asent)))
    (when (fort-p col)
      (removal-unify-and-add asent
                             (or (minimal-collections (remove col (asserted-genls col)))
                                 ;; [Clyc] a collection with no #$genls in view
                                 ;; has #$Thing, as on the server (metamt)
                                 (and (not (eq col #$Thing))
                                      (ignore-errors (isa? col #$Collection))
                                      (list #$Thing)))
                             2 :genls)))
  nil)

;;; #$quotedIsa with the collection open

(defun all-quoted-isa (term &optional mt tv)
  "Every collection TERM is a quoted instance of: its asserted ones and their genls."
  (let ((result nil))
    (dolist (col (if mt
                     (let* ((*mt* (update-inference-mt-relevance-mt mt))
                            (*relevant-mt-function* (update-inference-mt-relevance-function mt))
                            (*relevant-mts* (update-inference-mt-relevance-mt-list mt)))
                       (sbhl-asserted-true-links (get-sbhl-module #$quotedIsa) term nil))
                     (sbhl-asserted-true-links (get-sbhl-module #$quotedIsa) term nil)))
      (dolist (genl (adjoin col (all-genls col mt tv)))
        (pushnew genl result)))
    (nreverse result)))

(defun removal-all-quoted-isa-expand (asent &optional sense)
  (declare (ignore sense))
  (let ((term (atomic-sentence-arg1 asent)))
    (when (fort-p term)
      (removal-unify-and-add asent (all-quoted-isa term) 2 :isa)))
  nil)

;;; #$genlInverse through the SBHL graph

(defun removal-genl-inverse-expand (asent &optional sense)
  (declare (ignore sense))
  (let ((arg1 (atomic-sentence-arg1 asent))
        (arg2 (atomic-sentence-arg2 asent)))
    (cond ((fort-p arg1)
           (removal-unify-and-add asent (all-genl-inverses arg1) 2 :genlpreds))
          ((fort-p arg2)
           (removal-unify-and-add asent (all-spec-inverses arg2) 1 :genlpreds))))
  nil)

;; (#$negationPreds P ?X), either way round. The server's answers, found by
;; asking it, are the predicates asserted to be negation predicates of P or of
;; a more general predicate of P, in either argument place, less any that has
;; a more general predicate among them: 4 for #$isa, one of them from
;; #$elementOf, and for #$likesAsFriend not #$hates, which is asserted, because
;; its genlPreds #$negativeVestedInterest is there too. The full SBHL closure,
;; which also goes down from each answer, has 122 for #$isa.
(defun removal-always-exclusive (asent &optional sense)
  "The :exclusive function of a module that replaces every other one."
  (declare (ignore asent sense))
  t)

;; [Clyc] 2026-12-30: INHERITED-NEGATION-PREDS was defined here and again, later in the load
;; order, in removal-modules-clyc-meta.lisp, whose definition is the one in
;; effect. The dead one is taken out.

;; [Clyc] 2026-12-30: REMOVAL-NEGATION-PREDS-INHERITED-EXPAND was defined here and again, later in the load
;; order, in removal-modules-clyc-meta.lisp, whose definition is the one in
;; effect. The dead one is taken out.

;;; #$natFunction with the function given. The module is declared in
;;; removal-modules-natfunction.lisp; its two functions were stripped.

(defun removal-nat-function-lookup-cost (asent &optional sense)
  (declare (ignore sense))
  (let ((functor (atomic-sentence-arg2 asent)))
    (if (fort-p functor)
        (length (narts-with-functor functor))
        0)))

;; [Clyc] The supports the stored KB gives a #$natFunction or #$natArgument
;; literal in its forward conclusions: the #$termOfUnit assertion of the term
;; and a :code support for the rule, in #$BaseKB. With an :opaque support in
;; the microtheory of the inference instead, a conclusion derived again went
;; to another microtheory than the server's ((#$genls (#$GaseousFn
;; #$Mercury) #$Mercury) to #$UniversalVocabularyMt, not #$BaseKB; steps test
;; sampcount2), and its deduction was not the stored one.
(defparameter *nat-function-code-rule*
  '(#$implies (#$termOfUnit ?NAT (?FUNCTION . ?ARGS))
              (#$natFunction ?NAT ?FUNCTION)))

(defparameter *nat-argument-code-rule*
  '(#$implies (#$and (#$termOfUnit ?NAT ?FORMULA)
                     (#$evaluate ?TERM (#$FormulaArgFn ?ARG ?FORMULA)))
              (#$natArgument ?NAT ?ARG ?TERM)))

(defun clyc-nart-tou-assertion (nart)
  (and (nart-p nart)
       (let ((*mt* #$EverythingPSC)
             (*relevant-mt-function* #'relevant-mt-is-everything))
         (find-if (lambda (a) (and (valid-assertion a) (eq :true (assertion-truth a))))
                  (ignore-errors (gather-gaf-arg-index nart 1 #$termOfUnit))))))

(defun removal-add-nat-node (asent nart v-bindings code-rule)
  "Add an answer to a literal about the function term NART, supported as the KB supports it."
  (let ((tou-assertion (clyc-nart-tou-assertion nart)))
    (if tou-assertion
        (removal-add-node tou-assertion v-bindings
                          (list (make-hl-support :code code-rule #$BaseKB :true-mon)))
        (removal-add-node (make-hl-support :opaque (subst-bindings v-bindings asent))
                          v-bindings))))

(defun removal-nat-function-lookup-expand (asent &optional sense)
  (declare (ignore sense))
  (let ((functor (atomic-sentence-arg2 asent))
        (arg (formula-arg asent 1)))
    (when (fort-p functor)
      (dolist (nart (narts-with-functor functor))
        (let ((v-bindings (term-unify arg nart t t)))
          (when v-bindings
            (removal-add-nat-node asent nart v-bindings *nat-function-code-rule*))))))
  nil)

;;; #$admittedArgument

;; Declared here as well as in defn-functions.lisp, which loads later: the
;; binding below must be a dynamic one.
(defvar *clyc-defn-wff-depth* 0)

(defun clyc-variable-arity-relation? (relation)
  "[Clyc] NEW. T when RELATION is declared a #$VariableArityRelation and has
no fixed #$arity. A relation with no arity at all that is not so declared
(#$CopyFileFn) is checked as one of fixed arity (forms test rule1cnt)."
  (and (not (integerp (ignore-errors (arity relation))))
       (ignore-errors (variable-arity? relation))
       t))

(defun clyc-place-isa-collections (relation argnum)
  "[Clyc] NEW. The collections #$argNIsa itself names for argument ARGNUM of RELATION."
  (let ((pred (and (<= 1 argnum 6)
                   (nth (1- argnum) (list #$arg1Isa #$arg2Isa #$arg3Isa
                                          #$arg4Isa #$arg5Isa #$arg6Isa)))))
    (and pred
         (let ((result nil))
           (dolist (gaf (ignore-errors (gather-gaf-arg-index relation 1 pred)))
             (pushnew (gaf-arg gaf 2) result))
           result))))

(defun clyc-place-genl-collections (relation argnum)
  "[Clyc] NEW. The collections argument ARGNUM of RELATION must be a kind of:
from #$argNGenl and from an #$argAndRestGenl that starts at or before it."
  (let ((result nil)
        (pred (and (<= 1 argnum 6)
                   (nth (1- argnum) (list #$arg1Genl #$arg2Genl #$arg3Genl
                                          #$arg4Genl #$arg5Genl #$arg6Genl)))))
    (when pred
      (setf result (copy-list (ignore-errors (pred-values-in-relevant-mts relation pred *mt*)))))
    (dolist (gaf (ignore-errors (gather-gaf-arg-index relation 1 #$argAndRestGenl)))
      (let ((from (ignore-errors (gaf-arg gaf 2))))
        (when (and (integerp from) (<= from argnum))
          (pushnew (gaf-arg gaf 3) result))))
    result))

(defun clyc-args-isa-admit? (relation term)
  "[Clyc] NEW. T when TERM is known to be an instance of every #$argsIsa collection of RELATION."
  (every (lambda (col)
           (or (eq col #$Thing)
               (ignore-errors (quiet-has-type? term col *mt*))))
         (ignore-errors (pred-values-in-relevant-mts relation #$argsIsa *mt*))))

(defun clyc-admitted-argument? (term argnum relation)
  "[Clyc] NEW. T when TERM is admitted as argument ARGNUM of RELATION, as the
server's #$admittedArgument has it. Also used for each argument of a
sentence of a variable-arity relation by #$admittedSentence."
  (progn
    (and (and (integerp argnum)
               (fort-p relation)
               ;; [Clyc] and a relation: the server admits nothing as an
               ;; argument of #$Cat or #$BaseKB (answers test modjoin2)
               (ignore-errors (relation? relation))
               ;; [Clyc] no place beyond the relation's #$arityMax (argfam;
               ;; for a fixed #$arity this is an ASSUMPTION)
               (let ((most (or (ignore-errors (arity relation))
                               (ignore-errors (arity-max relation)))))
                 (or (not (integerp most)) (<= argnum most)))
               ;; [Clyc] strict, as on the server: the term must be known
               ;; to have the type. An assert is checked leniently, so a
               ;; sentence can be asserted whose arguments are not admitted.
               ;; [Clyc] The entry format of the place is not part of
               ;; the question: it is about a whole sentence beside the
               ;; stored ones, and with one argument alone the check
               ;; refused any value for a single-entry place. The server
               ;; admits 5 as the second argument of #$integerRange
               ;; (probed for steps test samprule).
               ;; [Clyc] 2026-12-29 (answers tests binarg1-3): a sentence
               ;; as the argument is not itself checked here (the server
               ;; admits (#$isa #$Dog #$Collection) as an argument of
               ;; #$abductiveExpansion with every microtheory in view,
               ;; where that sentence is ill formed and the whole sentence
               ;; with it is refused), so the check of DEFN-FUNCTIONS is
               ;; switched off by its depth.
               ;; [Clyc] 2027-01-02 (forms test admcol, 620 checks on the
               ;; constrained places of the variable-arity relations): for
               ;; a relation of variable arity the server does not ask that
               ;; the term is known to have the type, only that it may have
               ;; it (the check of an assert, below): it admits
               ;; #$BillClinton as the first argument of
               ;; #$marksBoundariesOfRegion (a #$MilitaryAgent), and so
               ;; concludes (#$isa TERM #$Path-Spatial) from the rule with
               ;; #$arg5Isa and #$admittedArgument. And it admits nothing
               ;; at a place past the sixth of such a relation.
               ;; A place before the first one an #$argAndRestIsa names
               ;; is checked as for a fixed arity (ARG-ISA-PRED makes the
               ;; same three-way choice): #$BillClinton is not admitted as
               ;; the first argument of #$doOutputFunctionArgs, a
               ;; #$ComputerProgrammer, whose #$argAndRestIsa starts at 3.
               ;; No place past the sixth, whatever the relation (forms
               ;; test admcol2: 168 checks at places 7 and up of relations
               ;; with a fixed arity of 7 to 9, none admitted).
               (<= argnum 6)
               ;; A number or a string is no kind of a collection (varadm:
               ;; the place of a variable-arity relation with #$arg1Genl).
               (or (not (clyc-variable-arity-relation? relation))
                   (fort-p term)
                   (consp term)
                   (every (lambda (col) (eq col #$Thing))
                          (clyc-place-genl-collections relation argnum)))
               ;; A number or a string gets the full check at any place
               ;; (steps test varadm: 5 and "s" are admitted nowhere a
               ;; collection of the scenario is asked for).
               (if (and (clyc-variable-arity-relation? relation)
                        (fort-p term)
                        (let ((rest-from (ignore-errors (arg-and-rest-isa-min-argnum relation *mt*))))
                          (not (and (integerp rest-from) (< argnum rest-from)))))
                   ;; Its #$argsIsa collections are asked for in full,
                   ;; though (the server does not admit a power plant as
                   ;; an argument of #$defaultReformulatorModePrecedence,
                   ;; whose arguments are each a #$ReformulatorMode).
                   ;; So are the collections it must be a kind of (forms
                   ;; test admcol4: #$Dog is not admitted as the first
                   ;; argument of #$VintageFn).
                   (and (clyc-args-isa-admit? relation term)
                        (every (lambda (col)
                                 (or (eq col #$Thing)
                                     (ignore-errors (genl? term col *mt*))))
                               (clyc-place-genl-collections relation argnum)))
                   ;; [Clyc] 2027-01-02 (forms test admcol5): a relation
                   ;; of fixed arity that has #$argsIsa (four in the KB).
                   ;; ARG-ISA-PRED gives #$argNIsa for it, so its #$argsIsa
                   ;; collection is not asked for in full either: the
                   ;; server admits #$DogLitterX as an argument of
                   ;; #$NLSimpleBinaryConjunctionFn (a
                   ;; #$SententialConstituent), not #$BillClinton, whose
                   ;; types are disjoint with it.
                   (if (and (fort-p term)
                            (ignore-errors (some-args-isa-assertion-somewhere? relation)))
                       (and (every (lambda (col)
                                     (or (eq col #$Thing)
                                         (ignore-errors (quiet-has-type? term col *mt*))))
                                   (clyc-place-isa-collections relation argnum))
                            (every (lambda (col)
                                     (or (eq col #$Thing)
                                         (ignore-errors (genl? term col *mt*))))
                                   (clyc-place-genl-collections relation argnum)))
                       (and
                        ;; [Clyc] 2027-01-02 (forms test nartarg): a
                        ;; reified function term must be a kind of each
                        ;; collection the place asks a kind of. The check
                        ;; below let (#$TerritoryFn #$France), an individual,
                        ;; pass as the second argument of
                        ;; #$prescriptionSpecifiesAdministrationRouteType
                        ;; (#$arg2Genl #$AdministeringADrug); the server
                        ;; does not admit it. Through the KB's rule from
                        ;; #$arg2Genl and #$admittedArgument to #$genls that
                        ;; gave 70 false #$broaderTerm answers.
                        (let ((nart (cond ((nart-p term) term)
                                          ((consp term) (ignore-errors (find-nart term))))))
                          (or (null nart)
                              (every (lambda (col)
                                       (or (eq col #$Thing)
                                           (ignore-errors (genl? nart col *mt*))))
                                     (clyc-place-genl-collections relation argnum))))
                        (ignore-errors (let ((*wff-mode* :strict)
                                             (*at-check-arg-format?* nil)
                                             (*clyc-defn-wff-depth* 99))
                                         (relation-arg-ok? relation term argnum *mt*))))))
               ;; And the argument must pass the check an assert makes:
               ;; the strict one alone admitted an instance of the type
               ;; that also has a type disjoint with it (#$QueensGuard as
               ;; the second argument of #$allAssignedMilitaryOrg), which
               ;; the server does not.
               (or (not (fort-p term))
                   (ignore-errors (let ((*at-check-arg-format?* nil)
                                        (*clyc-defn-wff-depth* 99))
                                    (relation-arg-ok? relation term argnum *mt*)))))
         t)))

(defun removal-admitted-argument-check-expand (asent &optional sense)
  (declare (ignore sense))
  (destructuring-bind (term argnum relation) (formula-args asent)
    (when (clyc-admitted-argument? term argnum relation)
      (removal-add-node (make-hl-support :opaque asent))))
  nil)

;;; Negation by a closed world. The module :REMOVAL-COMPLETELY-DECIDABLE-NEG
;;; is named by the #$isa module file and was not shipped. NEW, from what the
;;; server does: (#$not (P a b)) is true when the KB says that everything
;;; true of P is known (#$completeExtentAsserted, #$completeExtentEnumerable
;;; or #$completeExtentDecidable of P, or for #$isa that the collection is a
;;; #$completelyEnumerableCollection or #$completelyDecidableCollection) and
;;; (P a b) cannot be found without rules. Only a sentence with nothing
;;; open: with a variable the server gives no answers either.

(defun removal-completely-decidable-neg-gaf (asent)
  "A gaf that says ASENT's truth can be decided by looking, or NIL."
  (let* ((mt (inference-relevant-mt))
         (gafs (append (ignore-errors (inference-completely-asserted-asent-gafs asent mt))
                       (ignore-errors (inference-completely-decidable-asent-gafs asent mt))
                       (ignore-errors (inference-completely-enumerable-asent-gafs asent mt)))))
    ;; [Clyc] #$completeExtentDecidable and the per-argument declarations
    ;; count for an ordinary predicate only: the KB has
    ;; (#$completeExtentDecidable #$conceptuallyRelated) and
    ;; (#$completeExtentEnumerableForArg ... 1) for it, #$isa and
    ;; #$termOfUnit, and the server denies nothing on their account
    ;; (answers-test.sh negs). Until the stripped calls behind these
    ;; declarations were filled in they had no effect here at all.
    (find-if (lambda (gaf)
               (and (assertion-p gaf)
                    (not (and (hl-predicate-p (atomic-sentence-predicate asent))
                              (member (gaf-predicate gaf)
                                      (list #$completeExtentDecidable
                                            #$completeExtentEnumerableForArg
                                            #$completeExtentEnumerableForValueInArg
                                            #$completeExtentDecidableForValueInArg))))))
             gafs)))

;; Not for a literal with a sentence among its arguments: #$knownSentence is
;; #$completeExtentDecidable in the KB, yet the server does not answer
;; (#$not (#$knownSentence (#$isa #$PlanetMars #$Dog))).
(defun removal-completely-decidable-neg-required (asent &optional sense)
  (declare (ignore sense))
  (and (fully-bound-p asent)
       (notany (lambda (arg)
                 (and (consp arg)
                      (not (and (fort-p (car arg))
                                (ignore-errors (function? (car arg)))))))
               (atomic-sentence-args asent))
       ;; [Clyc] 2027-01-02 (forms test widecnt): not for the term that
       ;; stands in for the variable of a #$forAll. It is not among the
       ;; listed instances of a #$completelyEnumerableCollection, and so
       ;; (#$forAll ?Y (#$or (#$isa ?Y K) (#$not (#$isa ?Y C)))) came out
       ;; true for any K; the server does not prove it. Through a KB rule
       ;; with such a condition that proved (#$broaderTerm #$Individual
       ;; <any term>).
       (notany #'clyc-hypothetical-stand-in? (atomic-sentence-args asent))
       (removal-completely-decidable-neg-gaf asent)
       t))

(defun removal-completely-decidable-neg-expand (asent &optional sense)
  (declare (ignore sense))
  (let ((gaf (removal-completely-decidable-neg-gaf asent)))
    (when (and gaf
               (null (removal-recursive-ask asent *mt*)))
      (removal-add-node (make-hl-support :opaque (list #$not asent))
                        nil
                        (and (assertion-p gaf) (list gaf)))))
  nil)

(toplevel
  (inference-removal-module :removal-completely-decidable-neg
    (list :sense :neg
          :required-pattern (cons :fort :fully-bound)
          :required 'removal-completely-decidable-neg-required
          :cost-expression '*clyc-core-module-cost*
          :completeness :complete
          :expand 'removal-completely-decidable-neg-expand
          :documentation "(#$not (<predicate> . <fully bound>)), when the KB says the predicate's
extent, or for #$isa the collection, is completely known, and the sentence is not found"
          :example "(#$not (#$elInverse #$isa #$genls))")))

;; #$isa uses its own modules only; the #$isa file asks for this one by name
;; before it exists, so the request is made again here.
(toplevel
  (inference-removal-module-use-generic #$isa :removal-completely-decidable-neg))

;;; [Clyc] NEW 2027-01-02 (forms test nbfcnt): (#$not (#$negationPreds P Q))
;;; is true when one of the two is the other or lies below it: what holds of
;;; the lower holds of the upper, so neither can deny the other. The server
;;; gives it with a :NEGATIONPREDS support for #$superTaxons with #$genls
;;; both ways round, #$innerLayerOf with #$layerOf both ways and #$superTaxons
;;; with itself, and not for siblings (#$innerLayerOf, #$outerLayerOf), for
;;; predicates joined by an inverse link, or for unrelated ones. It gives
;;; nothing of the kind for #$negationInverse.
(defun removal-not-negationpreds-genlpreds-expand (asent &optional sense)
  (declare (ignore sense))
  (let ((pred1 (atomic-sentence-arg1 asent))
        (pred2 (atomic-sentence-arg2 asent)))
    (when (and (fort-p pred1) (fort-p pred2)
               (ignore-errors (predicate? pred1))
               (ignore-errors (predicate? pred2))
               (or (eq pred1 pred2)
                   (ignore-errors (genl-predicate? pred1 pred2))
                   (ignore-errors (genl-predicate? pred2 pred1))))
      (removal-add-node (make-hl-support :negationpreds (list #$not asent)))))
  nil)

(toplevel
  (inference-removal-module :removal-not-negationpreds-genlpreds
    (list :sense :neg
          :predicate #$negationPreds
          :required-pattern (list #$negationPreds :fort :fort)
          :cost-expression '*clyc-core-module-cost*
          :expand 'removal-not-negationpreds-genlpreds-expand
          :documentation "(#$not (#$negationPreds <predicate> <predicate>)), when one of the two
is the other or a spec-pred of it"
          :example "(#$not (#$negationPreds #$superTaxons #$genls))")))

;;; [Clyc] NEW 2027-01-02 (forms test negcnt): negation by failure, the query
;;; property :NEGATION-BY-FAILURE?. The modules the original lists in
;;; *MODULES-REQUIRE-NEGATION-BY-FAILURE* were not shipped. From what the
;;; server does: with the property on, (#$not (P a b)) for one of the
;;; hierarchy predicates below is true when (P a b) is not, with the support
;;; (:MINIMIZE (#$not (P a b))): (#$not (#$genlPreds #$innerLayerOf #$isa)),
;;; (#$not (#$genlMt #$BaseKB #$BiologyMt)), (#$not (#$quotedIsa
;;; #$LexicalSuffix #$TerrorismOntologyConstant)); and no answer for
;;; (#$not (#$genlPreds #$innerLayerOf #$layerOf)), which is a true link.
;;; Without the property none of them applies. Not #$negationInverse, though
;;; the original's list names a module for it: the server answered none of
;;; 41 such questions (forms test nbfcnt).
(defun removal-negation-by-failure-required (asent &optional sense)
  (declare (ignore sense))
  (and *negation-by-failure*
       (fully-bound-p asent)
       (every #'fort-p (atomic-sentence-args asent))
       (notany #'clyc-hypothetical-stand-in? (atomic-sentence-args asent))
       t))

(defun removal-negation-by-failure-expand (asent &optional sense)
  (declare (ignore sense))
  (when (and *negation-by-failure*
             (null (removal-recursive-ask asent *mt*)))
    (removal-add-node (make-hl-support :minimize (list #$not asent))))
  nil)

(toplevel
  (loop for (name predicate) in (list (list :removal-not-isa-collection-check #$isa)
                                      (list :removal-not-quoted-isa-collection-check #$quotedIsa)
                                      (list :removal-not-conceptually-related #$conceptuallyRelated)
                                      (list :removal-not-disjointwith-by-failure #$disjointWith)
                                      (list :removal-not-genlinverse-by-failure #$genlInverse)
                                      (list :removal-not-genlmt-check #$genlMt)
                                      (list :removal-not-genlpreds-by-failure #$genlPreds)
                                      (list :removal-not-superset-by-failure #$genls)
                                      (list :removal-not-negationpreds-check #$negationPreds))
        do (inference-removal-module name
             (list :sense :neg
                   :predicate predicate
                   :required-pattern (list predicate :fort :fort)
                   :required 'removal-negation-by-failure-required
                   :cost-expression '*clyc-core-module-cost*
                   :expand 'removal-negation-by-failure-expand
                   :documentation "(#$not (<predicate> <fort> <fort>)) with :NEGATION-BY-FAILURE? on:
true when the sentence itself is not"
                   :example "(#$not (#$genlMt #$BaseKB #$BiologyMt))"))))

;;; (#$backchainRequired P): what is true of P is to come from rules, not
;;; from looking. LarKC did not ship removal-modules-backchain-required. NEW,
;;; from what the server does: with the assertion, a literal of P gets no
;;; answers from lookup, the stored facts of P included, and only a rule
;;; step proves it. The module applies to such a literal, takes the place of
;;; every other removal module and adds nothing.

(defun removal-backchain-required-asent? (asent &optional sense)
  (declare (ignore sense))
  (let ((predicate (atomic-sentence-predicate asent)))
    (and (fort-p predicate)
         ;; 2026-12-28: not in forward inference. With (#$backchainRequired
         ;; p0) and the facts (p0 c) and (p0 g), a forward rule
         ;; (implies (p0 ?X) (isa ?X c0)) concludes for both on the server
         ;; (steps test tmj8).
         (not (within-forward-inference?))
         ;; [Clyc] not a literal that is the value of an evaluatable
         ;; function: #$ratioOfTo is #$backchainRequired, and the server
         ;; still answers (#$ratioOfTo 6 3 ?X) without a rule step
         (not (and (fboundp 'removal-function-value-required)
                   (funcall 'removal-function-value-required asent)))
         (or (ignore-errors (backchain-required? predicate nil))
             (and (eq predicate #$isa)
                  (fort-p (atomic-sentence-arg2 asent))
                  (or (ignore-errors (collection-isa-backchain-required? (atomic-sentence-arg2 asent)))
                      ;; 2026-12-29 (isabc): #$collectionBackchainRequired
                      ;; too; a stored (#$isa D C) is not found on the server
                      (ignore-errors (collection-backchain-required? (atomic-sentence-arg2 asent)))))
             (and (eq predicate #$genls)
                  (fort-p (atomic-sentence-arg2 asent))
                  (or (ignore-errors (collection-genls-backchain-required? (atomic-sentence-arg2 asent)))
                      (ignore-errors (collection-backchain-required? (atomic-sentence-arg2 asent))))))
         t)))

(defun removal-backchain-required-prune-expand (asent &optional sense)
  (declare (ignore asent sense))
  nil)

(toplevel
  (inference-removal-module :removal-backchain-required-prune
    (list :sense :pos
          :required-pattern (cons :fort :anything)
          :required 'removal-backchain-required-asent?
          :exclusive 'removal-backchain-required-asent?
          :supplants :all
          :cost-expression 0
          :completeness :grossly-incomplete
          :expand 'removal-backchain-required-prune-expand
          :documentation "(<predicate> . <anything>) where the predicate is #$backchainRequired:
no answers from lookup"
          :example "(#$backchainRequired #$resultIsa)"))
  (inference-removal-module-use-generic #$isa :removal-backchain-required-prune))

;;; Sets given by a condition: (#$TheSetOf ?X <sentence>). The expand
;;; functions of the #$elementOf modules for such a set, and of the negative
;;; check for a (#$TheSet ...), had no bodies. NEW: the sentence is asked as
;;; a query of its own and its answers for the variable are the elements.

(defun the-set-of-elements-by-query (set-expression mt)
  "The elements of (#$TheSetOf VAR SENTENCE): the values of VAR for which SENTENCE holds in MT."
  ;; a (#$TheCollectionOf ...) term gets a NART
  (when (nart-p set-expression)
    (setf set-expression (nart-el-formula set-expression)))
  (when (and (consp set-expression)
             (= 3 (length set-expression))
             (member (first set-expression) (list #$TheSetOf #$TheCollectionOf))
             (< *removal-recursive-ask-depth* 4))
    (let* ((*removal-recursive-ask-depth* (1+ *removal-recursive-ask-depth*))
           (variable (second set-expression))
           (el-variable (if (el-var? variable)
                            variable
                            (intern "?THE-SET-OF-ELEMENT" :clyc)))
           (sentence (if (el-var? variable)
                         (third set-expression)
                         (subst el-variable variable (third set-expression))))
           (answers (ignore-errors (new-cyc-query sentence mt nil))))
      (remove-duplicates (loop for answer in answers
                               for pair = (assoc el-variable answer)
                               when pair collect (cdr pair))
                         :test #'equal))))

;; [Clyc] The element of the question and an answer of the set's sentence may
;; be the same function term once as a NART and once as its formula:
;; (#$elementOf (#$JuvenileFn #$Dog) (#$TheSetOf ?X (#$genls ?X #$Dog))) was
;; not found.
(defun same-term-modulo-narts? (a b)
  (or (equal a b)
      (equal (nart-expand a) (nart-expand b))))

;; [Clyc] 2027-01-02 (forms test setcnt): a given element is in the set when
;; the set's sentence holds of it, whether or not the open sentence lists
;; it. (#$arg4Genl #$executiveInOrgOfTypeSince ?Y) lists #$Organization
;; only, and the sentence is true of #$Agent-Generic above it; the server
;; affirms (#$elementOf #$Agent-Generic (#$TheSetOf ?Y (#$arg4Genl
;; #$executiveInOrgOfTypeSince ?Y))).
(defun the-set-of-member-by-query? (element set-expression mt)
  (when (nart-p set-expression)
    (setf set-expression (nart-el-formula set-expression)))
  (or (member element (the-set-of-elements-by-query set-expression mt)
              :test #'same-term-modulo-narts?)
      (and (consp set-expression)
           (= 3 (length set-expression))
           (member (first set-expression) (list #$TheSetOf #$TheCollectionOf))
           (< *removal-recursive-ask-depth* 4)
           (let ((*removal-recursive-ask-depth* (1+ *removal-recursive-ask-depth*)))
             (and (ignore-errors
                   (new-cyc-query (subst element (second set-expression) (third set-expression)
                                         :test #'equal)
                                  mt nil))
                  t)))))

(defun removal-elementof-thesetof-check-expand (asent &optional sense)
  (declare (ignore sense))
  (when (the-set-of-member-by-query? (atomic-sentence-arg1 asent) (atomic-sentence-arg2 asent) *mt*)
    (removal-add-node (make-hl-support :opaque asent)))
  nil)

(defun removal-not-elementof-thesetof-check-expand (asent &optional sense)
  (declare (ignore sense))
  (unless (the-set-of-member-by-query? (atomic-sentence-arg1 asent) (atomic-sentence-arg2 asent) *mt*)
    (removal-add-node (make-hl-support :opaque (list #$not asent))))
  nil)

(defun removal-elementof-thesetof-unify-cost (asent &optional sense)
  (declare (ignore asent sense))
  *expensive-hl-module-check-cost*)

(defun removal-elementof-thesetof-unify-expand (asent &optional sense)
  (declare (ignore sense))
  (removal-unify-and-add asent
                         (the-set-of-elements-by-query (atomic-sentence-arg2 asent) *mt*)
                         1 :opaque)
  nil)

;; [Clyc] The same for a collection given by a condition,
;; (#$isa X (#$TheCollectionOf ?Y <sentence>)); the modules are declared in
;; removal-modules-isa.lisp and had no expand functions.
(defun removal-isa-thecollectionof-check-expand (asent &optional sense)
  (declare (ignore sense))
  (when (the-set-of-member-by-query? (atomic-sentence-arg1 asent) (formula-arg asent 2) *mt*)
    (removal-add-node (make-hl-support :opaque asent)))
  nil)

(defun removal-not-isa-thecollectionof-check-expand (asent &optional sense)
  (declare (ignore sense))
  (unless (member (atomic-sentence-arg1 asent)
                  (the-set-of-elements-by-query (formula-arg asent 2) *mt*)
                  :test #'equal)
    (removal-add-node (make-hl-support :opaque (list #$not asent))))
  nil)

(defun removal-isa-thecollectionof-unify-cost (asent &optional sense)
  (declare (ignore asent sense))
  *expensive-hl-module-check-cost*)

(defun removal-isa-thecollectionof-unify-expand (asent &optional sense)
  (declare (ignore sense))
  (removal-unify-and-add asent
                         (the-set-of-elements-by-query (formula-arg asent 2) *mt*)
                         1 :opaque)
  nil)

;; (#$not (#$elementOf X (#$TheSet ...))): X is none of the listed things.
(defun removal-not-elementof-check-expand (asent &optional sense)
  (declare (ignore sense))
  (unless (member (atomic-sentence-arg1 asent)
                  (formula-args (atomic-sentence-arg2 asent))
                  :test #'equal)
    (removal-add-node (make-hl-support :opaque (list #$not asent))))
  nil)

;;; Two intervals of time compared. NEW, from the server's answers
;;; (answers-test.sh timepreds, timepreds2): when both arguments are intervals
;;; whose place on the calendar is known (TIME-INTERVAL-BOUNDS in
;;; date-defns-clyc.lisp) the relation is worked out, and so is its negation.
;;; An open argument gets no answers, as on the server. S1 E1 and S2 E2 are
;;; the first second of each interval and the first second after it.

(defun time-interval-relations ()
  (list (cons #$temporallySubsumes (lambda (s1 e1 s2 e2) (and (<= s1 s2) (<= e2 e1))))
        (cons #$startsAfterEndingOf (lambda (s1 e1 s2 e2) (declare (ignore e1 s2)) (>= s1 e2)))
        (cons #$endsAfterEndingOf (lambda (s1 e1 s2 e2) (declare (ignore s1 s2)) (> e1 e2)))
        (cons #$startsAfterStartingOf (lambda (s1 e1 s2 e2) (declare (ignore e1 e2)) (> s1 s2)))
        (cons #$endsAfterStartingOf (lambda (s1 e1 s2 e2) (declare (ignore s1 e2)) (> e1 s2)))
        (cons #$startsDuring (lambda (s1 e1 s2 e2) (declare (ignore e1)) (< s2 s1 e2)))
        (cons #$endsDuring (lambda (s1 e1 s2 e2) (declare (ignore s1)) (< s2 e1 e2)))
        (cons #$temporallyIntersects (lambda (s1 e1 s2 e2) (and (< s1 e2) (< s2 e1))))
        (cons #$temporalBoundsIntersect (lambda (s1 e1 s2 e2) (and (< s1 e2) (< s2 e1))))
        (cons #$temporallyDisjoint (lambda (s1 e1 s2 e2) (not (and (< s1 e2) (< s2 e1)))))
        (cons #$temporalBoundsContain (lambda (s1 e1 s2 e2) (and (< s1 s2) (< e2 e1))))
        (cons #$temporalBoundsIdentical (lambda (s1 e1 s2 e2) (and (= s1 s2) (= e1 e2))))
        (cons #$cotemporal (lambda (s1 e1 s2 e2) (and (= s1 s2) (= e1 e2))))
        (cons #$contiguousAfter (lambda (s1 e1 s2 e2) (declare (ignore e1 s2)) (= s1 e2)))
        (cons #$temporallyCoterminal (lambda (s1 e1 s2 e2) (declare (ignore s1 s2)) (= e1 e2)))
        (cons #$temporallyCooriginating (lambda (s1 e1 s2 e2) (declare (ignore e1 e2)) (= s1 s2)))
        (cons #$temporallyFinishedBy (lambda (s1 e1 s2 e2) (and (= e1 e2) (< s1 s2))))
        (cons #$temporallyStartedBy (lambda (s1 e1 s2 e2) (and (= s1 s2) (< e2 e1))))
        (cons #$startingDate (lambda (s1 e1 s2 e2) (declare (ignore e1)) (and (<= s2 s1) (< s1 e2))))
        (cons #$endingDate (lambda (s1 e1 s2 e2) (declare (ignore s1)) (and (< s2 e1) (<= e1 e2))))
        (cons #$overlapsStart (lambda (s1 e1 s2 e2) (and (< s1 s2) (< s2 e1) (< e1 e2))))))

(defvar *time-interval-relation-table* nil)

(defun time-interval-relation-holds (asent)
  "T or NIL as the relation of ASENT holds of its two intervals, and a second
value T when that could be worked out."
  (unless *time-interval-relation-table*
    (setf *time-interval-relation-table* (time-interval-relations)))
  (let ((test (cdr (assoc (atomic-sentence-predicate asent) *time-interval-relation-table*))))
    (when (and test (= 2 (length (atomic-sentence-args asent))))
      (multiple-value-bind (s1 e1) (ignore-errors (time-interval-bounds (atomic-sentence-arg1 asent)))
        (multiple-value-bind (s2 e2) (ignore-errors (time-interval-bounds (atomic-sentence-arg2 asent)))
          (if (and s1 e1 s2 e2)
              (values (and (funcall test s1 e1 s2 e2) t) t)
              (values nil nil)))))))

;; [Clyc] With an argument open the comparison is not to be tried in a
;; conjunction: its lookup finds nothing, costs nothing, and so was chosen
;; first whenever every other literal was dispreferred too, and the
;; conjunction came out empty:
;;   (#$and (#$startingDate ?A ?S) (#$endingDate ?B ?E)
;;          (#$startsAfterEndingOf ?S ?E))
;; gave nothing, also one level down, with ?S bound and ?E still open
;; (steps-test.sh timescen; the server gives nothing either).
(defun time-interval-relation-delay-preference (asent bindable-vars strategic-context)
  (declare (ignore asent bindable-vars strategic-context))
  :disallowed)

(defun removal-time-interval-relation-required (asent &optional sense)
  (declare (ignore sense))
  (and (fully-bound-p asent)
       (nth-value 1 (time-interval-relation-holds asent))))

(defun removal-time-interval-relation-pos-expand (asent &optional sense)
  (declare (ignore sense))
  (multiple-value-bind (holds? known?) (time-interval-relation-holds asent)
    (when (and known? holds?)
      (removal-add-node (make-hl-support :opaque asent))))
  nil)

(defun removal-time-interval-relation-neg-expand (asent &optional sense)
  (declare (ignore sense))
  (multiple-value-bind (holds? known?) (time-interval-relation-holds asent)
    (when (and known? (not holds?))
      (removal-add-node (make-hl-support :opaque (list #$not asent)))))
  nil)

(toplevel
  (dolist (pair (time-interval-relations))
    (let ((predicate (car pair)))
      (inference-removal-module
       (intern (format nil "REMOVAL-TIME-INTERVAL-~a-POS" (string-upcase (constant-name predicate))) :keyword)
       (list :sense :pos :predicate predicate
             :required-pattern (list predicate :fully-bound :fully-bound)
             :required 'removal-time-interval-relation-required
             :cost-expression '*clyc-core-module-cost*
             :completeness :complete
             :expand 'removal-time-interval-relation-pos-expand
             :documentation "(<time relation> <interval> <interval>), by the calendar"
             :example "(#$temporallySubsumes (#$YearFn 2004) (#$MonthFn #$March (#$YearFn 2004)))"))
      (inference-removal-module
       (intern (format nil "REMOVAL-TIME-INTERVAL-~a-NEG" (string-upcase (constant-name predicate))) :keyword)
       (list :sense :neg :predicate predicate
             :required-pattern (list predicate :fully-bound :fully-bound)
             :required 'removal-time-interval-relation-required
             :cost-expression '*clyc-core-module-cost*
             :completeness :complete
             :expand 'removal-time-interval-relation-neg-expand
             :documentation "(#$not (<time relation> <interval> <interval>)), by the calendar"
             :example "(#$not (#$temporallySubsumes (#$MonthFn #$March (#$YearFn 2004)) (#$YearFn 2004)))"))
      ;; With an argument open there is nothing to work out, so in a
      ;; conjunction the literal should wait for another to bind it. Without
      ;; this the planner tried it first whenever the other literal looked
      ;; dearer, found nothing by lookup and gave up on the conjunction.
      ;; [Clyc] Not for #$startingDate and #$endingDate: they are stored
      ;; facts of events first of all, and an open one is how a join begins.
      (unless (member predicate (list #$startingDate #$endingDate))
       (inference-preference-module
       (intern (format nil "TIME-INTERVAL-~a-DELAY-POS" (string-upcase (constant-name predicate))) :keyword)
       (list :sense :pos :predicate predicate
             :required-pattern (list :or
                                     (list predicate :not-fully-bound :anything)
                                     (list predicate :anything :not-fully-bound))
             :preference 'time-interval-relation-delay-preference))))))

;;; Sentence-valued predicates. The sentence argument is asked as a query of
;;; its own. Only an atomic sentence is handled, through REMOVAL-ASK.

;; [Clyc] 2027-01-01 (steps test clinscen). The server asks the sentence of
;; an #$unknownSentence (and its fellows) as a question of its own, and a
;; question is canonicalized: a closed term of a reifiable function in it
;; becomes a NART. With (#$implies (#$and (S ?D ?X) (#$unknownSentence
;; (#$thereExists ?Z (S ?Z ?D)))) (C ?D)) and ?D bound to (HeadFn W1) by
;; another rule, (HeadFn W1) is a term of the server's KB after the question
;; (C ?D) and an instance of the function's #$resultIsa from then on; here
;; it stayed a bare function term and later questions had fewer answers.
;; [Clyc] 2027-01-01 (steps test clinprops). With
;; :allow-hl-predicate-transformation? t a rule of the KB about #$resultIsa
;; binds a variable to a function term with no arguments, (HeadFn) for a
;; unary HeadFn. The server's (#$unknownSentence (#$thereExists ?P (treats
;; (HeadFn) ?P))) does not come out true of it (one answer fewer than here)
;; and it makes no term; here the term was made a NART and counted. A
;; sentence with a function term of the wrong number of arguments is no
;; question: nothing is reified and the literal is not answered.
(defun clyc-ill-formed-function-term? (object)
  "Whether OBJECT holds a term of a function with the wrong number of arguments."
  (and (consp object)
       (listp (cdr (last object)))
       (or (and (fort-p (car object))
                (ignore-errors (function? (car object)))
                (let ((arity (ignore-errors (arity (car object)))))
                  (and (integerp arity) (/= arity (length (cdr object))))))
           (some #'clyc-ill-formed-function-term? (cdr object)))))

;; [Clyc] 2027-01-01 (random scenarios zz34 and zz44, probe xg). A rule
;; (#$implies (#$and (P ?X) (#$unknownSentence (#$thereExists ?Y (Q ?X ?Y))))
;; (R ?X)) reached with ?X a function term gives two closed literals, parts
;; of a split. When (P (F A)) has no proof the server makes no term for (F A)
;; (it does when (P (F A)) is proved), whichever literal the rule names
;; first: the second part of a split is not looked at while the first has
;; nothing. Clyc worked both parts and made the term. Now a term is made
;; only when every other part of the split already has a proof; otherwise
;; the sentence is asked with the function term as it stands. (Where the
;; other part is proved later, by a rule, the server has a term and Clyc has
;; none: the split's parts are not worked in turn here.)
(defvar *clyc-recursive-ask-keeps-terms?* nil)

(defun clyc-split-sibling-without-proof? (problem)
  "Whether PROBLEM is a part of a split another part of which has no proof yet."
  (and problem
       (ignore-errors
        (do-problem-dependent-links (link problem)
          (when (split-link-p link)
            (dolist (mapped (problem-link-supporting-mapped-problems link))
              (let ((sibling (mapped-problem-problem mapped)))
                (when (and (not (eq sibling problem))
                           (not (problem-has-some-proof? sibling)))
                  (return-from clyc-split-sibling-without-proof? t))))))
        nil)))

(defun clyc-reify-for-recursive-ask (sentence mt)
  (or (ignore-errors
       (let ((functions (literal-terms-to-reify sentence mt)))
         (if functions
             (first (reify-functions-in (list sentence) functions))
             sentence)))
      sentence))

(defun removal-recursive-ask (sentence mt)
  "A list of (BINDINGS SUPPORTS) for the atomic SENTENCE asked in MT. A
sentence of the form (#$thereExists VAR SENTENCE) is asked as its body, any
answer for which shows that something exists; the quantified variables are
replaced by variables of the inference for the asking and their bindings are
left out of the result."
  (let ((quantified nil))
    (loop while (and (el-formula-p sentence)
                     (eq (formula-arg0 sentence) #$thereExists)
                     (= 3 (length sentence)))
          do (push (second sentence) quantified)
             (setf sentence (third sentence)))
    (when (removal-recursive-ask-compound? sentence)
      (return-from removal-recursive-ask
        (removal-recursive-ask-compound
         (let ((whole sentence))
           (dolist (variable quantified whole)
             (setf whole (list #$thereExists variable whole))))
         mt)))
    (when (and (el-formula-p sentence)
               (fort-p (formula-arg0 sentence))
               (predicate? (formula-arg0 sentence)))
      (let* ((fresh (loop for variable in quantified
                          for id from 90
                          collect (cons variable (find-variable-by-id id))))
             ;; only a quantified sentence: a plain closed literal is
             ;; looked up as it is on the server, which makes no term for
             ;; (#$unknownSentence (P (F A))) (steps test skprops), and does
             ;; for (#$unknownSentence (#$thereExists ?Y (P (F A) ?Y)))
             ;; (clinscen, skscen)
             (sentence (if (and quantified (not *clyc-recursive-ask-keeps-terms?*))
                           (clyc-reify-for-recursive-ask (sublis fresh sentence) mt)
                           (sublis fresh sentence)))
             (fresh-variables (mapcar #'cdr fresh)))
        (mapcar (lambda (result)
                  (destructuring-bind (v-bindings supports) result
                    (list (remove-if (lambda (binding) (member (car binding) fresh-variables))
                                     v-bindings)
                          supports)))
                ;; [Clyc] 2026-12-30 (forms test qprops3): asked apart from
                ;; the inference around it, so nothing is abduced here when
                ;; that one allows abduction. (#$unknownSentence (P B B)) was
                ;; false with :abduction-allowed? t, (P B B) being assumed.
                (let ((*currently-active-problem* nil)
                      (*currently-executing-tactic* nil))
                  (ignore-errors (removal-ask sentence mt))))))))

;; [Clyc] A sentence that is not atomic (#$and, #$or, #$not, #$implies, a
;; quantifier) is asked as a whole query of its own. The variables of the
;; outer inference in it are given EL names for the asking and the answers
;; are turned back. The support is the sentence itself, since the inner
;; proofs belong to another problem store.
(defun removal-recursive-ask-compound? (sentence)
  (and (el-formula-p sentence)
       (let ((operator (formula-arg0 sentence)))
         (or (member operator (list #$and #$or #$not #$implies #$equiv #$xor
                                    #$forAll #$thereExists #$thereExistExactly
                                    #$thereExistAtLeast #$thereExistAtMost))))))

(defvar *removal-recursive-ask-depth* 0)

(defun removal-recursive-ask-compound (sentence mt)
  (when (< *removal-recursive-ask-depth* 4)
    (let* ((*removal-recursive-ask-depth* (1+ *removal-recursive-ask-depth*))
           (hl-variables (remove-duplicates (tree-gather sentence #'variable-p)))
           (names (loop for variable in hl-variables
                        for id from 0
                        collect (cons variable
                                      (intern (format nil "?RECURSIVE-ASK-~d" id) :clyc))))
           (el-sentence (sublis names sentence))
           (answers (ignore-errors (new-cyc-query el-sentence mt nil))))
      (mapcar (lambda (answer)
                (let ((v-bindings (loop for (el-variable . value) in answer
                                        for pair = (rassoc el-variable names)
                                        when pair collect (cons (car pair) value))))
                  (list v-bindings
                        (list (make-hl-support :opaque
                                               (subst-bindings v-bindings sentence)
                                               mt)))))
              answers))))

(defun removal-known-sentence-expand (asent &optional sense)
  (declare (ignore sense))
  ;; 2026-12-29: one (:query <sentence>) support, as the server gives for a
  ;; #$knownSentence literal (forms test sentsup); see
  ;; REMOVAL-TRUE-SENTENCE-EXPAND.
  (dolist (result (removal-recursive-ask (atomic-sentence-arg1 asent) *mt*))
    (destructuring-bind (v-bindings supports) result
      (declare (ignore supports))
      (removal-add-node (make-hl-support :query
                                         (subst-bindings v-bindings (atomic-sentence-arg1 asent)))
                        v-bindings)))
  nil)

(defun known-sentence-delay-preference (asent bindable-vars strategic-context)
  "[Clyc] An open #$knownSentence literal of a plain atomic sentence can be
answered (dispreferred, as before); one of a quantified or compound sentence
must wait until it is closed: taken first it found nothing and the
conjunction was given up, (#$and (#$isa ?X COL) (#$knownSentence
(#$thereExists ?Y (#$isa ?X ?Y)))) (forms test sentsup, 2026-12-29)."
  (declare (ignore strategic-context))
  ;; [Clyc] 2027-01-02 (forms test logcnt): when another literal can bind a
  ;; variable of the sentence, the literal waits for it. Asked open, the
  ;; sentence is listed, and a listing holds less than a closed question
  ;; proves: (#$and (#$arg3QuotedIsa #$scenarioReferent ?X) (#$knownSentence
  ;; (#$disjointWith ?X #$TruthValue))) has the answer #$SubLString on the
  ;; server and had none here, the eleven collections listed as disjoint
  ;; with #$TruthValue not holding it.
  (let ((sentence (atomic-sentence-arg1 asent)))
    (cond ((not (and (consp sentence)
                     (fort-p (car sentence))
                     (not (removal-recursive-ask-compound? sentence))))
           :disallowed)
          ;; (not :disallowed: two such literals would shut each other out)
          ((and (listp bindable-vars)
                (some (lambda (variable) (tree-find variable sentence))
                      bindable-vars))
           :grossly-dispreferred)
          (t :dispreferred))))

(defun removal-unknown-sentence-expand (asent &optional sense)
  (declare (ignore sense))
  ;; [Clyc] 2026-12-29: only of a sentence. (#$unknownSentence #$Dog),
  ;; (#$unknownSentence 5) are not answered by the server (answers test
  ;; posex); here they were true.
  (when (and (consp (atomic-sentence-arg1 asent))
             ;; 2027-01-01: not of a sentence that is no question
             (not (some #'clyc-ill-formed-function-term? (cdr (clyc-strip-there-exists (atomic-sentence-arg1 asent))))))
    (unless (let ((*clyc-recursive-ask-keeps-terms?*
                    (clyc-split-sibling-without-proof? (currently-active-problem))))
              (removal-recursive-ask (atomic-sentence-arg1 asent) *mt*))
      (removal-add-node (make-hl-support :opaque asent))))
  nil)

(defun clyc-strip-there-exists (sentence)
  (loop while (and (consp sentence) (eq (car sentence) #$thereExists) (= 3 (length sentence)))
        do (setf sentence (third sentence)))
  (if (consp sentence) sentence (list sentence)))

;; [Clyc] NEW, 2026-12-27. A #$trueSentence literal inside a larger question
;; (a rule keeps such a literal as it was asserted) is true when its sentence,
;; asked as a question of its own, has an answer. Alone it never came up,
;; because the canonicalizer takes the #$trueSentence off a whole question;
;; in (#$and (U ?X) (#$trueSentence (#$thereExists ?K (P ?X ?K)))) only the
;; lookup modules applied, which found nothing (steps test rkq2). The server
;; counts no instances for a bounded existential here either: its (#$and
;; (U ?X) (#$trueSentence (#$thereExistAtLeast 3 ?K (P ?X ?K)))) is true of
;; an ?X with one such ?K.
(defun removal-true-sentence-expand (asent &optional sense)
  (declare (ignore sense))
  ;; 2026-12-29: the support is (:query <sentence> <mt>), as the server has
  ;; it for such a literal (asked: (#$and (P ?X) (#$trueSentence
  ;; (#$thereExistAtMost 1 ?Y (R ?X ?Y)))) gives the fact of P and
  ;; (:QUERY (#$thereExistAtMost 1 ?Y (R A ?Y)) MT :TRUE-DEF)), where it was
  ;; an :opaque support of the literal beside those of the sentence. A :query
  ;; support can be justified again (HL-JUSTIFY-QUERY), so a forward
  ;; conclusion that rests on it goes when a fact the sentence was answered
  ;; from goes (steps test toq3).
  (dolist (result (removal-recursive-ask (atomic-sentence-arg1 asent) *mt*))
    (destructuring-bind (v-bindings supports) result
      (declare (ignore supports))
      (removal-add-node (make-hl-support :query
                                         (subst-bindings v-bindings (atomic-sentence-arg1 asent)))
                        v-bindings)))
  nil)

;; (#$ist <mt> <sentence>) inside a larger query. With the microtheory given
;; the sentence is asked there. With it open, the sentence is asked with every
;; microtheory in view and each answer is credited to the microtheory of its
;; support: an assertion's own, or for an #$isa or #$genls answer the most
;; general microtheories in which the path holds.
(defun removal-ist-support-mts (bound-sentence supports)
  (let ((support (first supports)))
    (cond ((assertion-p support)
           (list (assertion-mt support)))
          ((and (consp bound-sentence)
                (eq (formula-arg0 bound-sentence) #$isa))
           (inference-max-floor-mts-of-isa-paths (formula-arg1 bound-sentence)
                                                 (formula-arg2 bound-sentence)))
          ((and (consp bound-sentence)
                (eq (formula-arg0 bound-sentence) #$genls))
           (inference-max-floor-mts-of-genls-paths (formula-arg1 bound-sentence)
                                                   (formula-arg2 bound-sentence)))
          ;; [Clyc] A sentence answered by code, with no assertion among its
          ;; supports. Fitted to the server: for the other hierarchy
          ;; predicates the microtheory of the stored sentence, when it is
          ;; stored ((#$ist ?MT (#$genlPreds #$pseudonym #$nameString)) gives
          ;; #$GeneralLexiconMt); otherwise #$InferencePSC, as for
          ;; (#$ist ?MT (#$disjointWith #$Dog #$Cat)).
          ((and (consp bound-sentence) (fully-bound-p bound-sentence))
           ;; [Clyc] 2027-01-02 (codecnt): and #$resultIsa, whose :code
           ;; facts are answered with a :tva support: (#$ist ?MT
           ;; (#$resultIsa #$DBEntryFn #$Thing)) gives
           ;; #$UniversalVocabularyMt, where that fact is stored.
           (or (and (member (formula-arg0 bound-sentence)
                            (list #$genlMt #$genlPreds #$genlInverse #$quotedIsa #$disjointWith
                                  #$resultIsa))
                    (remove-duplicates
                     (mapcar #'assertion-mt
                             (remove-if-not (lambda (assertion)
                                              (equal (gaf-formula assertion) bound-sentence))
                                            (ignore-errors (asserted-gafs-matching bound-sentence t t))))))
               (list #$InferencePSC)))
          (t nil))))

;; [Clyc] A conjunction with the microtheory open: the microtheories each
;; conjunct is credited to are the candidates, and the answers are the most
;; general of them in which every conjunct holds. The server gives
;; #$SimpleAstronomyDataVocabularyMt for two planets asserted there.
(defun removal-ist-conjunction-mts (conjunction)
  (let ((conjuncts (formula-args conjunction))
        (candidates nil))
    (when (every (lambda (conjunct)
                   (and (el-formula-p conjunct) (fully-bound-p conjunct)))
                 conjuncts)
      (dolist (conjunct conjuncts)
        (dolist (result (removal-recursive-ask conjunct #$EverythingPSC))
          (dolist (mt (removal-ist-support-mts conjunct (second result)))
            (pushnew mt candidates :test #'equal))))
      (max-mts-where candidates
                     (lambda (mt)
                       (every (lambda (conjunct)
                                (removal-recursive-ask conjunct mt))
                              conjuncts))))))

;; [Clyc] 2026-12-29. The microtheory argument partly open, a microtheory at
;; a time with a variable in it (steps test isttime, asked of the server):
;; with the time given and the microtheory proper open,
;; (#$ist (#$MtSpace ?M (#$MtTimeDimFn (#$YearFn 2000))) (P ?X)), the answers
;; are what is seen from that time in the microtheory of each fact (also a
;; fact with no time, and one whose time with a granularity holds 2000);
;; with the time open and a granularity, a fact with no time answers as
;; #$Always-TimeInterval with #$TimePoint. Otherwise the argument is unified
;; with the fact's microtheory as before.
(defun removal-ist-mt-pattern-match (mt-arg mt)
  "Two values: the bindings that make MT-ARG name the microtheory MT of an
answer, and the microtheory so named; NIL when it does not."
  (let ((bindings (term-unify mt-arg mt t t)))
    (cond (bindings (values bindings mt))
          ((not (and (consp mt-arg) (proper-list-p mt-arg) (= 3 (length mt-arg))
                     (eq (first mt-arg) #$MtSpace)
                     (consp (third mt-arg)) (proper-list-p (third mt-arg))
                     (member (first (third mt-arg))
                             (list #$MtTimeDimFn #$MtTimeWithGranularityDimFn))))
           nil)
          (t
           (let ((monad-pattern (second mt-arg))
                 (dimension (third mt-arg)))
             (multiple-value-bind (monad time) (hlmt-parts mt)
               (cond ((and (fully-bound-p dimension) (not (fully-bound-p monad-pattern)))
                      (let ((monad-bindings (term-unify monad-pattern monad t t))
                            (named (list #$MtSpace monad dimension)))
                        (when (and monad-bindings
                                   (ignore-errors (relevant-time-qualified-mt? named mt)))
                          (values monad-bindings named))))
                     ((and (null time) (eq (first dimension) #$MtTimeWithGranularityDimFn))
                      (let* ((named (list #$MtSpace monad
                                          (list #$MtTimeWithGranularityDimFn
                                                #$Always-TimeInterval #$TimePoint)))
                             (named-bindings (term-unify mt-arg named t t)))
                        (when named-bindings
                          (values named-bindings named))))
                     (t nil))))))))

(defun removal-ist-expand (asent &optional sense)
  (declare (ignore sense))
  (let ((mt-arg (atomic-sentence-arg1 asent))
        (sentence (atomic-sentence-arg2 asent)))
    (if (hlmt-p mt-arg)
        (dolist (result (removal-recursive-ask sentence mt-arg))
          (destructuring-bind (v-bindings supports) result
            (removal-add-node (make-hl-support :opaque (subst-bindings v-bindings asent))
                              v-bindings supports)))
        ;; [Clyc] not for a negated sentence: the server names no
        ;; microtheory for (#$ist ?MT (#$not (P a b))) (steps-test.sh mtfam)
        (dolist (result (unless (and (consp sentence) (eq (formula-arg0 sentence) #$not))
                          (removal-recursive-ask sentence #$EverythingPSC)))
          (destructuring-bind (v-bindings supports) result
            (let ((bound-sentence (subst-bindings v-bindings sentence)))
              (dolist (mt (if (and (consp bound-sentence)
                                   (eq (formula-arg0 bound-sentence) #$and))
                              (removal-ist-conjunction-mts bound-sentence)
                              (removal-ist-support-mts bound-sentence supports)))
                (multiple-value-bind (mt-bindings mt) (removal-ist-mt-pattern-match mt-arg mt)
                  (when mt-bindings
                    ;; The (T . T) that stands for "true, nothing bound" must
                    ;; not ride along with a real binding: (#$ist ?M (P a))
                    ;; then failed with "Incomplete variable map" when rules
                    ;; were allowed (steps-test.sh liftscen).
                    (let ((all-bindings (or (remove-if (lambda (b) (eq (car b) t))
                                                       (append mt-bindings v-bindings))
                                            v-bindings)))
                      (removal-add-node
                       (make-hl-support :opaque (list #$ist mt bound-sentence))
                       all-bindings supports))))))))))
  nil)

;; (#$ist-Asserted MT SENTENCE): SENTENCE is asserted in MT itself, not merely
;; true there. The answers are the asserted GAFs that match.
;; [Clyc] The server answers the asserted-sentence predicates from the
;; microtheory of the question: a fact asserted in a more specific
;; microtheory is not an #$assertedSentence one level up (probe with two
;; new microtheories). Only #$ist-Asserted with the microtheory open looks
;; everywhere. Before, these looked in every microtheory.
(defun assertion-in-view-test ()
  "A function of an assertion: is its microtheory relevant where this was called?"
  (let ((mt *mt*) (function *relevant-mt-function*) (mts *relevant-mts*))
    (lambda (assertion)
      (let ((*mt* mt) (*relevant-mt-function* function) (*relevant-mts* mts))
        (ignore-errors
         (and (relevant-mt? (assertion-mt assertion))
              ;; [Clyc] nor one an (#$except ...) in view switches off
              ;; (exfam); with every microtheory in view none is
              (or (any-or-all-mts-are-relevant?)
                  (not (excepted-assertion? assertion)))))))))

;; [Clyc] For the hierarchy predicates (#$isa, #$genls, #$genlPreds and the
;; other SBHL ones) the server counts a stored link as asserted whatever
;; it rests on: (#$genls #$Dog #$CanisGenus) has only a deduction in the
;; dump and is an answer of #$ist-Asserted and #$assertedPredicateArg.
;; [Clyc] 2026-12-25: not only for those. The server answers
;; (#$ist-Asserted #$BaseKB (#$multiplicationUnits #$MonthsDuration (#$PerFn
;; #$Unity #$MonthsDuration) #$Unity)), a fact that stands by deductions
;; alone, and so does the ported #$assertedSentence module, which takes any
;; stored GAF: asserted here means stored as an assertion. Before, the open
;; question (#$ist-Asserted ?MT (#$multiplicationUnits ?X ?Y ?Z)) gave nothing
;; where the server gives 15 answers.
(defun counts-as-asserted? (assertion)
  (or (asserted-assertion? assertion)
      (and (gaf-assertion? assertion)
           (assertion-has-truth assertion :true))))

(defun asserted-gafs-matching (sentence &optional any-mt? strictly?)
  "The asserted GAFs that unify with the atomic SENTENCE, in the microtheories
in view, or in any when ANY-MT?.  With STRICTLY? only those with an asserted
argument (what (#$ist ?MT S) names on the server); otherwise a stored
hierarchy link counts too."
  (let* ((in-view? (assertion-in-view-test))
         (pred (formula-arg0 sentence))
         (argnum (position-if #'indexed-term-p (formula-args sentence)))
         (*mt* #$EverythingPSC)
         (*relevant-mt-function* #'relevant-mt-is-everything)
         (candidates (cond (argnum
                            (gather-gaf-arg-index (formula-arg sentence (1+ argnum)) (1+ argnum)
                                                  (and (fort-p pred) pred)))
                           ((fort-p pred) (gather-predicate-extent-index pred)))))
    (remove-if-not (lambda (assertion)
                     (and (if strictly?
                              (asserted-assertion? assertion)
                              (counts-as-asserted? assertion))
                          (or any-mt? (funcall in-view? assertion))
                          (term-unify sentence (gaf-formula assertion) t t)))
                   candidates)))

;; [Clyc] The forms of a stored GAF with the arguments at exchangeable places
;; exchanged: the server gives (#$ist-Asserted ?MT (#$commutativeInArgs ?P ?N
;; ?M)) both (1 2) and (2 1) for the one stored fact, and 15 answers for the 8
;; stored #$multiplicationUnits facts.
(defun clyc-commutative-forms (formula)
  (let ((forms (list formula)))
    (dolist (group (ignore-errors (commutative-argnums formula)))
      (when (<= 2 (length group) 4)
        (let ((next nil))
          (dolist (form forms)
            (dolist (perm (permute-list (mapcar (lambda (n) (nth n form)) group)))
              (let ((new (copy-list form)))
                (loop for n in group for term in perm do (setf (nth n new) term))
                (pushnew new next :test #'equal))))
          (setf forms (nreverse next)))))
    forms))

;; [Clyc] The cost is the size of the index the lookup will read. With the
;; flat cost of the other modules here the planner ran an open
;; (#$ist-Asserted ?MT (#$genls ?N ?X)) over all 202,719 #$genls facts before
;; the literal that binds ?N, and the conjunction gave nothing.
(defun clyc-sentence-lookup-cost (sentence)
  "The size of the index a lookup of the atomic SENTENCE would read."
  (if (or (not (el-formula-p sentence)) (fully-bound-p sentence))
      *clyc-core-module-cost*
      (let* ((pred (formula-arg0 sentence))
             (argnum (position-if #'indexed-term-p (formula-args sentence))))
        (or (ignore-errors
             (cond (argnum
                    (num-gaf-arg-index (formula-arg sentence (1+ argnum)) (1+ argnum)
                                       (and (fort-p pred) pred)))
                   ((fort-p pred) (num-predicate-extent-index pred))))
            *clyc-core-module-cost*))))

(defun removal-ist-asserted-cost (asent &optional sense)
  (declare (ignore sense))
  (clyc-sentence-lookup-cost (atomic-sentence-arg2 asent)))

;; [Clyc] The same for the other modules here that take a sentence and answer
;; it by a lookup or a question of their own: with the flat cost,
;; (#$and (#$resultGenlArg ?F 1) (#$knownSentence (#$arity ?F ?N))) ran the
;; second literal first over every #$arity fact and ran out of time (answers
;; test metajoin).
(defun removal-sentence-arg1-cost (asent &optional sense)
  (declare (ignore sense))
  (clyc-sentence-lookup-cost (atomic-sentence-arg1 asent)))

(defun removal-sentence-arg2-cost (asent &optional sense)
  (declare (ignore sense))
  (clyc-sentence-lookup-cost (atomic-sentence-arg2 asent)))

(defun removal-ist-asserted-expand (asent &optional sense)
  (declare (ignore sense))
  (let ((mt-arg (atomic-sentence-arg1 asent))
        (sentence (atomic-sentence-arg2 asent))
        (seen nil))
    (when (el-formula-p sentence)
      (dolist (permuted (clyc-commutative-forms sentence))
        (dolist (assertion (remove-if (lambda (assertion)
                                        ;; [Clyc] 2027-01-02 (metacnt): not
                                        ;; a fact of direction :code
                                        (eq :code (assertion-direction assertion)))
                                      (asserted-gafs-matching permuted t)))
          (let ((v-bindings (term-unify (list mt-arg permuted)
                                        (list (assertion-mt assertion) (gaf-formula assertion))
                                        t t)))
            (when v-bindings
              (setf v-bindings (remove-if (lambda (b) (eq (car b) t)) v-bindings))
              (unless (member (cons assertion v-bindings) seen
                              :test (lambda (a b)
                                      (and (eq (car a) (car b))
                                           (null (set-exclusive-or (cdr a) (cdr b) :test #'equal)))))
                (push (cons assertion v-bindings) seen)
                (removal-add-node assertion v-bindings))))))))
  nil)

(toplevel
  (inference-removal-module :removal-nearest-isa
    (list :sense :pos :predicate #$nearestIsa
          :required-pattern (list #$nearestIsa :fort :anything)
          :cost-expression '*clyc-core-module-cost*
          :expand 'removal-nearest-isa-expand
          :documentation "(#$nearestIsa <fort> <anything>)"
          :example "(#$nearestIsa #$PlanetMars ?X)"))
  (inference-removal-module :removal-nearest-genls
    (list :sense :pos :predicate #$nearestGenls
          :required-pattern (list #$nearestGenls :fort :anything)
          :cost-expression '*clyc-core-module-cost*
          :expand 'removal-nearest-genls-expand
          :documentation "(#$nearestGenls <fort> <anything>)"
          :example "(#$nearestGenls #$Dog ?X)"))
  (inference-removal-module :removal-all-quoted-isa
    (list :sense :pos :predicate #$quotedIsa
          :required-pattern (list #$quotedIsa :fort :not-fully-bound)
          ;; [Clyc] 2026-12-28: 38, the server's cost for every term asked
          ;; (nine terms, tacs-sweep.sh tqq); it was 2
          :cost-expression 38
          :expand 'removal-all-quoted-isa-expand
          :documentation "(#$quotedIsa <fort> <not fully bound>)"
          :example "(#$quotedIsa #$Dog ?X)"))
  (inference-removal-module :removal-genl-inverse-all
    (list :sense :pos :predicate #$genlInverse
          :required-pattern (list :or
                                  (list #$genlInverse :fort :not-fully-bound)
                                  (list #$genlInverse :not-fully-bound :fort)
                                  (list #$genlInverse :fort :fort))
          ;; [Clyc] alone, as on the server, which gives one :genlpreds
          ;; proof and not the assertion as well (forms test sampsup)
          :exclusive 'removal-always-exclusive
          :supplants :all
          ;; [Clyc] 2026-12-28: see CLYC-GENL-INVERSE-COST
          :cost 'clyc-genl-inverse-cost
          :expand 'removal-genl-inverse-expand
          :documentation "(#$genlInverse <fort> <not fully bound>) or the reverse"
          :example "(#$genlInverse ?X #$genls)"))
  (inference-removal-module :removal-admitted-argument-check
    (list :sense :pos :predicate #$admittedArgument
          :required-pattern (list #$admittedArgument :fully-bound :fully-bound :fort)
          :cost-expression '*clyc-core-module-cost*
          :expand 'removal-admitted-argument-check-expand
          :documentation "(#$admittedArgument <term> <argnum> <relation>)"
          :example "(#$admittedArgument #$PlanetMars 1 #$isa)"))
  (inference-removal-module :removal-known-sentence
    (list :sense :pos :predicate #$knownSentence
          :required-pattern (list #$knownSentence :anything)
          :cost 'removal-sentence-arg1-cost
          :expand 'removal-known-sentence-expand
          :documentation "(#$knownSentence <atomic sentence>)"
          :example "(#$knownSentence (#$isa #$PlanetMars #$Planet))"))
  (inference-removal-module :removal-true-sentence
    (list :sense :pos :predicate #$trueSentence
          ;; only when closed, as on the server: with a variable open in
          ;; the sentence it gives nothing there, and the count of a
          ;; bounded existential is not checked, so listing the terms for
          ;; which (#$thereExistAtLeast 2 ...) "holds" gave wrong answers
          ;; (steps test synscen)
          :required-pattern (list #$trueSentence :fully-bound)
          :cost-expression '*clyc-core-module-cost*
          :expand 'removal-true-sentence-expand
          :documentation "(#$trueSentence <sentence>) inside a larger question"
          :example "(#$and (#$isa ?X #$Planet) (#$trueSentence (#$thereExists ?Y (#$orbits ?X ?Y))))"))
  (inference-removal-module :removal-unknown-sentence
    (list :sense :pos :predicate #$unknownSentence
          :required-pattern (list #$unknownSentence :fully-bound)
          :cost-expression '*clyc-core-module-cost*
          :expand 'removal-unknown-sentence-expand
          :documentation "(#$unknownSentence <closed atomic sentence>)"
          :example "(#$unknownSentence (#$isa #$PlanetMars #$Dog))"))
  (inference-removal-module :removal-ist
    (list :sense :pos :predicate #$ist
          :required-pattern (list #$ist :anything :anything)
          :cost 'removal-sentence-arg2-cost
          :expand 'removal-ist-expand
          :documentation "(#$ist <mt or variable> <atomic sentence>)"
          :example "(#$ist ?MT (#$isa #$PlanetMars #$Planet))")))

;; A sentence-valued literal waits until the variables in it are bound by the
;; rest of the query; #$unknownSentence must, and for the others it is cheaper.
(toplevel
  (inference-removal-module :removal-negation-preds-inherited
    (list :sense :pos :predicate #$negationPreds
          :required-pattern (list :or
                                  (list #$negationPreds :fort :anything)
                                  (list #$negationPreds :anything :fort))
          :exclusive 'removal-always-exclusive
          :supplants :all
          :cost-expression '*clyc-core-module-cost*
          :expand 'removal-negation-preds-inherited-expand
          :documentation "(#$negationPreds <predicate> <variable>), either way round"
          :example "(#$negationPreds #$isa ?X)")))

(toplevel
  (inference-removal-module :removal-ist-asserted
    (list :sense :pos :predicate #$ist-Asserted
          :required-pattern (list #$ist-Asserted :anything :anything)
          :cost 'removal-ist-asserted-cost
          :expand 'removal-ist-asserted-expand
          :documentation "(#$ist-Asserted <mt or variable> <atomic sentence>)"
          :example "(#$ist-Asserted ?MT (#$isa #$PlanetMars #$Planet))")))

(toplevel
  (inference-preference-module :unknown-sentence-delay-until-closed
    (list :sense :pos
          :predicate #$unknownSentence
          :required-pattern (list #$unknownSentence :not-fully-bound)
          :preference-level :disallowed))
  (inference-preference-module :known-sentence-delay-until-closed
    (list :sense :pos
          :predicate #$knownSentence
          :required-pattern (list #$knownSentence :not-fully-bound)
          :preference 'known-sentence-delay-preference)))

;; [Clyc] #$genlMt of a union of microtheories, (#$MtUnionFn M1 M2 ...), as the
;; server answers it (asked: open, closed and from the other side).  The union
;; has the genl microtheories of each member and itself; nothing but itself is
;; below it, not even a member.  New, not a port.
(defun genlmt-union-term (term)
  (let ((formula (if (nart-p term) (nart-el-formula term) term)))
    (and (consp formula)
         (eq (first formula) #$MtUnionFn)
         (rest formula)
         (every #'mt? (rest formula))
         formula)))

(defun removal-genlmt-union-required (asent &optional sense)
  (declare (ignore sense))
  (and (or (genlmt-union-term (atomic-sentence-arg1 asent))
           (genlmt-union-term (atomic-sentence-arg2 asent)))
       t))

(defun removal-genlmt-union-expand (asent &optional sense)
  (declare (ignore sense))
  (let* ((arg1 (atomic-sentence-arg1 asent))
         (arg2 (atomic-sentence-arg2 asent))
         (union1 (genlmt-union-term arg1))
         (union2 (genlmt-union-term arg2)))
    (cond (union1
           (let ((mts (list arg1)))
             (dolist (mt (rest union1))
               (dolist (genl (all-genl-mts mt))
                 (pushnew genl mts :test #'equal)))
             (removal-unify-and-add asent (nreverse mts) 2 :genlmt)))
          (union2
           (removal-unify-and-add asent (list arg2) 1 :genlmt))))
  nil)

;; [Clyc] NEW 2026-12-29. A microtheory with dimensions, an (#$MtSpace ...)
;; term, is a #$genlMt of itself on the server, with a :GENLMT support, in
;; all three shapes: both given, and either side open (steps test mtforms3).
;; The stored links of such a term were answered already; itself was not.
(defun genlmt-mt-space-term (term)
  (and (consp term) (proper-list-p term)
       (eq (first term) #$MtSpace)
       (fully-bound-p term)
       term))

(defun removal-genlmt-mt-space-self-required (asent &optional sense)
  (declare (ignore sense))
  (and (or (genlmt-mt-space-term (atomic-sentence-arg1 asent))
           (genlmt-mt-space-term (atomic-sentence-arg2 asent)))
       t))

(defun removal-genlmt-mt-space-self-expand (asent &optional sense)
  (declare (ignore sense))
  (let ((arg1 (atomic-sentence-arg1 asent))
        (arg2 (atomic-sentence-arg2 asent)))
    (cond ((genlmt-mt-space-term arg1)
           (removal-unify-and-add asent (list arg1) 2 :genlmt))
          ((genlmt-mt-space-term arg2)
           (removal-unify-and-add asent (list arg2) 1 :genlmt))))
  nil)

(toplevel
  (inference-removal-module :removal-genlmt-mt-space-self
    (list :sense :pos
          :predicate #$genlMt
          :required 'removal-genlmt-mt-space-self-required
          :cost-expression 1
          :expand 'removal-genlmt-mt-space-self-expand
          :documentation "(#$genlMt (#$MtSpace <mt> <dimension>) <anything>) and the other way round: the microtheory itself"
          :example "(#$genlMt (#$MtSpace #$UniverseDataMt (#$MtTimeDimFn (#$YearFn 2000))) ?WHAT)")))

(toplevel
  (inference-removal-module :removal-genlmt-union
    (list :sense :pos
          :predicate #$genlMt
          :required 'removal-genlmt-union-required
          :cost-expression 1
          :expand 'removal-genlmt-union-expand
          :documentation "(#$genlMt (#$MtUnionFn <mt> ...) <anything>), (#$genlMt <anything> (#$MtUnionFn <mt> ...))"
          :example "(#$genlMt (#$MtUnionFn #$BiologyMt #$AilmentMt) ?WHAT)")))

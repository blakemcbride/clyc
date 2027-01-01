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


;;;; WFF — Well-formed formula checking for CycL.

(in-package :clyc)

;; Functions (declare phase, in declare_wff_file order)

(defun el-wff? (sentence &optional (mt *mt*) (v-properties nil))
  "[Cyc] Is SENTENCE a well-formed el sentence?"
  (check-type v-properties list)
  (do-plist (property _value v-properties)
    (check-type property (satisfies wff-property-p)))
  ;; [Clyc] 2026-12-29 (forms test apipred): a bare variable is well formed
  ;; and a keyword is not, on the server; both signalled an error here.
  (cond ((keywordp sentence) (return-from el-wff? nil))
        ((and (symbolp sentence) sentence (el-var? sentence)) (return-from el-wff? t)))
  (let ((wff? nil))
    (with-wff-formula sentence
      (with-wff-memoization-state
        (with-wff-properties v-properties
          (setf wff? (wff? sentence :elf mt)))))
    wff?))

;; (defun el-wff-assertible? (sentence &optional mt properties) ...) -- commented declaration, no body
;; (defun hl-wff? (formula &optional mt properties) ...) -- commented declaration, no body

(defun wff? (formula &optional (type :elf) (mt *mt*))
  (cond ((keywordp formula) (return-from wff? nil))
        ((and (symbolp formula) formula (el-var? formula)) (return-from wff? t)))
  (case type
    (:elf (wff-elf? formula mt))
    (:cnf (missing-larkc 8101)) ;; wff-cnf?
    (:dnf (missing-larkc 8103)) ;; wff-dnf?
    (:naf (missing-larkc 8106)) ;; wff-naf?
    ;; [Clyc] 2026-12-30 (forms test apiill4): a TYPE that is none of the
    ;; four is no kind of well-formedness, and the server answers NIL
    (otherwise (if (keywordp type) (missing-larkc 8105) nil))))

;; (defun wff-in-any-mt? (formula type) ...) -- commented declaration, no body

(defun reset-wff-state ()
  (unless *within-canonicalizer?*
    (clear-canon-caches))
  (reset-wff-violations)
  (reset-wff-suggestions)
  (reset-at-state)
  nil)

(defun mal-precanonicalizations? (formula mt)
  (multiple-value-bind (precanonicalized-formula precanonicalized-mt)
      (safe-precanonicalizations formula mt)
    (when (or (null precanonicalized-formula)
              (null precanonicalized-mt))
      (when (null (wff-violations))
        ;; [Clyc] was stripped (8075); the note's shape is an assumption
        (note-wff-violation (list :mal-precanonicalizations)))
      (return-from mal-precanonicalizations? t)))
  (and (wff-violations) t))

(defun syntactically-wff-elf-int? (sentence check-fast-gaf?)
  (let ((wff? t))
    (within-wff
      (when (mal-variables? sentence)
        (setf wff? nil)
        ;; [Clyc] was stripped (8076); the note's shape is an assumption
        (note-wff-violation (list :invalid-variables))))
    (within-wff
      (when wff?
        (when (and *check-wff-constants?*
                   (mal-forts? sentence))
          (setf wff? nil)
          (note-wff-violation (list :mal-forts (mal-forts sentence))))))
    (within-wff
      (when wff?
        (cond ((and check-fast-gaf? (wff-fast-gaf? sentence))
               (setf wff? t))
              ((cycl-sentence-p sentence)
               (setf wff? t))
              (t
               (setf wff? nil)))))
    wff?))

(defun wff-elf? (sentence mt)
  (let ((wff? t)
        (violations nil))
    (let ((*wff-violations* nil))
      (setf wff? (syntactically-wff-elf-int? sentence nil))
      (let ((wff-mt (reify-when-closed-naut mt)))
        (unless (wff-done? wff?)
          (unless (hlmt-p wff-mt)
            ;; missing-larkc 30598 — likely czer-utilities:canonicalize-sentence or similar
            (setf sentence (missing-larkc 30598))
            (setf wff-mt #$BaseKB))
          (when (mal-mt-spec? wff-mt)
            (setf wff? nil)
            ;; [Clyc] was stripped (8078); the note's shape is an assumption
            (note-wff-violation (list :invalid-mt))
            (when (and (provide-wff-suggestions?)
                       (hlmt-p wff-mt)
                       (mt-in-any-mt? wff-mt))
              ;; missing-larkc 8020 — likely note-wff-suggestion for MT change
              (missing-larkc 8020))))
        (unless (or (wff-only-needs-syntactic-checks?)
                    (null wff?))
          (let ((mt-var (with-inference-mt-relevance-validate wff-mt)))
            (let* ((*mt* (update-inference-mt-relevance-mt mt-var))
                   (*relevant-mt-function* (update-inference-mt-relevance-function mt-var))
                   (*relevant-mts* (update-inference-mt-relevance-mt-list mt-var)))
              (unless (wff-done? wff?)
                (within-wff
                  (setf wff? (not (mal-precanonicalizations? sentence wff-mt)))))
              (unless (wff-done? wff?)
                (let* ((*check-arity?* nil)
                       (*check-arg-types?* (wff-check-args?))
                       (*check-wff-coherence?* (wff-check-coherence?))
                       (*check-var-types?* (wff-check-vars?)))
                  (within-wff
                    (setf wff? (and (wff-elf-int? sentence *mt*) wff? t)))
                  (unless (wff-done? wff?)
                    (when (check-var-types? sentence)
                      (within-wff
                        (unless (if *at-assume-conjuncts-independent?*
                                    (formula-var-types-ok-int? sentence *mt*)
                                    ;; missing-larkc 11780 — likely formula-var-types-ok? without independence assumption
                                    (missing-larkc 11780))
                          (setf wff? nil)
                          ;; missing-larkc 7235 — likely at-var-type violations
                          ;; [Clyc] RECONSTRUCTED: what the variable type check noted,
                          ;; or a plain note that it failed.
                          ;; 2026-12-28: for a sentence true by its form the
                          ;; server names the literal that is there both ways,
                          ;; and for one false by its form it names nothing.
                          (multiple-value-bind (kind literal)
                              (funcall 'clyc-el-truth-by-form sentence)
                            (note-wff-violations
                             (cond ((and (boundp '*at-var-type-violations*)
                                         (symbol-value '*at-var-type-violations*)))
                                   ((eq kind :tautology)
                                    (list (list :clyc-tautology-by-literal literal)))
                                   ((eq kind :contradiction) nil)
                                   (t (list (list :variable-types-conflict sentence))))))))))
                  (unless (wff-done? wff?)
                    (when (check-wff-coherence? sentence :elf)
                      (within-wff
                        ;; missing-larkc 8102 — likely wff-coherent? check
                        (unless (missing-larkc 8102)
                          (setf wff? nil)))))))
              (unless (wff-done? wff?)
                (when (check-wff-expansion? sentence)
                  (let ((*within-assert* nil))
                    ;; missing-larkc 8104 — likely wff-el-expansion returning (expansion mt)
                    (multiple-value-bind (expansion mt-16)
                        (missing-larkc 8104)
                      (let ((*relax-arg-constraints-for-disjunctions?*
                              (not (atomic-sentence? sentence))))
                        (when (and expansion (not (equal sentence expansion)))
                          (let* ((*unexpanded-formula* sentence)
                                 (*validate-expansions?* nil)
                                 (*validating-expansion?* t)
                                 (*wff-expansion-formula*
                                   (if (and (within-wff?)
                                            ;; missing-larkc 32200 — likely wff-expansion-formula accessor
                                            (missing-larkc 32200))
                                       ;; missing-larkc 32201 — likely wff-expansion-formula value
                                       (missing-larkc 32201)
                                       expansion)))
                            (unless (wff-elf? expansion mt-16)
                              (setf wff? nil)))))))))))))
      (setf violations (wff-violations)))
    (note-wff-violations violations)
    wff?))

;; (defun wff-el-expansion (sentence mt) ...) -- commented declaration, no body

(defun el-wff-syntax? (sentence &optional mt)
  "[Cyc] Is SENTENCE well-formed wrt syntax?"
  (declare (ignore mt))
  (syntactically-wff-elf-int? sentence t))

(defun wff-elf-int? (sentence &optional mt)
  (cond ((eq #$True sentence) t)
        ((eq #$False sentence) (not (within-assert?)))
        ((wff-fast-gaf? sentence) t)
        (t (semantically-wff-elf-int? sentence mt))))

;; (defun why-not-semantically-wf-wrt-types (sentence mt) ...) -- commented declaration, no body

(defun semantically-wff-elf-int? (sentence mt)
  (cond ((assertion-p sentence) t)
        ((el-atomic-sentence? sentence)
         (semantically-wf-literal? sentence mt))
        ((el-non-atomic-sentence? sentence)
         (semantically-wf-non-atomic-sentence? sentence mt))
        ((cyc-var? sentence) *encapsulate-var-formula?*)
        ;; missing-larkc 31894 — likely naut-p or similar, checking if sentence is some special form
        ((missing-larkc 31894) nil)
        (t (error "Got a sentence that was neither atomic nor non-atomic in mt ~s: ~s"
                  mt sentence))))

(defun wff-fast-gaf? (sentence)
  "[Cyc] Return T iff SENTENCE is a gaf which is well-formed (a quick check
before a more involved analysis of well-formedness).
Returning NIL does not mean that SENTENCE is ill-formed."
  (and (no-wff-semantics?)
       (member (formula-operator sentence)
               (list #$isa #$genls #$myCreator #$myCreationTime
                     #$myCreationPurpose #$myCreationSecond))
       (formula-arity= sentence 2)
       (not (contains-subformula-p sentence))
       (ground? sentence #'el-var?)))

;; (defun wff-naf? (formula &optional mt) ...) -- commented declaration, no body
;; (defun wff-cnf? (formula &optional mt) ...) -- commented declaration, no body
;; (defun wff-cnf-int? (formula) ...) -- commented declaration, no body
;; (defun wff-dnf? (formula &optional mt) ...) -- commented declaration, no body
;; (defun wff-literal? (formula &optional mt) ...) -- commented declaration, no body

;; commented declareFunction, but body present in Java — ported for reference
(defun wff-query? (formula &optional (mt *mt*) (v-properties nil))
  "[Cyc] Is FORMULA a well-formed CycL query in MT wrt syntax and arity?"
  (check-type v-properties list)
  (do-plist (property _value v-properties)
    (check-type property (satisfies wff-property-p)))
  (let ((result nil))
    (let ((*within-ask* t))
      (let ((mt-var (with-inference-mt-relevance-validate (canonicalize-hlmt mt))))
        (let* ((*mt* (update-inference-mt-relevance-mt mt-var))
               (*relevant-mt-function* (update-inference-mt-relevance-function mt-var))
               (*relevant-mts* (update-inference-mt-relevance-mt-list mt-var))
               (*check-wff-semantics?* (check-wff-semantics-p mt))
               (*at-check-relator-constraints?* *check-wff-semantics?*))
          (with-wff-properties v-properties
            (setf result (el-wff-syntax? formula))))))
    result))

;; (defun wff-check-arity? () ...) -- commented declaration, no body
;; (defun arity-tests-apply? (formula-arg0 argnum) ...) -- commented declaration, no body

(defun check-arity? (&optional formula-arg0 argnum)
  "[Cyc] Return T iff arg-type analysis should in fact impose arity checks on nats."
  (and *check-arity?*
       (or (not (and (fort-p formula-arg0) (integerp argnum)))
           ;; [Clyc] was (missing-larkc 7971), likely arity-tests-apply?,
           ;; which has no body. The arity is checked.
           t)))

(defun wff-check-args? ()
  (and *check-arg-types?* *check-wff-semantics?*))

(defun wff-check-coherence? ()
  (and *check-wff-coherence?* *check-wff-semantics?*))

(defun wff-check-vars? ()
  (and *check-var-types?* (wff-check-args?)))

(defun* inhibit-skolem-asserts? () (:inline t)
  *inhibit-skolem-asserts?*)

(defun* enforce-evaluatable-satisfiability? () (:inline t)
  *enforce-evaluatable-satisfiability?*)

(defun* enforce-only-definitional-gafs-in-vocab-mt? () (:inline t)
  *enforce-only-definitional-gafs-in-vocab-mt?*)

(defun* enforce-literal-idiosyncrasies? () (:inline t)
  *enforce-literal-wff-idiosyncrasies?*)

(defun check-var-types? (formula &optional (var? #'cyc-var?))
  (when (not (within-wff?))
    (when *check-var-types?*
      (tree-find-if var? formula))))

(defun no-wff-semantics? ()
  "[Cyc] Return T iff ALL semantic wff checking is disabled."
  (and (not *check-arg-types?*)
       (not *check-wff-semantics?*)
       (not *check-wff-coherence?*)
       (not *check-var-types?*)
       (not *at-check-relator-constraints?*)
       (not *at-check-arg-format?*)))

;; (defun no-wff-semantics-or-arity? () ...) -- commented declaration, no body

(defun wff-only-needs-syntactic-checks? ()
  "[Cyc] Whether the wff-checker can use the CycL grammar instead of the full semantic wff-checker."
  (and *use-cycl-grammar-if-semantic-checking-disabled?*
       (not *accumulating-wff-violations?*)
       (no-wff-semantics?)))

(defun check-wff-expansion? (formula)
  (declare (ignore formula))
  (when (not (within-wff?))
    (when *validate-expansions?*
      ;; missing-larkc 4365 — likely expandable-formula? or similar test
      (missing-larkc 4365))))

(defun check-wff-coherence? (formula &optional (form :elf))
  (when (not (within-wff?))
    (when *check-wff-coherence?*
      (case form
        (:elf (not (el-atomic-sentence? formula)))
        (:cnf (not (gaf-cnf? formula)))))))

(defun wff-done? (&optional (wff? t))
  (unless (accumulating-el-violations?)
    (or (null wff?) (wff-violations))))

(defun mal-forts? (expression)
  (expression-find-if #'non-wf-fort-p expression))

(defun mal-forts (expression)
  (expression-gather expression #'non-wf-fort-p))

;; (defun valid-top-level-backward-inference-literal? (literal) ...) -- commented declaration, no body
;; (defun valid-intermediate-backward-inference-literal? (literal) ...) -- commented declaration, no body
;; (defun valid-top-level-forward-inference-literal? (literal) ...) -- commented declaration, no body
;; (defun valid-intermediate-forward-inference-literal? (literal) ...) -- commented declaration, no body

(defun semantically-wf-literal? (literal &optional (mt *mt*))
  (if (within-wff?)
      (memoized-semantically-wf-literal? literal mt (no-wff-semantics?) (check-assertible-literal?))
      (let ((wff? nil))
        (let ((*wff-violations* nil))
          ;; [Clyc] was (missing-larkc 8010), a first check before the
          ;; semantic one. RECONSTRUCTED with the check defined just above
          ;; this function: no term in the literal is an invalid FORT.
          (setf wff? (null (mal-forts literal)))
          (unless (wff-done? wff?)
            (setf wff? (memoized-semantically-wf-literal? literal mt (no-wff-semantics?) (check-assertible-literal?)))))
        wff?)))

;; (defun memoized-syntactically-wf-formula?-internal (formula) ...) -- commented declaration, no body
;; (defun memoized-syntactically-wf-formula? (formula) ...) -- commented declaration, no body
;; (defun semantically-wf-literal-in-any-mt? (literal) ...) -- commented declaration, no body

;; no-semantics? and check-assertible? are part of the cache key but not used in the body;
;; the body re-checks via (check-assertible-literal?) dynamically
(defun-memoized memoized-semantically-wf-literal?
    (literal mt no-semantics? check-assertible?)
    (:test equal)
  (when (or (not (check-assertible-literal?))
            (assertible-literal? literal mt))
    (and (semantically-wf-sentence? literal mt)
         (wff-wrt-literal-idiosyncrasies? literal mt))))

(defun assertible-literal? (literal &optional mt)
  "[Cyc] Applies to top-level and sub-formula literals."
  (let ((unassertible? nil))
    (when (inhibit-skolem-asserts?)
      (unless (pred-of-editable-skolem-gaf? (literal-predicate literal))
        (when (non-editable-skolem-reference? literal)
          (setf unassertible? t)
          ;; [Clyc] was stripped (8082); the note's shape is an assumption
          (note-wff-violation (list :restricted-skolem-assertion)))))
    (unless (wff-done? (not unassertible?))
      (when (enforce-evaluatable-satisfiability?)
        (when (closed? literal #'cyc-var?)
          (when (evaluatable-predicate? (literal-predicate literal) mt)
            (multiple-value-bind (answer valid?)
                (cyc-evaluate literal)
              (when valid?
                (unless (and answer (not (eq answer #$False)))
                  (setf unassertible? t)
                  ;; [Clyc] was stripped (8083); the note's shape is an assumption
                  (note-wff-violation (list :evaluatable-literal-false)))))))))
    (unless (wff-done? (not unassertible?))
      (multiple-value-bind (unwrapped-literal unwrapped-mt)
          (unwrap-if-ist-permissive literal mt)
        (let ((decontextualized-literal? (decontextualized-literal? unwrapped-literal))
              (decontextualized-mt nil))
          (when decontextualized-literal?
            (setf decontextualized-mt (decontextualized-literal-convention-mt unwrapped-literal))
            (unless (mt-matches-convention-mt? unwrapped-mt decontextualized-mt)
              (setf unwrapped-mt decontextualized-mt)))
          (unless (or *within-function?* *within-predicate?*)
            (when (and unwrapped-mt (not-assertible-mt? unwrapped-mt))
              (setf unassertible? t)
              ;; [Clyc] was stripped (8084); the note's shape is an assumption
              (note-wff-violation (list :restricted-mt-assertion unwrapped-mt)))))))
    (unless (wff-done? (not unassertible?))
      (unless (or *appraising-disjunct?*
                  *within-function?*
                  *within-predicate?*
                  (not (closed? literal)))
        (if (and (not-assertible-predicate? (literal-predicate literal) mt)
                 ;; [Clyc] (#$trueSentence S) as a whole sentence is
                 ;; asserted as S (the simplifier opens it; the server
                 ;; takes (#$trueSentence (#$thereExistAtMost 2 ?Y (P A ?Y))),
                 ;; steps test bexfam).
                 (not (and (eq (literal-predicate literal) #$trueSentence)
                           (consp (literal-arg1 literal)))))
            (progn
              (setf unassertible? t)
              ;; [Clyc] was stripped (8085); the note's shape is an assumption
              (note-wff-violation (list :restricted-predicate-assertion)))
            (when (and (isa-lit? literal)
                       (not-assertible-collection? (literal-arg2 literal) mt))
              (setf unassertible? t)
              ;; [Clyc] was stripped (8086); the note's shape is an assumption
              (note-wff-violation (list :restricted-collection-assertion))))))
    (unless (wff-done? (not unassertible?))
      (unless (or *appraising-disjunct?*
                  *within-function?*
                  *within-predicate?*)
        (when (and *reject-sbhl-conflicts?*
                   (sbhl-literal-conflict? literal mt))
          (setf unassertible? t))))
    (when (enforce-only-definitional-gafs-in-vocab-mt?)
      (unless (wff-done? (not unassertible?))
        (unless (or *appraising-disjunct?*
                    *within-function?*
                    *within-predicate?*
                    (not (closed? literal)))
          (let ((assert-mt (or mt *mt*))
                (assert-pred (literal-predicate literal)))
            (when (and (hlmt-p assert-mt)
                       (fort-p assert-pred)
                       (isa? assert-mt #$VocabularyMicrotheory))
              (unless (or
                       ;; missing-larkc 7975 — likely definitional-pred? check
                       (missing-larkc 7975)
                       ;; missing-larkc 8011 — likely meta-sentence-referencing-defn-gaf-in-mt? check
                       (missing-larkc 8011))
                (setf unassertible? t)
                ;; [Clyc] was stripped (8087); the note's shape is an assumption
                (note-wff-violation (list :non-defn-pred-in-vocab-mt))))))))
    (not unassertible?)))

;; (defun meta-sentence-referencing-defn-gaf-in-mt? (literal mt) ...) -- commented declaration, no body
;; (defun definitional-pred? (pred &optional mt) ...) -- commented declaration, no body

(defvar *clyc-hook-derivation?* nil
  "[Clyc] T while a propagate hook checks the taxonomy fact it derives.")

(defun clyc-near-sibling? (type col mt)
  "[Clyc] TYPE and COL are disjoint as siblings and are themselves, both,
instances of one sibling-disjoint collection type (ISA-COMMON-SDCT? also goes
up the genls of the first)."
  (and (fort-p type)
       (fort-p col)
       (not (eq type col))
       (not (ignore-errors (genls? type col mt)))
       (not (ignore-errors (genls? col type mt)))
       (let ((col-types (ignore-errors (all-isa col mt))))
         (some (lambda (sdct)
                 ;; [Clyc] 2026-12-29 (countforms tests nearsib, fwdisa2): a
                 ;; #$DisjointCollectionType, not any sibling-disjoint type.
                 ;; The server refuses #$Cat for a #$Dog (both in
                 ;; #$BiologicalSpecies) and #$AsexualBLO for a
                 ;; #$Hermaphrodite (#$BiologicalSex), and takes
                 ;; (#$isa #$Inefficient #$Sustainability) for an
                 ;; #$Efficiency, the two being siblings only in
                 ;; #$TotallyOrderedQuantityType, though its own SDC? and
                 ;; NOT-ISA? say T for that.
                 (and (member sdct col-types)
                      (ignore-errors (isa? sdct #$DisjointCollectionType mt))))
               (ignore-errors (all-isa type mt))))
       ;; and the full test agrees (exceptions)
       (let ((*ignoring-sdc?* nil))
         (ignore-errors (disjoint-with? type col mt)))))

(defun clyc-disjoint-typed-collection? (col mt)
  "[Clyc] Whether COL is itself an instance of a #$DisjointCollectionType."
  (some (lambda (type) (ignore-errors (isa? type #$DisjointCollectionType mt)))
        (ignore-errors (all-isa col mt))))

(defun clyc-nearest-disjoint-typed (type mt &optional (depth 6))
  "[Clyc] TYPE if it is an instance of a #$DisjointCollectionType, else the
nearest collections above it that are (found through its nearest genls)."
  (cond ((not (fort-p type)) nil)
        ((or (<= depth 0) (clyc-disjoint-typed-collection? type mt)) (list type))
        (t (remove-duplicates
            (loop for genl in (ignore-errors (min-genls type mt))
                  append (clyc-nearest-disjoint-typed genl mt (1- depth)))))))

(defun clyc-isa-conflict? (term col mt)
  "[Clyc] Whether asserting (#$isa TERM COL) conflicts with what is known,
as the server judges it; see SBHL-LITERAL-CONFLICT?."
  (or (let ((*ignoring-sdc?* t))
        (sbhl-false? (list #$isa term col) mt))
      (and (not *clyc-hook-derivation?*)
           (not *ignoring-sdc?*)
           ;; [Clyc] 2026-12-30 (countforms test assertsweep1 line 77):
           ;; a type the term is asserted to have counts as a nearest one
           ;; too. The server refuses (#$isa #$LasVegasSilverBandits
           ;; #$BaseballTeam): the team is asserted to be a
           ;; #$BasketballTeam, a sibling of #$BaseballTeam, and also a
           ;; #$ProfessionalBasketballTeam, which alone is its nearest type.
           ;; [Clyc] 2026-12-31 (apiport test fiport): a nearest type that
           ;; is in no #$DisjointCollectionType itself stands for the
           ;; nearest collections above it that are. The server refuses
           ;; (#$isa REX #$Cat) for an instance of a new collection whose
           ;; only genl is #$Dog ("known not to be an instance of #$Cat").
           ;; (#$BinaryPredicate is in such a type itself, so the walk
           ;; stops there and #$mortgageScore above is still taken.)
           ;; The collection asserted is treated the same way: (#$isa X KIT)
           ;; for a new KIT under #$Cat and an X whose type is under #$Dog
           ;; (apiport tests typeport, sdcport).
           (some (lambda (type)
                   (some (lambda (near)
                           (or (clyc-near-sibling? near col mt)
                               (and (fort-p col)
                                    (not (clyc-disjoint-typed-collection? col mt))
                                    (some (lambda (upper)
                                            (and (not (ignore-errors (isa? term upper mt)))
                                                 (clyc-near-sibling? near upper mt)))
                                          (clyc-nearest-disjoint-typed col mt)))))
                         (or (clyc-nearest-disjoint-typed type mt) (list type))))
                 (union (ignore-errors (min-isa term mt))
                        (remove-if-not #'fort-p
                                       (ignore-errors
                                        (with-inference-mt-relevance mt
                                          (pred-values-in-relevant-mts term #$isa nil 1 2)))))))))

(defun sbhl-literal-conflict? (literal &optional mt)
  "[Cyc] Return T iff literal, if asserted, establishes a sbhl conflict."
  (let ((conflict? nil))
    (if (within-negation?)
        (when
            ;; missing-larkc 8096 — likely sbhl-true? check (asserting negation conflicts with known truth)
            ;; [Clyc] was (missing-larkc 8096). No negated fact could be asserted.
            (sbhl-true? literal mt)
          ;; [Clyc] was stripped (8088); the note's shape is an assumption
          (note-wff-violation (list :conflict-asserting-false-sbhl literal mt))
          (setf conflict? t))
        ;; [Clyc] 2026-12-29: *CLYC-HOOK-DERIVATION?* is bound by the propagate
        ;; hooks (after-adding-modules.lisp), whose derived taxonomy fact the
        ;; server does not hold against sibling disjointness. A fact asserted
        ;; directly is held against it (steps test sdcfam).
        ;; [Clyc] 2026-12-29 (assertcount-test.sh isasweep3): and for a
        ;; directly asserted #$isa the sibling test is a near one. The
        ;; server takes (#$isa #$mortgageScore #$UnaryRelation) for a
        ;; #$BinaryPredicate, though #$BinaryRelation, a genl of that, and
        ;; #$UnaryRelation are siblings and its own DISJOINT-WITH? says T;
        ;; it refuses #$Cat for a #$Dog and #$Collie for a #$Poodle, where
        ;; the term's own nearest type is the sibling. So: disjoint without
        ;; sibling disjointness, or a nearest type of the term is itself a
        ;; sibling of the collection.
        (when (if (and (el-formula-with-operator-p literal #$isa)
                       (= 3 (length literal))
                       (fort-p (second literal))
                       (fort-p (third literal)))
                  (clyc-isa-conflict? (second literal) (third literal) mt)
                  (or (let ((*ignoring-sdc?* (or *clyc-hook-derivation?* *ignoring-sdc?*)))
                        (sbhl-false? literal mt))
                      ;; [Clyc] 2026-12-29 (countforms-test.sh asrtsbhl1):
                      ;; the server refuses (#$genls #$Dog #$Cat),
                      ;; (#$genls #$Poodle #$Collie) and (#$genls
                      ;; #$Bear-Animal #$LoggerheadSeaTurtle): the two
                      ;; collections are themselves siblings in a
                      ;; #$SiblingDisjointCollectionType. Clyc took them,
                      ;; because ESTABLISHING-SUPERSET? excuses just that
                      ;; pair while the sentence is being asserted. (A genl
                      ;; of the first being a sibling of the second is
                      ;; allowed by the server, see
                      ;; CLYC-GENLS-BREAKS-SIBLING-DISJOINTNESS?.)
                      (clyc-genls-of-siblings? literal mt)))
          ;; [Clyc] was stripped (8089); the note's shape is an assumption
          (note-wff-violation (list :conflict-asserting-true-sbhl literal mt))
          (setf conflict? t)))
    conflict?))

;; (defun sbhl-true? (asent &optional mt) ...) -- commented declaration, no body
;; [Clyc] RECONSTRUCTED after SBHL-FALSE? below.
(defun sbhl-true? (asent &optional mt)
  "[Cyc] Return T iff ASENT is known to be true via sbhl inference."
  (let ((pred (literal-predicate asent))
        (arg1 (literal-arg1 asent))
        (arg2 (literal-arg2 asent)))
    (when (and (sbhl-non-time-predicate-p pred)
               (el-fort-p arg1)
               (el-fort-p arg2))
      (and (ignore-errors
            (sbhl-predicate-relation-p (get-sbhl-module pred) arg1 arg2 mt))
           t))))

(defun sbhl-false? (asent &optional mt)
  "[Cyc] Return T iff ASENT is known to be false via sbhl inference."
  (let ((pred (literal-predicate asent))
        (arg1 (literal-arg1 asent))
        (arg2 (literal-arg2 asent)))
    (when (and (sbhl-non-time-predicate-p pred)
               (el-fort-p arg2))
      (when
       (let ((module (get-sbhl-module pred)))
        (or (if (sbhl-disjoins-module-p module)
                (sbhl-false-predicate-relation-p module arg1 arg2 mt)
                ;; [Clyc] 2026-12-29 (countforms test rtgenlarg): a #$genls
                ;; that a forward rule concludes is not false by plain
                ;; sibling disjointness. The server draws (#$genls
                ;; (#$IndependentIonFn (#$MoleculeFn #$Hydrogen)) (#$MoleculeFn
                ;; #$Hydrogen)) again, the two being instances of one
                ;; #$SiblingDisjointCollectionType. Siblings in a
                ;; #$DisjointCollectionType are still refused, below.
                ;; [Clyc] 2026-12-29, later (countforms test sibg): nor is
                ;; an asserted one. The server accepts (#$genls
                ;; #$AorticValve #$Pericardium) and (#$genls
                ;; #$InferiorEpigastricArtery #$Thymus), each pair instances
                ;; of #$AnimalBodyPartType and nothing more; what it refuses
                ;; ((#$genls #$Thymus #$Navel)) must fail one of the tests
                ;; below.
                (let ((*ignoring-sdc?* (or *ignoring-sdc?*
                                           (and (eq pred #$genls)
                                                (not *clyc-hook-derivation?*)))))
                  (sbhl-implied-false-predicate-relation-p module arg1 arg2 mt)))
            ;; [Clyc] 2026-12-28, steps test cachefam2: the server refuses
            ;; (#$genls C B) when C already has a genl A that is disjoint
            ;; with B as its sibling in a #$SiblingDisjointCollectionType
            ;; (or a #$DisjointCollectionType). Sibling disjointness is not a
            ;; link of the graph, so the search above does not see it.
            (and (eq pred #$genls)
                 (fort-p arg1)
                 (clyc-genls-breaks-sibling-disjointness? arg1 arg2 mt))
            ;; [Clyc] 2026-12-29 (countforms tests genlcyc, fwdisa and
            ;; genlcyc2): the server refuses (#$genls #$Dog #$Poodle),
            ;; asserted or concluded by a forward rule, because a spec of
            ;; the first (#$Collie) is disjoint with the second. A cycle as
            ;; such is accepted: (#$genls C C1) with C1 already under C and
            ;; nothing disjoint is stored (genlcyc2, steps test typefam; for
            ;; some hours every such cycle was refused here).
            (and (eq pred #$genls)
                 (fort-p arg1)
                 (fort-p arg2)
                 (not (eq arg1 arg2))
                 (clyc-some-spec-disjoint-with? arg1 arg2 mt #$DisjointCollectionType))
            ;; and, concluded by a forward rule, (#$genls #$Cat #$Dog),
            ;; (#$genls #$Collie #$Poodle) and (#$genls #$Cat #$Poodle): the
            ;; first would become a spec of its own sibling. (A term under
            ;; two siblings, as (#$PureFn #$NaturalGas) in the KB, is a
            ;; different thing and is concluded: sampcount3 F19.)
            (and (eq pred #$genls)
                 (fort-p arg1)
                 (fort-p arg2)
                 (within-forward-inference?)
                 (not *clyc-hook-derivation?*)
                 (clyc-spec-of-own-sibling? arg1 arg2 mt))))
        (return-from sbhl-false? t)))
    ;; [Clyc] 2026-12-28, steps test colfnscen: a collection given as a
    ;; function term with no NART is in no graph, so the test above does
    ;; not apply to it. The server refuses (#$isa X (F A)) when X is known
    ;; to be in a collection disjoint with a genl of (F A) (#$resultGenl),
    ;; and (#$genls (F A) C) when a genl of (F A) is disjoint with C.
    (or (and (eq pred #$isa)
             (fort-p arg1)
             (first-order-naut? arg2)
             (not (ignore-errors (find-nart arg2)))
             (some (lambda (genl)
                     (and (fort-p genl)
                          (ignore-errors
                           (sbhl-implied-false-predicate-relation-p
                            (get-sbhl-module #$isa) arg1 genl mt))))
                   (ignore-errors (naut-all-genls arg2)))
             t)
        (and (eq pred #$genls)
             (first-order-naut? arg1)
             (not (ignore-errors (find-nart arg1)))
             (fort-p arg2)
             (ignore-errors (disjoint-with? arg1 arg2 mt))
             t))))

(defun clyc-some-spec-disjoint-with? (col other mt type-kind)
  "[Clyc] NEW, from the server's NOT-GENL? and what it refuses (genlcyc2). Has
COL, which is not under OTHER, a proper spec that is disjoint with OTHER: one
asserted #$disjointWith OTHER or a genl of OTHER, or a fellow instance, with
OTHER or a genl of OTHER, of a collection type of TYPE-KIND
(#$DisjointCollectionType for what an assert refuses,
#$SiblingDisjointCollectionType for NOT-GENL?)."
  (and (fort-p col)
       (fort-p other)
       (not (ignore-errors (genl? col other mt)))
       (let ((specs (remove col (remove-if-not #'fort-p (ignore-errors (all-specs col mt))))))
         (and specs
              (let ((table (make-hash-table :test #'eq))
                    (uppers (remove-duplicates
                             (remove-if-not #'fort-p
                                            (cons other (ignore-errors (all-genls other mt))))))
                    (kind-cache (make-hash-table :test #'eq)))
                (dolist (spec specs) (setf (gethash spec table) t))
                (flet ((of-kind? (type)
                         (multiple-value-bind (value found?) (gethash type kind-cache)
                           (if found?
                               value
                               (setf (gethash type kind-cache)
                                     (and (fort-p type)
                                          (ignore-errors (isa? type type-kind mt))
                                          t))))))
                  (dolist (upper uppers nil)
                    ;; a spec asserted disjoint with OTHER or a genl of it
                    (dolist (argnums '((1 . 2) (2 . 1)))
                      (dolist (y (ignore-errors
                                  (pred-values-in-relevant-mts upper #$disjointWith mt
                                                               (car argnums) (cdr argnums))))
                        (when (gethash y table)
                          (return-from clyc-some-spec-disjoint-with? t))))
                    ;; a spec that is a sibling of OTHER or of a genl of it
                    (dolist (type (ignore-errors (all-isa upper mt)))
                      (when (of-kind? type)
                        (dolist (x (ignore-errors (all-instances type mt)))
                          (when (and (gethash x table)
                                     (not (eq x upper))
                                     (not (ignore-errors (genl? x upper mt)))
                                     (not (ignore-errors (genl? upper x mt))))
                            (return-from clyc-some-spec-disjoint-with? t))))))))))))

(defun clyc-spec-of-own-sibling? (spec genl mt)
  "[Clyc] Is SPEC itself a sibling, in a #$DisjointCollectionType, of GENL or
of a genl of GENL?"
  ;; 2026-12-29 (round-trip sweep, countforms test rtgenlarg): only in a
  ;; #$DisjointCollectionType. For any sibling-disjoint type this stopped the
  ;; KB's own conclusions: #$Gold and (#$ElementalSubstanceFn #$Gold) are both
  ;; instances of #$ChemicalSubstanceType, and after (#$resultGenlArg
  ;; #$ElementalSubstanceFn 1) was unasserted and asserted again none of the
  ;; 28 #$genls facts came back; the server draws them all.
  (and (not (ignore-errors (genl? spec genl mt)))
       (some (lambda (type)
               (and (fort-p type)
                    (ignore-errors (isa? type #$DisjointCollectionType mt))
                    (some (lambda (g)
                            (and (fort-p g)
                                 (not (eq g spec))
                                 (ignore-errors (isa? g type mt))
                                 (not (ignore-errors (genl? spec g mt)))
                                 (not (ignore-errors (genl? g spec mt)))
                                 (let ((*clyc-no-establishing-excuse?* t))
                                   (ignore-errors (sdc? spec g mt)))))
                          (cons genl (ignore-errors (all-genls genl mt))))))
             (ignore-errors (all-isa spec mt)))
       t))

(defun clyc-genls-of-siblings? (literal mt)
  "[Clyc] Is LITERAL (#$genls A B) with A and B themselves sibling disjoint?"
  (and (not *clyc-hook-derivation?*)
       (not *ignoring-sdc?*)
       ;; a forward rule may conclude it: the KB has (#$PureFn #$NaturalGas)
       ;; under two siblings by the rule of #$resultGenlArg, and the server
       ;; concludes that again (steps test sampcount3, F19)
       (not (within-forward-inference?))
       (el-formula-with-operator-p literal #$genls)
       (= 3 (length literal))
       (fort-p (second literal))
       (fort-p (third literal))
       (not (eq (second literal) (third literal)))
       (not (ignore-errors (genl? (second literal) (third literal) mt)))
       (not (ignore-errors (genl? (third literal) (second literal) mt)))
       (let ((*clyc-no-establishing-excuse?* t))
         (ignore-errors (sdc? (second literal) (third literal) mt)))
       ;; [Clyc] 2026-12-29 (countforms test sibg): only as fellow instances
       ;; of a #$DisjointCollectionType, as the three pairs above are
       ;; (#$BiologicalSpecies, #$DogTypeByBreed-Pure). The server accepts
       ;; (#$genls #$AorticValve #$Pericardium) and (#$genls
       ;; #$InferiorEpigastricArtery #$Thymus), siblings in
       ;; #$AnimalBodyPartType and other plain
       ;; #$SiblingDisjointCollectionTypes only.
       (let ((types-b (ignore-errors (all-isa (third literal) mt))))
         (some (lambda (type)
                 (and (fort-p type)
                      (member type types-b)
                      (ignore-errors (isa? type #$DisjointCollectionType))))
               (ignore-errors (all-isa (second literal) mt))))
       t))

(defun clyc-genls-breaks-sibling-disjointness? (spec genl mt)
  "[Clyc] Has SPEC a proper genl, other than GENL, that is disjoint with GENL
as a fellow instance of a #$DisjointCollectionType? A GENL that is in no such
type itself is also held to this through the nearest collections above it
that are."
  ;; [Clyc] 2026-12-31 (apiport tests typeport, sdcport): the server refuses
  ;; (#$genls PUP2 KIT) for new collections PUP2 under #$Dog and KIT under
  ;; #$Cat ("PUP2 is known not to be a spec of KIT"). KIT is in no
  ;; #$DisjointCollectionType; #$Cat above it is.
  (or (clyc-genls-breaks-sibling-disjointness-1? spec genl mt)
      (and (fort-p genl)
           (not (clyc-disjoint-typed-collection? genl mt))
           (some (lambda (upper)
                   (and (not (eq upper genl))
                        (not (ignore-errors (genl? spec upper mt)))
                        (clyc-genls-breaks-sibling-disjointness-1? spec upper mt)))
                 (clyc-nearest-disjoint-typed genl mt)))))

(defun clyc-genls-breaks-sibling-disjointness-1? (spec genl mt)
  ;; 2026-12-29: only for a #$DisjointCollectionType. With plain sibling
  ;; disjointness the server accepts the second genl: #$Hydrocarbon and
  ;; #$NaturalGas are disjoint there as siblings, and a new collection may
  ;; still be put under both; the KB itself has (#$PureFn #$NaturalGas)
  ;; under both, and the forward rule of #$resultGenlArg must be able to
  ;; conclude that again (sampcount3 F19).
  (flet ((disjoint-type-siblings? (upper)
           (and (not (ignore-errors (genl? upper genl mt)))
                (not (ignore-errors (genl? genl upper mt)))
                (some (lambda (type)
                        (and (fort-p type)
                             (ignore-errors (isa? type #$DisjointCollectionType))
                             (ignore-errors (isa? genl type mt))))
                      (ignore-errors (all-isa upper mt))))))
    (and (some (lambda (upper)
                 (and (fort-p upper)
                      (not (eq upper spec))
                      (not (eq upper genl))
                      (disjoint-type-siblings? upper)))
               (ignore-errors (all-genls spec mt)))
         t)))

;; [Clyc] 2027-01-01, RECONSTRUCTED (steps test skscen). The function below
;; had nine stripped calls (8832 to 8835, 8778 to 8781, 10752) and signalled
;; for every literal that names a skolem function, so a forward conclusion
;; about a skolem term was lost with a swallowed error: the server concludes
;; (#$isa (SKF-1 A) Person) from the skolem function's #$resultIsa when the
;; term is reified, and Clyc did not. By the port's own notes the first four
;; tested whether the argument place is evaluatable and the next four
;; whether it is opaque; the last took the formula of a NART. ASSUMPTION for
;; the first: the place of an evaluatable relation's argument is never
;; skipped here (the function is NIL), since no helper of that name came
;; with the port; the opaque test is OPAQUE-ARG?.
(defun clyc-skolem-check-skips-arg? (relation argnum)
  (declare (ignore relation argnum))
  nil)

(defun non-editable-skolem-reference? (object)
  "[Cyc] Return term or nil; term is object or a component of object that
is returned iff that component has a variable within the scope of
a skolem as a functor."
  (cond
    ((and (constant-p object)
          (fast-reified-skolem? object))
     object)
    ((el-formula-p object)
     (when (formula-find-if #'fast-reified-skolem? object t)
       (if (fast-reified-skolem? (nat-functor object))
           (if (closed? object #'cyc-var?)
               (let ((relation (formula-arg0 object))
                     (ans nil))
                 (let ((argnum 0)
                       (args (nat-args object)))
                   (loop while (consp (rest args))
                         for arg = (first args)
                         do (unless (or
                                    (clyc-skolem-check-skips-arg? relation argnum)
                                    (quoted-argument? relation argnum)
                                    (ignore-errors (opaque-arg? object argnum)))
                              (setf ans (non-editable-skolem-reference? arg))
                              (when ans (return-from non-editable-skolem-reference? ans)))
                            (incf argnum)
                            (setf args (rest args)))
                   (unless (or
                            (clyc-skolem-check-skips-arg? relation argnum)
                            (quoted-argument? relation argnum)
                            (ignore-errors (opaque-arg? object argnum)))
                     (setf ans (non-editable-skolem-reference? (first args)))
                     (when ans (return-from non-editable-skolem-reference? ans))
                     (when (rest args)
                       (setf ans (non-editable-skolem-reference? (rest args))))))
                 ans)
               object)
           ;; Skolem in formula but not as functor — iterate all args
           (let ((relation (formula-arg0 object))
                 (ans nil))
             (let ((argnum 0)
                   (args object))
               (loop while (consp (rest args))
                     for arg = (first args)
                     do (unless (or
                                (clyc-skolem-check-skips-arg? relation argnum)
                                (quoted-argument? relation argnum)
                                (ignore-errors (opaque-arg? object argnum)))
                          (setf ans (non-editable-skolem-reference? arg))
                          (when ans (return-from non-editable-skolem-reference? ans)))
                        (incf argnum)
                        (setf args (rest args)))
               (unless (or
                        (clyc-skolem-check-skips-arg? relation argnum)
                        (quoted-argument? relation argnum)
                        (ignore-errors (opaque-arg? object argnum)))
                 (setf ans (non-editable-skolem-reference? (first args)))
                 (when ans (return-from non-editable-skolem-reference? ans))
                 (when (rest args)
                   (setf ans (non-editable-skolem-reference? (rest args))))))
             ans))))
    ((not (null object))
     (non-editable-skolem-reference? (and (nart-p object) (nart-el-formula object))))
    (t nil)))

(defun pred-of-editable-skolem-gaf? (pred)
  (or (member? pred *preds-of-editable-skolem-gafs*)
      (editable-skolem-predicate? pred)
      (bookkeeping-predicate-p pred)))

(defun editable-skolem-predicate? (pred)
  (declare (ignore pred))
  nil)

;; (defun inhibit-cyclic-commutative-in-args? () ...) -- commented declaration, no body
;; (defun except-for-wff? (literal) ...) -- commented declaration, no body
;; (defun tou-mt-ok? (literal mt) ...) -- commented declaration, no body

;; [Clyc] NEW. Whether the number or string TERM cannot be an instance of
;; COLLECTION: no definition admits it there, and either a definition of the
;; collection rejects it or the collection is disjoint with one whose
;; definition admits it.
(defun clyc-non-fort-isa-excluded? (v-term collection mt)
  (and (not (ignore-errors (defns-admit? collection v-term)))
       (or (ignore-errors (defns-reject? collection v-term mt))
           (some (lambda (col)
                   (ignore-errors (disjoint-with? col collection mt)))
                 (ignore-errors (defn-collections-admitting v-term))))
       t))

(defun wff-wrt-literal-idiosyncrasies? (literal mt)
  (if (enforce-literal-idiosyncrasies?)
      (let ((pred (literal-predicate literal)))
        ;; [Clyc] The four special tests were stripped (7992, 8098, 31087,
        ;; 31088): #$exceptFor, #$termOfUnit (likely that its microtheory is
        ;; right) and the two commutativity predicates. ASSUMPTION: accepted;
        ;; before, a sentence with any of these predicates could not be asserted
        ;; when this check was on.
        (cond ((eq pred #$termOfUnit)
               ;; [Clyc] fitted to the server, which refuses
               ;; (#$termOfUnit #$Dog 5), (#$termOfUnit #$Dog #$Dog) and
               ;; their negations: the first argument must be a function
               ;; term (or a variable) and the second a formula
               (let* ((atom (if (el-negation-p literal) (second literal) literal))
                      (arg1 (formula-arg atom 1))
                      (arg2 (formula-arg atom 2)))
                 (flet ((function-term? (x)
                          (or (el-var? x) (hl-variable-p x) (nart-p x)
                              (and (consp x)
                                   (or (el-var? (first x))
                                       (and (fort-p (first x))
                                            (ignore-errors (reifiable-function-p (first x)))))))))
                   (and (function-term? arg1) (function-term? arg2)))))
              ((and (eq pred #$isa) (not (el-negation-p literal)))
               ;; [Clyc] fitted to the server. It refuses (#$isa 5 #$Dog) and
               ;; (#$isa "q" C) when C has a necessary definition that "q"
               ;; fails, and accepts (#$isa 7 C) for a new collection C with
               ;; no definition that rejects 7 (declscen). So a number or
               ;; string may be an instance of a collection unless a
               ;; definition of the collection rejects it or the collection
               ;; is disjoint with one whose definition admits it.
               (let ((arg1 (formula-arg literal 1))
                     (arg2 (formula-arg literal 2)))
                 (or (not (or (numberp arg1) (stringp arg1)))
                     (not (fort-p arg2))
                     (not (clyc-non-fort-isa-excluded? arg1 arg2 mt)))))
              ;; [Clyc] was a stripped test (31087 or 31088), rebuilt on
              ;; OK-WRT-PARTIAL-COMMUTATIVITY-P, which the documentation of
              ;; *INHIBIT-CYCLIC-COMMUTATIVE-IN-ARGS?* names
              ;; Only when asserting: asked, the server does not affirm
              ;; (#$not (#$commutativeInArgs #$multiplicationUnits 2 3))
              ;; (answers test sampneg2), which would follow if the
              ;; sentence counted as not admitted.
              ((and (member pred (list #$commutativeInArgs #$commutativeInArgsAndRest))
                    *within-assert*
                    *inhibit-cyclic-commutative-in-args?*
                    (not (el-negation-p literal))
                    (not (within-negation?)))
               (or (ok-wrt-partial-commutativity-p
                    (formula-arg literal 1) (rest (formula-args literal)) mt
                    (eq pred #$commutativeInArgsAndRest))
                   (progn (note-wff-violation
                           (list :cyclic-commutative-in-args (formula-arg literal 1)
                                 (rest (formula-args literal))))
                          nil)))
              ((member pred (list #$exceptFor #$commutativeInArgs
                                  #$commutativeInArgsAndRest))
               t)
              ((and (fort-p pred) (not (el-negation-p literal))
                    (clyc-mixed-inter-arg-violation literal mt))
               (note-wff-violation (clyc-mixed-inter-arg-violation literal mt))
               nil)
              (t t)))
      t))

;; [Clyc] NEW 2026-12-28 (steps test macfam2). The inter-argument constraints
;; that mix #$isa and #$genls are not in the LarKC code at all, and the
;; server enforces them on an assert and in #$admittedSentence:
;;   (#$interArgIsaGenlI-D P IND DEP): when argument I is an instance of IND,
;;     argument D must be a spec of DEP;
;;   (#$interArgGenlIsaI-D P IND DEP): when argument I is a spec of IND,
;;     argument D must be known to be an instance of DEP (a constant with no
;;     such #$isa is refused).
;; (It does not enforce #$interArgGenl1-2: every pair was accepted.)
(defparameter *clyc-mixed-inter-arg-constraints*
  (list (list #$interArgIsaGenl1-2 :isa-genl 1 2)
        (list #$interArgIsaGenl2-1 :isa-genl 2 1)
        (list #$interArgIsaGenl3-2 :isa-genl 3 2)
        (list #$interArgIsaGenl2-3 :isa-genl 2 3)
        (list #$interArgGenlIsa2-1 :genl-isa 2 1)))

(defun clyc-mixed-inter-arg-violation (literal mt)
  "[Clyc] NIL, or a note of the mixed inter-argument constraint LITERAL breaks."
  (let ((pred (literal-predicate literal))
        (args (formula-args literal)))
    (when (and (fort-p pred)
               ;; nearly no predicate has one: look only when a fact is there
               (some (lambda (entry)
                       (plusp (or (ignore-errors (num-gaf-arg-index pred 1 (first entry))) 0)))
                     *clyc-mixed-inter-arg-constraints*))
      (let* ((*mt* (update-inference-mt-relevance-mt mt))
             (*relevant-mt-function* (update-inference-mt-relevance-function mt))
             (*relevant-mts* (update-inference-mt-relevance-mt-list mt)))
        (dolist (entry *clyc-mixed-inter-arg-constraints*)
          (destructuring-bind (constraint kind ind-argnum dep-argnum) entry
            (let ((ind (nth (1- ind-argnum) args))
                  (dep (nth (1- dep-argnum) args)))
              (when (and (fort-p ind) dep (not (el-var? dep)) (not (hl-variable-p dep)))
                (dolist (assertion (ignore-errors (gather-gaf-arg-index pred 1 constraint)))
                  (when (and (assertion-has-truth assertion :true)
                             (relevant-mt? (assertion-mt assertion)))
                    (let ((ind-col (gaf-arg2 assertion))
                          (dep-col (gaf-arg3 assertion)))
                      (when (and (fort-p ind-col) (fort-p dep-col)
                                 (if (eq kind :isa-genl)
                                     (and (ignore-errors (isa? ind ind-col))
                                          (not (and (fort-p dep) (ignore-errors (genl? dep dep-col)))))
                                     (and (ignore-errors (genl? ind ind-col))
                                          (not (and (fort-p dep) (ignore-errors (isa? dep dep-col)))))))
                        (return-from clyc-mixed-inter-arg-violation
                          (list :mal-mixed-inter-arg pred constraint ind dep ind-col dep-col))))))))))))
    nil))

(defun semantically-wf-non-atomic-sentence? (nasent mt)
  (and (semantically-wf-sentence? nasent mt)
       (all-subsentences-semantically-wf? nasent mt)))

(defun all-subsentences-semantically-wf? (nasent mt)
  "[Cyc] Checks whether all subsentences (passing through sentential relations)
of the non-atomic sentence NASENT are semantically well-formed."
  (let ((wff? t)
        (truth-function (sentence-truth-function nasent)))
    (cond
      ((cycl-logical-operator-p truth-function)
       (let ((argnum 0))
         (dolist (subsentence (formula-args nasent :ignore))
           (incf argnum)
           (unless (subsentence-semantically-wf? nasent subsentence argnum mt)
             (setf wff? nil)))))
      ;; missing-larkc 30062 — likely cycl-quantifier-p check
      ;; [Clyc] was (missing-larkc 30062). No sentence with a quantifier
      ;; inside a logical operator passed this check.
      ((cyc-const-quantifier-p truth-function)
       (let ((subsentence (quantified-sub-sentence nasent))
             (argnum (quantified-sub-sentence-argnum nasent)))
         (unless (subsentence-semantically-wf? nasent subsentence argnum mt)
           (setf wff? nil))))
      ;; [Clyc] 2026-12-29: a bounded existential quantifier that is not one
      ;; of the three predefined ones, such as #$thereExistRange (steps test
      ;; scopefam): the sentence it scopes is its last argument. The server
      ;; finds such a sentence well formed; here it fell through to the error.
      ((and (user-defined-bounded-existential-operator-p truth-function)
            (consp (formula-args nasent :ignore)))
       (let* ((args (formula-args nasent :ignore))
              (argnum (length args))
              (subsentence (car (last args))))
         (unless (subsentence-semantically-wf? nasent subsentence argnum mt)
           (setf wff? nil))))
      (t
       (error "Got an unexpected sentential relation ~s in ~s"
              truth-function nasent)))
    wff?))

(defun subsentence-semantically-wf? (nasent subsentence argnum mt)
  (let ((wff? t)
        (truth-function (sentence-truth-function nasent)))
    (let* ((*within-negation?* (at-within-negation? truth-function argnum))
           (*within-disjunction?* (at-within-disjunct? nasent argnum))
           (*appraising-disjunct?* (appraising-disjunct? nasent mt)))
      (unless (wff-done? wff?)
        (unless (wff-elf-int? subsentence mt)
          (setf wff? nil))))
    wff?))

(defun semantically-wf-sentence? (sentence mt)
  ;; [Clyc] The original had a separate, stripped function (8097) for the case
  ;; where every microtheory is relevant. The ordinary one is used for both:
  ;; the checks it makes follow the relevance that is bound.
  (memoized-semantically-wf-sentence? sentence mt))

;; (defun semantically-wf-sentence-in-any-mt? (sentence) ...) -- commented declaration, no body

(defun-memoized memoized-semantically-wf-sentence? (sentence mt) (:test equal)
  (not (mal-arg-types? sentence mt)))

(defun mal-arity? (formula)
  (when (null *check-arity?*)
    (return-from mal-arity? nil))
  (let ((operator (formula-operator formula)))
    (cond ((cycl-variable-p operator) nil)
          ((note-wff-violation?) (mal-arity-int? formula))
          ((sequence-var formula) (mal-arity-int? formula))
          (t (let ((actual-arity (expression-arity formula)))
               (mal-actual-arity-cached? operator actual-arity))))))

;; Variables (init phase)

;; (defun remove-mal-actual-arity-cached? (operator actual-arity) ...) -- commented declaration, no body

(defun-cached mal-actual-arity-cached? (operator actual-arity)
    (:capacity 256 :test equal :clear-when :hl-store-modified)
  (let* ((args (make-list actual-arity :initial-element :term))
         (formula (make-formula operator args)))
    (mal-arity-int? formula)))

(defun mal-arity-int? (formula)
  (let ((relation (reify-when-closed-naut (formula-operator formula)))
        (mal? nil))
    (when (or (fort-p relation)
              (kappa-predicate-p relation)
              (lambda-function-p relation))
      (if (variable-arity? relation)
          (setf mal? (mal-variable-arity? formula))
          (setf mal? (mal-fixed-arity? formula))))
    mal?))

(defun mal-fixed-arity? (formula)
  "[Cyc] Does FORMULA, with fixed-arity relation arg0, comply with applicable arity constraints?"
  (let* ((relation (reify-when-closed-naut (formula-arg0 formula)))
         (v-arity (arity relation))
         (mal? nil))
    (cond
      ((null v-arity)
       (unless (and *relax-type-restrictions-for-nats*
                    (within-forward-inference?)
                    (nart-p relation))
         ;; [Clyc] was (missing-larkc 6874), probably a test that lets an
         ;; unknown arity pass; nothing passes, so a fixed-arity relation
         ;; with no #$arity makes the formula ill-formed. Reached by
         ;; (#$evaluate ?X (#$SubLFormatFn ...)).
         (unless nil
           ;; [Clyc] was stripped (8012); the note's shape is an assumption
           (note-wff-violation (list :missing-arity))
           (setf mal? t))))
      ((not (cyc-non-negative-integer v-arity))
       ;; [Clyc] was stripped (8013); the note's shape is an assumption
       (note-wff-violation (list :mal-arity))
       (setf mal? t))
      ((sequence-var formula)
       (unless (<= (expression-arity formula :ignore) v-arity)
         ;; [Clyc] was stripped (8014); the note has the server's shape (api6)
         (note-wff-violation (arity-violation-note #$arity (formula-arg0 formula) v-arity formula))
         (setf mal? t)))
      ((not (= v-arity (expression-arity formula)))
       ;; [Clyc] was stripped (8015); the note has the server's shape (api6)
       (note-wff-violation (arity-violation-note #$arity (formula-arg0 formula) v-arity formula))
       (setf mal? t))
      (t (setf mal? nil)))
    mal?))

;; [Clyc] (:VIOLATED-ARITY #$arity RELN N FORMULA (:WFF-ORIGINAL-FORMULA ...)
;; (:WFF-FORMULA ...)), as the server's why-not-wff gives it.
(defun arity-violation-note (pred relation number formula)
  (list* :violated-arity pred relation number formula
         (ignore-errors (wff-violation-verbose-data))))

(defun mal-variable-arity? (formula)
  "[Cyc] Does FORMULA, with variable-arity relation arg0, comply with applicable arity constraints?"
  (let ((relation (formula-arg0 formula))
        (v-arity (expression-arity formula :ignore))
        (mal? nil))
    (let ((arity-min (arity-min relation))
          (arity-max (arity-max relation)))
      (when arity-min
        (cond
          ((not (cyc-non-negative-integer arity-min))
           ;; [Clyc] was stripped (8016); the note's shape is an assumption
           (note-wff-violation (list :mal-arity))
           (setf mal? t))
          ((and (not (>= v-arity arity-min))
                (null (sequence-var formula)))
           ;; [Clyc] was stripped (8017); the shape of the fixed-arity note
           (note-wff-violation (arity-violation-note #$arityMin relation arity-min formula))
           (setf mal? t))))
      (when arity-max
        (cond
          ((not (cyc-non-negative-integer arity-max))
           ;; [Clyc] was stripped (8018); the note's shape is an assumption
           (note-wff-violation (list :mal-arity))
           (setf mal? t))
          ((not (<= v-arity arity-max))
           ;; [Clyc] was stripped (8019); the shape of the fixed-arity note
           (note-wff-violation (arity-violation-note #$arityMax relation arity-max formula))
           (setf mal? t)))))
    mal?))

(defun mal-arg-types? (formula &optional mt)
  (when (or (wff-check-args?)
            (not (atomic-sentence? formula))
            (ist-sentence-p formula))
    (let ((wff? nil))
      (reset-semantic-violations)
      (setf wff? (wff-wrt-arg-types? formula mt))
      (unless wff?
        (note-wff-violations (semantic-violations)))
      (not wff?))))

(defun wff-wrt-arg-types? (formula &optional mt)
  (formula-args-ok-wrt-type? formula mt))

;; (defun wff-coherent? (formula &optional mt) ...) -- commented declaration, no body
;; (defun wff-incoherent? (formula &optional mt) ...) -- commented declaration, no body
;; (defun elf-incoherent? (formula) ...) -- commented declaration, no body
;; (defun cnf-incoherent? (formula &optional mt) ...) -- commented declaration, no body
;; (defun kwt-wff? (formula &optional mt) ...) -- commented declaration, no body
;; (defun gat-wff? (formula &optional mt) ...) -- commented declaration, no body
;; (defun el-formula-ok? (formula &optional mt) ...) -- commented declaration, no body
;; (defun formula-ok? (formula &optional mt) ...) -- commented declaration, no body
;; (defun el-query-ok? (formula &optional mt) ...) -- commented declaration, no body
;; (defun query-ok? (formula &optional mt) ...) -- commented declaration, no body
;; (defun why-not-query-ok (formula &optional mt) ...) -- commented declaration, no body
;; (defun el-wft-fast? (term &optional mt) ...) -- commented declaration, no body
;; (defun el-wft-fast-in-mt? (term mt) ...) -- commented declaration, no body
;; (defun el-wft? (term &optional mt properties) ...) -- commented declaration, no body
;; (defun el-wfe? (term &optional mt properties) ...) -- commented declaration, no body
;; (defun wfe? (term &optional mt) ...) -- commented declaration, no body
;; (defun wfe-int? (term) ...) -- commented declaration, no body
;; (defun wff-note (format-string arg1 &optional arg2 arg3 arg4 arg5 arg6) ...) -- commented declaration, no body
;; (defun wff-error (format-string arg1 &optional arg2 arg3 arg4 arg5 arg6) ...) -- commented declaration, no body
;; (defun wff-cerror (continue-string format-string arg1 &optional arg2 arg3 arg4 arg5 arg6) ...) -- commented declaration, no body
;; (defun wff-warn (format-string arg1 &optional arg2 arg3 arg4 arg5 arg6) ...) -- commented declaration, no body

;; Variables (init phase)

(defvar *wff-trace-level* 1)

;; commented declareFunction, but body present in Java — ported for reference
(defun* wff-suggestions () (:inline t)
  *wff-suggestions*)

(defun* reset-wff-suggestions () (:inline t)
  (setf *wff-suggestions* nil))

(defun* provide-wff-suggestions? () (:inline t)
  *provide-wff-suggestions?*)

;; (defun note-wff-suggestion (suggestion) ...) -- commented declaration, no body
;; (defun note-wff-suggestions (suggestions) ...) -- commented declaration, no body

;; commented declareFunction, but body present in Java — ported for reference
(defun how-make-wff? (sentence &optional mt)
  (if (el-wff? sentence mt)
      #$True
      (wff-suggestions)))

;; (defun how-make-wft (term &optional mt) ...) -- commented declaration, no body

;; commented declareFunction, but body present in Java — ported for reference
(defun explanation-of-wff-suggestion (sentence &optional mt (suggestions (how-make-wff? sentence mt)))
  (let ((answer nil))
    (dolist (suggestion suggestions)
      (case (first suggestion)
        (:change-mt
         (destructuring-bind (sentence-1 mt-50 accommodating-mts)
             (rest suggestion)
           (cond ((null accommodating-mts))
                 ((not (equal sentence sentence-1)))
                 ((singleton? accommodating-mts)
                  (push (format nil "~%Consider asserting ~%  ~s~%in mt ~s."
                                sentence (first accommodating-mts))
                        answer))
                 (t
                  (push (format nil "~%Consider asserting ~%  ~s~%in one of these mts: ~s."
                                sentence (stringify-terms accommodating-mts ", " ", or "))
                        answer)))))
        (:replace-term
         (destructuring-bind (old-term new-term)
             (rest suggestion)
           (cond ((null new-term))
                 ((equal old-term new-term))
                 (t
                  (push (format nil "~%Consider using term ~%  ~s~%instead of term~%  ~s."
                                new-term old-term)
                        answer)))))
        (:assert
         (destructuring-bind (sentence-1 &optional mt-51)
             (rest suggestion)
           (if mt-51
               (push (format nil "~%Consider asserting ~%  ~s~%  in mt ~s."
                             sentence-1 mt-51)
                     answer)
               (push (format nil "~%Consider asserting ~%  ~s." sentence-1) answer))))
        (:unassert
         (destructuring-bind (sentence-1 &optional mt-52)
             (rest suggestion)
           (if mt-52
               (push (format nil "~%Consider unasserting ~%  ~s~%  in mt ~s."
                             sentence-1 mt-52)
                     answer)
               (push (format nil "~%Consider unasserting ~%  ~s." sentence-1) answer))))
        (otherwise
         (push (format nil "~%No explanation template exists for wff suggestion~%~s." suggestion) answer))))
    (strcat (nreverse answer))))

;; (defun explanation-of-wft-suggestion (term &optional mt suggestions) ...) -- commented declaration, no body

(defun accumulating-el-violations? ()
  (or *accumulating-wff-violations?*
      *accumulating-at-violations?*
      *accumulating-semantic-violations?*))

;; (defun note-arity-violation (formula) ...) -- commented declaration, no body
;; (defun diagnose-el-formula (sentence &optional mt io-mode) ...) -- commented declaration, no body
;; (defun diagnose-el-term (term &optional mt io-mode) ...) -- commented declaration, no body

;; commented declareFunction, but body present in Java — ported for reference
(defun why-not-wff (sentence &optional (mt *mt*) (v-properties nil))
  (check-type v-properties list)
  (do-plist (property _value v-properties)
    (check-type property (satisfies wff-property-p)))
  (let ((result nil))
    (let ((*noting-at-violations?* t)
          (*accumulating-at-violations?* t)
          (*noting-wff-violations?* t)
          (*accumulating-wff-violations?* t)
          (*wff-violations* nil)
          (*check-wff-semantics?* t))
      (with-wff-properties v-properties
        (el-wff? sentence mt)
        (when (hlmt-p mt)
          (unless (wff-violations)
            (possibly-in-mt (mt)
              (simplify-cycl-sentence sentence))))
        (setf result (wff-violations))))
    ;; [Clyc] see CLYC-WHY-NOT-WFT-WITHIN
    (or result
        (and (hlmt-p mt)
             (clyc-why-not-wft-within sentence mt)))))

;; commented declareFunction, but body present in Java — ported for reference
(defun why-not-wff-assert (sentence &optional (mt *mt*) (v-properties nil))
  (check-type v-properties list)
  (do-plist (property _value v-properties)
    (check-type property (satisfies wff-property-p)))
  (let ((result nil))
    (let ((*within-assert* t))
      (with-wff-properties v-properties
        (setf result (why-not-wff sentence mt))))
    result))

;; [Clyc] was declared with no body. RECONSTRUCTED from the server's answers:
;; the violations of the function term TERM itself, its arity first and then
;; the types of its arguments (tools/tests/gap2-forms.txt).
(defun why-not-wft (v-term &optional (mt *mt*) (v-properties nil))
  (declare (ignore v-properties))
  (let ((formula (if (nart-p v-term) (nart-el-formula v-term) v-term))
        (result nil))
    (when (and (consp formula) (fort-p (first formula)))
      (let ((*noting-at-violations?* t)
            (*accumulating-at-violations?* t)
            (*noting-wff-violations?* t)
            (*accumulating-wff-violations?* t)
            (*wff-violations* nil)
            (*check-wff-semantics?* t)
            (*wff-formula* formula)
            (*wff-original-formula* formula))
        (or (ignore-errors (mal-arity? formula))
            (ignore-errors (possibly-in-mt (mt) (mal-arg-types? formula mt))))
        (setf result (wff-violations))))
    result))

;; [Clyc] NEW: the violations of the function terms inside SENTENCE. The
;; sentence-level check refuses a sentence with an ill-typed function term
;; without noting why.
(defun clyc-why-not-wft-within (sentence mt)
  (let ((result nil))
    (labels ((walk (x)
               (when (consp x)
                 (when (and (fort-p (first x)) (ignore-errors (function? (first x))))
                   (dolist (violation (why-not-wft x mt))
                     (pushnew violation result :test #'equal)))
                 ;; the tail may be a sequence variable: (P . ?ARGS)
                 (loop for tail = (rest x) then (cdr tail)
                       while (consp tail)
                       do (walk (car tail))))))
      (when (consp sentence)
        (loop for tail = (rest sentence) then (cdr tail)
              while (consp tail)
              do (walk (car tail)))))
    (nreverse result)))

;; commented declareFunction, but body present in Java — ported for reference
(defun why-not-wff-ask (sentence &optional (mt *mt*) (v-properties nil))
  (check-type v-properties list)
  (do-plist (property _value v-properties)
    (check-type property (satisfies wff-property-p)))
  (let ((result nil))
    (let ((*noting-at-violations?* t)
          (*accumulating-at-violations?* t)
          (*noting-wff-violations?* t)
          (*accumulating-wff-violations?* t)
          (*wff-violations* nil))
      (with-wff-properties v-properties
        (wff-query? sentence mt)
        (setf result (wff-violations))))
    result))

;; (defun cb-why-not-wff (sentence &optional mt) ...) -- commented declaration, no body

(defun* reset-wff-violations () (:inline t)
  (setf *wff-violations* nil))

(defun* wff-violations () (:inline t)
  *wff-violations*)

(defun note-wff-violation? ()
  (and *noting-wff-violations?*
       (or (null (wff-violations))
           *accumulating-wff-violations?*)))

;; commented declareFunction, but body present in Java — ported for reference
(defun note-wff-violation (violation)
  "[Cyc] VIOLATION is a list, the first element of which is a keyword indicating
the type of violation, and the rest provide additional information about the violation."
  (when (wff-debug?)
    (print violation))
  (when (note-wff-violation?)
    (pushnew violation *wff-violations* :test #'equal))
  nil)

(defun note-wff-violations (violations)
  (dolist (violation violations)
    (note-wff-violation violation))
  nil)

;; (defun explain-why-not-wff (sentence &optional mt properties) ...) -- commented declaration, no body
;; (defun explain-why-not-wff-ask (sentence &optional mt properties) ...) -- commented declaration, no body
;; (defun explain-why-not-wff-assert (sentence &optional mt properties) ...) -- commented declaration, no body
;; (defun explain-why-not-wft (term &optional mt properties) ...) -- commented declaration, no body
;; (defun hl-explain-why-not-wff (sentence &optional mt properties) ...) -- commented declaration, no body
;; (defun hl-explain-why-not-wft (term &optional mt properties) ...) -- commented declaration, no body
;; (defun hl-explanation-of-why-not-wff (sentence &optional mt) ...) -- commented declaration, no body
;; (defun hl-explanation-of-why-not-wft (term &optional mt) ...) -- commented declaration, no body
;; (defun hl-why-not-wff (sentence &optional mt) ...) -- commented declaration, no body
;; (defun hl-why-not-wft (term &optional mt) ...) -- commented declaration, no body
;; (defun explanation-of-why-not-wff (sentence &optional mt properties) ...) -- commented declaration, no body
;; (defun explanation-of-why-not-wff-ask (sentence &optional mt properties) ...) -- commented declaration, no body

(defun explanation-of-why-not-wff-assert (sentence &optional (mt *mt*) (v-properties nil))
  "[Cyc] Gives an explanation of why SENTENCE is not wff to be asserted in MT."
  (check-type v-properties list)
  (do-plist (property _value v-properties)
    (check-type property (satisfies wff-property-p)))
  (let ((io-mode (getf v-properties :io-mode :nl))
        (violations (getf v-properties :violations nil)))
    (explanation-of-why-not-wff-int sentence mt io-mode violations :assert v-properties)))

;; commented declareFunction, but body present in Java — ported for reference
(defun explanation-of-why-not-wff-int (sentence mt io-mode violations wff-context v-properties)
  "[Cyc] WFF-CONTEXT: :ask, :assert, or :default."
  (let ((answer nil))
    (with-wff-properties v-properties
      (unless violations
        (case wff-context
          (:ask (setf violations (why-not-wff-ask sentence mt)))
          (:assert (setf violations (why-not-wff-assert sentence mt)))
          (otherwise (setf violations (why-not-wff sentence mt)))))
      ;; [Clyc] The checker also records each #$defnIff it tried and a
      ;; :not-a-truth-function note; the server shows neither beside a real
      ;; violation, so they are shown only when nothing else was found.
      (let ((main (remove-if (lambda (why-not)
                               (member (violation-type why-not)
                                       '(:iff-defn-rejects :not-a-truth-function)))
                             violations)))
        (when main (setf violations main)))
      (dolist (why-not violations)
        (push (explain-wff-violation why-not io-mode) answer))
      (when (and (wff-suggestions)
                 (provide-wff-suggestions?)
                 (eq io-mode :nl))
        (let ((suggestions (explanation-of-wff-suggestion sentence mt (wff-suggestions))))
          (when suggestions
            (push (format nil "~%~a" suggestions) answer))))
      (setf answer (nreverse answer))
      (when (eq :nl io-mode)
        (setf answer (strcat answer))))
    answer))

;; (defun explanation-of-why-not-wft (term &optional mt properties) ...) -- commented declaration, no body
;; (defun explain-wff-violations (&optional io-mode) ...) -- commented declaration, no body
;; (defun explain-wff-violation-with-cycl-sentence (violation sentence) ...) -- commented declaration, no body
;; (defun explain-wft-violation-with-cycl-sentence (violation term) ...) -- commented declaration, no body

;; commented declareFunction, but body present in Java — ported for reference
(defun explain-wff-violation (why-not &optional (io-mode :nl))
  (check-type why-not (satisfies wff-violation-p))
  (when why-not
    (let ((explanation-function (wff-violation-explanation-function (violation-type why-not))))
      (if explanation-function
          (funcall explanation-function why-not io-mode)
          (or (clyc-explain-wff-violation why-not)
              (format nil "~%No explanation template exists for wff error~%~s." why-not))))))

;; [Clyc] NEW. The release declares no wff violation modules, so no violation
;; had an explanation function. These give the 4.0 server's wording for the
;; commonest kinds.
(defun clyc-wff-term-string (object)
  (let ((*print-pretty* nil))
    (if (nart-p object)
        (format nil "#<~s>" (nart-el-formula object))
        (prin1-to-string object))))

(defun clyc-explain-wff-violation (why-not)
  (let ((via (second (find-if (lambda (item)
                                (and (consp item)
                                     (member (first item) '(:via-genl-pred :via-genl-inverse))))
                              why-not))))
    (flet ((arg-violation (wording)
             (destructuring-bind (v-term relation argnum collection mt &rest ignore) (rest why-not)
               (declare (ignore ignore))
               (format nil "Term ~a ~a ~a~%applicable to argument ~a of relation ~a~%~@[(via ~a)~%~]in mt ~a.~%"
                       (clyc-wff-term-string v-term) wording (clyc-wff-term-string collection)
                       argnum (clyc-wff-term-string relation)
                       (and via (clyc-wff-term-string via))
                       (clyc-wff-term-string mt)))))
      (ignore-errors
       (case (violation-type why-not)
         (:mal-arg-wrt-arg-isa (arg-violation "violates arg-isa"))
         (:mal-arg-wrt-arg-genl (arg-violation "violates arg-genl"))
         (:mal-arg-wrt-arg-not-isa-disjoint (arg-violation "is isa-disjoint with arg-isa"))
         (:mal-arg-wrt-arg-not-genl-disjoint (arg-violation "is genl-disjoint with arg-genl"))
         (:violated-arity
          (format nil "The ~a of ~a is ~a.~%" (clyc-wff-term-string (second why-not))
                  (clyc-wff-term-string (third why-not)) (fourth why-not)))
         (:iff-defn-rejects
          (format nil "Term ~a~%violates #$defnIff ~s~%of collection ~a.~%"
                  (clyc-wff-term-string (second why-not)) (string (fourth why-not))
                  (clyc-wff-term-string (third why-not))))
         ;; [Clyc] 2026-12-29 (forms test apiform): the server's wording
         (:not-a-truth-function
          (format nil "Did not recognize ~a as a truth function (predicate, quantifier, or logical operator).~%"
                  (clyc-wff-term-string (second why-not))))
         (:not-an-el-formula
          (format nil "~a is not an EL formula, and is not #$True, #$False, or an EL variable.~%"
                  (if (stringp (second why-not))
                      (second why-not)
                      (clyc-wff-term-string (second why-not)))))
         (:clyc-tautology-by-literal
          (format nil "Formula simplifies to a tautology due to literal ~%~s being both a pos and neg lit."
                  (second why-not))))))))

;; (defun coherence-violations () ...) -- commented declaration, no body
;; (defun why-not-coherent (formula &optional mt) ...) -- commented declaration, no body
;; (defun reset-coherence-violations () ...) -- commented declaration, no body
;; (defun note-coherence-violation (violation) ...) -- commented declaration, no body

;; Setup phase

(register-cyc-api-function 'el-wff-syntax? '(sentence &optional mt)
  "Is SENTENCE well-formed wrt syntax?" nil '(booleanp))
(note-memoized-function 'memoized-syntactically-wf-formula?)
;; note-memoized-function for memoized-semantically-wf-literal? and
;; memoized-semantically-wf-sentence? are generated by their defun-memoized forms
;; note-globally-cached-function for mal-actual-arity-cached? is generated by its defun-cached form
(register-cyc-api-function 'el-formula-ok? '(formula &optional mt)
  "Is FORMULA a well-formed el formula?" '((formula listp)) '(booleanp))
(register-cyc-api-function 'el-query-ok? '(formula &optional mt)
  "Is FORMULA a well-formed el query?" '((formula listp)) '(booleanp))
(register-cyc-api-function 'diagnose-el-formula '(sentence &optional mt (io-mode :nl))
  "Identify how el sentence SENTENCE fails syntactic or semantic constraints"
  '((sentence listp)) nil)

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

;;; Functions follow declare_cyc_kernel_file ordering.

;; (defun cyc-create-new-permanent (name) ...) -- active declareFunction, no body

(defun cyc-create-new-ephemeral (name)
  "[Cyc] Creates a new constant with name NAME, but makes
   no effort to synchronize its external ID with
   other Cyc images.  This is intended for constants
   that will not be transmitted to other Cyc images."
  ;; [Clyc] 2026-12-30 (illops2): NIL for what is no name, as on the server;
  ;; it was a type error.
  (unless (new-constant-name-spec-p name)
    (return-from cyc-create-new-ephemeral nil))
  (cyc-create name (make-constant-external-id)))

(defun cyc-create (name external-id)
  "[Cyc] Create a new constant with id EXTERNAL-ID.
   If NAME is anything other than :unnamed,
   the new constant will be given the name NAME."
  (declare (type (satisfies new-constant-name-spec-p) name)
           (type (or null (satisfies constant-external-id-p)) external-id))
  ;; [Clyc] WITH-KB-JOURNAL-ENTRY here and below records the change; see
  ;; kb-journal.lisp.
  (with-kb-journal-entry (result (list :create
                                       (constant-name result)
                                       (guid-to-string (constant-external-id result))))
    (setf result (fi-create-int name external-id))
    (perform-constant-bookkeeping result)))

;; (defun cyc-find-or-create (name external-id) ...) -- active declareFunction, no body
;; (defun cyc-find-or-create-new-permanent (name) ...) -- active declareFunction, no body
;; (defun cyc-rename (constant name) ...) -- active declareFunction, no body
;; (defun cyc-recreate (constant) ...) -- active declareFunction, no body
;; [Clyc] was declared without a body and stood in as "always true". Written
;; from the server's answers: :unnamed, or a string of at least two of the
;; characters a constant name may have (ASCII letters and digits, - _ :).
(defun new-constant-name-spec-p (object)
  (or (eq object :unnamed)
      (and (stringp object)
           (valid-constant-name-p object)
           (every (lambda (char) (< (char-code char) 128)) object)
           t)))

;; [Clyc] A term that depends on another goes with it, as on the server
;; (steps-test.sh hookfam): X of (#$termDependsOn X FORT) and of
;; (#$definingMt X FORT), in any microtheory.  The KB names the hook
;; REMOVE-DEPENDENT-TERM for these predicates; it is not in LarKC.
;; ASSUMPTION: only killing FORT does this, not removing the fact.
(defun terms-depending-on (fort)
  (let ((result nil)
        (*mt* #$EverythingPSC)
        (*relevant-mt-function* #'relevant-mt-is-everything))
    (dolist (pred (list #$termDependsOn #$definingMt))
      (dolist (assertion (ignore-errors (gather-gaf-arg-index fort 2 pred)))
        (when (and (valid-assertion assertion)
                   (eq :true (assertion-truth assertion)))
          (let ((dependent (gaf-arg assertion 1)))
            (when (and (fort-p dependent) (not (eq dependent fort)))
              (pushnew dependent result))))))
    result))

(defun cyc-kill (fort)
  "[Cyc] Kill FORT and all its uses from the KB.  If FORT is a microtheory, all assertions
   in that microtheory are removed."
  ;; [Clyc] nothing to kill (a name that FIND-CONSTANT did not find) is NIL
  ;; on the server, not an error
  (when (null fort) (return-from cyc-kill nil))
  ;; [Clyc] 2026-12-30 (forms test illops2): a function term written out is
  ;; its stored term, as on the server ((cyc-kill '(#$JuvenileFn #$Dog)) is
  ;; T there); it reached stripped code (missing-larkc 10341).
  (when (consp fort)
    (setf fort (ignore-errors (find-nart fort)))
    (when (null fort) (return-from cyc-kill nil)))
  (check-type fort (satisfies fort-p))
  (let ((journal-term (ignore-errors (kb-journal-term fort))))
    (with-kb-journal-entry (result (list :kill journal-term))
      (let ((dependents (terms-depending-on fort)))
        (setf result (fi-kill-int fort))
        (dolist (dependent dependents)
          (when (ignore-errors (valid-fort? dependent))
            (cyc-kill dependent))))
      (skolem-table-sweep))))

;; (defun cyc-rewrite (source-fort target-fort) ...) -- active declareFunction, no body
;; (defun cyc-merge (kill-fort keep-fort) ...) -- active declareFunction, no body
;; (defun assert-properties-p (object) ...) -- active declareFunction, no body

(defun get-assert-property (properties indicator &optional default)
  (getf properties indicator default))

;; [Clyc] Exceptions to a rule. NEW: the canonicalizer's part for
;; #$exceptWhen and #$exceptFor is not in LarKC. The server stores
;; (#$exceptWhen P RULE) as a rule from P to
;; (#$abnormal (#$TheList <the rule's variables>) <the rule assertion>), and
;; (#$exceptFor TERM RULE), for a rule with one variable, as the fact
;; (#$abnormal (#$TheList TERM) <the rule assertion>). RULE must already be
;; asserted in the microtheory, and P names the rule's variables as the rule
;; itself does. The inference harness (abnormal.lisp) then drops a proof
;; that uses the rule for values it can prove abnormal.
(defun clyc-disjunctive-condition? (sentence positive?)
  "Whether SENTENCE, read as true when POSITIVE? and as false otherwise, has a
disjunction among its logical operators: an #$or, an #$implies, an #$xor or
an #$equiv where it is to hold, an #$and where it is not."
  (and (consp sentence) (proper-list-p sentence)
       (let ((operator (first sentence)))
         (cond ((eq operator #$not)
                (clyc-disjunctive-condition? (second sentence) (not positive?)))
               ((eq operator #$and)
                (or (and (not positive?) (cddr sentence) t)
                    (some (lambda (part) (clyc-disjunctive-condition? part positive?))
                          (rest sentence))))
               ((eq operator #$or)
                (or (and positive? (cddr sentence) t)
                    (some (lambda (part) (clyc-disjunctive-condition? part positive?))
                          (rest sentence))))
               ((eq operator #$implies) positive?)
               ((member operator (list #$xor #$equiv)) t)
               (t nil)))))

(defun exception-sentence-translation (sentence mt)
  "The #$abnormal sentence that SENTENCE, an #$exceptWhen or #$exceptFor,
stands for; NIL for any other sentence or when its rule is not in MT."
  (when (and (consp sentence)
             (member (car sentence) (list #$exceptWhen #$exceptFor #$pragmaticRequirement))
             (proper-list-p sentence)
             (= 3 (length sentence)))
    (let* ((rule-sentence (third sentence))
           (rule (if (assertion-p rule-sentence)
                     rule-sentence
                     ;; [Clyc] the rule may be written (#$ist MT rule)
                     (multiple-value-bind (inner inner-mt) (unwrap-if-ist rule-sentence mt)
                       ;; [Clyc] 2027-01-01 (random scenarios): a sentence
                       ;; stored as several rules, (#$implies (#$or (P ?X)
                       ;; (Q ?X)) (R ?X)), names no one rule, and the server
                       ;; refuses an exception to it. Here the exception
                       ;; went to one of the two.
                       (and (not (cdr (ignore-errors (find-assertions-cycl inner inner-mt))))
                            (ignore-errors (find-assertion-cycl inner inner-mt)))))))
      (when (and (assertion-p rule) (rule-assertion? rule))
        (let ((variables (mapcar (lambda (name) (intern (string-upcase name) :clyc))
                                 (assertion-variable-names rule))))
          (cond ((eq (car sentence) #$exceptWhen)
                 (list #$implies (second sentence)
                       (list #$abnormal (cons #$TheList variables) rule)))
                ;; [Clyc] (#$pragmaticRequirement COND RULE) likewise, as a
                ;; rule from COND to #$meetsPragmaticRequirement (ctlfam);
                ;; RULE-BINDINGS-ABNORMAL? then asks COND for each use
                ((eq (car sentence) #$pragmaticRequirement)
                 (list #$implies (second sentence)
                       (list #$meetsPragmaticRequirement (cons #$TheList variables) rule)))
                ((= 1 (length variables))
                 (list #$abnormal (list #$TheList (second sentence)) rule))))))))

;; [Clyc] A #$termOfUnit fact belongs to its function term: the system makes
;; it with the term and removes it with the term. The server refuses to
;; assert one, well formed or not. It does let one be unasserted, which takes
;; part of what is known of the term with it; here that is refused as well
;; (removing the fact removes the term and everything said about it).
(defun term-of-unit-gaf-sentence? (sentence)
  (let ((atom (if (and (consp sentence) (eq (first sentence) #$not) (consp (second sentence)))
                  (second sentence)
                  sentence)))
    (and (consp atom) (eq (first atom) #$termOfUnit))))

;; [Clyc] Three kinds of sentence are not stored but acted on, as the server
;; does (steps-test.sh storfam).  Their HL storage modules (ist,
;; assertion-direction, constant-name) have no bodies in LarKC.
;; - (#$assertionDirection S D): the assertions with sentence S, which may be
;;   an (#$ist MT ...), get direction D.  With :code a fact is no longer
;;   found by lookup, as for the KB's own.
;; - (#$constantName C "name"): C is renamed.
;; - a conjunction with an (#$ist MT ...) among its conjuncts: each conjunct
;;   is asserted on its own.
;; The fourth such module, #$performSubL, would evaluate a form given in a
;; sentence; it is left without code on purpose.
(defun cycl-direction-p (object)
  (and (member object (list #$Forward-AssertionDirection #$Backward-AssertionDirection
                            #$Code-AssertionDirection))
       t))

(defun cycl-direction-keyword (object)
  (cond ((eq object #$Forward-AssertionDirection) :forward)
        ((eq object #$Backward-AssertionDirection) :backward)
        ((eq object #$Code-AssertionDirection) :code)))

(defun assertion-direction-sentence? (sentence)
  (and (consp sentence) (eq (first sentence) #$assertionDirection)
       (= (length sentence) 3)
       (consp (second sentence))
       (cycl-direction-p (third sentence))))

(defun constant-name-sentence? (sentence)
  (and (consp sentence) (eq (first sentence) #$constantName)
       (= (length sentence) 3)
       (constant-p (second sentence))
       (stringp (third sentence))))

(defun conjunction-with-ist? (sentence)
  (and (consp sentence) (eq (first sentence) #$and)
       (some (lambda (conjunct) (and (consp conjunct) (eq (first conjunct) #$ist)))
             (rest sentence))))

;; [Clyc] (#$except S), S a sentence or (#$ist MT sentence): the assertion
;; meant is found and the fact stored is (#$except <assertion>), which is
;; what EXCEPTED-ASSERTION? looks for.  NIL when there is no such assertion.
(defun except-sentence? (sentence)
  ;; also the other one-place predicates of an assertion the server takes
  ;; with the assertion written as a sentence (ctlfam)
  ;; and #$irrelevantAssertion and the two-place #$assertionUtility, whose
  ;; first argument is the assertion (metascen)
  (and (consp sentence)
       (or (and (member (first sentence)
                        (list #$except #$highlyRelevantAssertion #$knownAntecedentRule
                              #$irrelevantAssertion))
                (= (length sentence) 2))
           (and (member (first sentence) (list #$assertionUtility #$assertionUtility-1))
                (= (length sentence) 3)))
       (consp (second sentence))))

(defun except-sentence-translations (sentence mt)
  (multiple-value-bind (inner inner-mt) (unwrap-if-ist (second sentence) mt)
    (mapcar (lambda (assertion) (list* (first sentence) assertion (cddr sentence)))
            (ignore-errors (find-assertions-cycl inner inner-mt)))))

(defun cyc-assert-special? (sentence)
  (or (assertion-direction-sentence? sentence)
      (except-sentence? sentence)
      (conjunction-with-ist? sentence)))

(defun cyc-assert-special (sentence mt properties)
  "The result for a sentence that is acted on, not stored."
  (cond ((assertion-direction-sentence? sentence)
         (multiple-value-bind (inner inner-mt) (unwrap-if-ist (second sentence) mt)
           (let ((assertions (ignore-errors (find-assertions-cycl inner inner-mt)))
                 (direction (cycl-direction-keyword (third sentence))))
             (dolist (assertion assertions)
               (unless (eq (assertion-direction assertion) direction)
                 (tms-change-direction assertion direction)))
             (and assertions t))))
        ((except-sentence? sentence)
         (let ((translations (except-sentence-translations sentence mt))
               (ok t))
           (dolist (translation translations)
             (unless (fi-assert-int translation mt
                                    (get-assert-property properties :strength :default)
                                    (get-assert-property properties :direction))
               (setf ok nil)))
           (and translations ok)))
        ((conjunction-with-ist? sentence)
         (let ((ok t))
           (dolist (conjunct (rest sentence))
             (unless (cyc-assert conjunct mt properties)
               (setf ok nil)))
           ok))))

;; [Clyc] 2026-12-28, steps test lamfam: the server takes an assert whose
;; predicate is a #$Kappa expression, ((#$Kappa (?X ?Y) (q ?Y ?X)) d a) or
;; such a literal inside a rule, and stores the sentence with the arguments
;; put in: (q a d). The code that did it was stripped (SIMPLIFY-KAPPA-ASENT,
;; 10687), and the grammar check refused the sentence before it. Done here
;; at the door, for #$Kappa only: the server does not apply a #$Lambda term
;; inside a sentence.
(defun clyc-apply-kappa-literals (object)
  (cond ((or (atom object) (not (proper-list-p object)))
         object)
        ((and (consp (car object))
              (proper-list-p (car object))
              (eq (caar object) #$Kappa)
              (= 3 (length (car object)))
              (listp (second (car object)))
              (every #'el-var? (second (car object)))
              (= (length (second (car object))) (length (cdr object))))
         (clyc-apply-kappa-literals
          (sublis (mapcar #'cons (second (car object)) (cdr object))
                  (third (car object)))))
        (t (mapcar #'clyc-apply-kappa-literals object))))

(defun cyc-assert (sentence &optional mt properties)
  "[Cyc] Assert SENTENCE in the specified MT.
   properties; :strength el-strength-p (:default or :monotonic)
               :direction direction-p  (:forward or :backward)
   GAF assertion direction defaults to :forward, and rule
   assertion direction defaults to :backward.
   @return booleanp; t iff the assert succeeded.  If the assertion
   already existed, it is considered a success."
  (declare (type (satisfies assert-properties-p) properties))
  ;; [Clyc] 2027-01-01 (random microtheory scenarios jz2, jz3): NIL for a
  ;; microtheory that has been killed, as on the server; the type
  ;; declaration made it an error, which lost the rest of the caller's work.
  ;; Anything else that is no microtheory is an error as before.
  (when (invalid-constant? mt)
    (return-from cyc-assert nil))
  (unless (or (null mt) (possibly-mt-p mt))
    (error "~s is not of type (OR NULL (SATISFIES POSSIBLY-MT-P))" mt))
  ;; [Clyc] 2026-12-30 (illops2): NIL for what is no sentence (a number, a
  ;; string, NIL), as on the server; it was a type error.
  (unless (possibly-sentence-p sentence)
    (return-from cyc-assert nil))
  ;; and for a sentence nested too deep (see CLYC-NESTED-TOO-DEEP?)
  (when (or (clyc-nested-too-deep? sentence) (clyc-nested-too-deep? mt))
    (return-from cyc-assert nil))
  (let* ((strength (get-assert-property properties :strength :default))
         (direction (get-assert-property properties :direction)))
    (multiple-value-bind (right-sentence right-mt)
        (unwrap-if-ist sentence mt)
      (setf right-sentence (clyc-apply-kappa-literals right-sentence))
      (when (term-of-unit-gaf-sentence? right-sentence)
        (return-from cyc-assert nil))
      ;; [Clyc] renaming is journalled as a rename
      (when (constant-name-sentence? right-sentence)
        (return-from cyc-assert
          (or (equal (third right-sentence) (constant-name (second right-sentence)))
              (and (cyc-rename (second right-sentence) (third right-sentence)) t))))
      (with-kb-journal-entry (result (list :assert
                                           (kb-journal-term right-sentence)
                                           (kb-journal-term right-mt)
                                           strength direction))
        ;; [Clyc] a sentence with an existential gets a skolem function
        ;; first (see the end of skolems.lisp), and an exception is stored
        ;; as a sentence about #$abnormal
        (let ((exception (exception-sentence-translation right-sentence right-mt)))
          (setf result (cond ((cyc-assert-special? right-sentence)
                              (cyc-assert-special right-sentence right-mt properties))
                             ;; [Clyc] 2026-12-27: refused, as on the
                             ;; server (see CLYC-POSITIVE-COUNTING-QUANTIFIER)
                             ((clyc-positive-counting-quantifier
                               right-sentence
                               (lambda (part) (and (eq (first part) #$thereExistAtMost)
                                                   (eql (second part) 0))))
                              nil)
                             ;; [Clyc] 2026-12-29: refused, as on the server
                             ;; (steps test pragfam): the condition of a
                             ;; pragmatic requirement must not come to a
                             ;; disjunction. (The stripped half of the
                             ;; postcanonicalizer names the error
                             ;; :disjunct-in-pragmatic-requirement.)
                             ((and (consp right-sentence)
                                   (eq (first right-sentence) #$pragmaticRequirement)
                                   (proper-list-p right-sentence)
                                   (clyc-disjunctive-condition? (second right-sentence) t))
                              nil)
                             ;; [Clyc] 2026-12-29: (#$exceptFor TERM RULE)
                             ;; says something only of a rule with one
                             ;; variable; for any other the server refuses
                             ;; it (steps test excshapes). It was stored as
                             ;; an ordinary fact.
                             ;; The same for a #$pragmaticRequirement on a
                             ;; rule that is not in the KB (network tpb6: a
                             ;; rule that came to a tautology and was never
                             ;; stored).
                             ((and (null exception)
                                   (consp right-sentence)
                                   (member (first right-sentence)
                                           (list #$exceptFor #$pragmaticRequirement)))
                              nil)
                             (exception
                              (fi-assert-int exception right-mt strength direction))
                             ;; [Clyc] 2026-12-28: no skolem function for a
                             ;; sentence that is true by its form
                             ((and (sentence-to-skolemize? right-sentence)
                                   (eq :tautology (clyc-el-truth-by-form right-sentence)))
                              (reset-fi-error-state)
                              (signal-fi-error (list :tautology "Formula ~%  ~S ~%in ~S was a tautology."
                                                     right-sentence right-mt))
                              nil)
                             ((sentence-to-skolemize? right-sentence)
                              (skolem-assert right-sentence right-mt strength direction))
                             (t
                              (fi-assert-int (or (sentence-without-universal-quantifiers right-sentence)
                                                 right-sentence)
                                             right-mt strength direction)))))
        (clyc-fi-error-names-sentence right-sentence)
        (perform-assertion-bookkeeping result)))))

(defun cyc-assert-wff (sentence &optional mt properties)
  "[Cyc] Like @xref CYC-ASSERT, but SENTENCE is assumed well-formed."
  (let ((result nil))
    (let ((*assume-assert-sentence-is-wf?* t))
      (setf result (cyc-assert sentence mt properties)))
    result))

;; [Clyc] NEW 2026-12-28.
(defun clyc-el-propositional-skeleton (sentence)
  "SENTENCE with its quantifiers taken off and each #$equiv written as two
#$implies, for the test below."
  (let ((op (and (consp sentence) (proper-list-p sentence) (car sentence))))
    (cond ((and (member op (list #$forAll #$thereExists)) (= 3 (length sentence)))
           (clyc-el-propositional-skeleton (third sentence)))
          ((and (eq op #$equiv) (= 3 (length sentence)))
           (let ((left (clyc-el-propositional-skeleton (second sentence)))
                 (right (clyc-el-propositional-skeleton (third sentence))))
             (list #$and (list #$implies left right) (list #$implies right left))))
          ((member op (list #$and #$or #$not #$implies))
           (cons op (mapcar #'clyc-el-propositional-skeleton (cdr sentence))))
          (t sentence))))

(defun clyc-el-truth-by-form (sentence)
  "[Clyc] :TAUTOLOGY when every clause of SENTENCE has some literal both
ways, as (implies (and (P ?X) (Q ?X)) (Q ?X)) and (equiv (P ?X) (P ?X)) have;
:CONTRADICTION when that holds of its negation; else NIL. The second value is
a literal that is there both ways."
  (when (consp sentence)
    (let ((skeleton (clyc-el-propositional-skeleton sentence)))
      (flet ((both-ways (clause)
               (find-if (lambda (literal)
                          (member (cons (not (car literal)) (cdr literal)) clause :test #'equal))
                        clause)))
        (dolist (positive? '(t nil) nil)
          (let ((clauses (ignore-errors
                          (funcall 'clyc-el-propositional-clauses skeleton positive?))))
            (when (and clauses (< (length clauses) 200) (every #'both-ways clauses))
              (return (values (if positive? :tautology :contradiction)
                              (cdr (both-ways (first clauses))))))))))))

(defun clyc-fi-error-names-sentence (sentence)
  "[Clyc] The sentence handed to the FI functions has lost its leading
universal quantifiers; an error about a tautology or a contradiction names the
sentence as the caller gave it, as on the server."
  (when (and (consp *fi-error*)
             (member (car *fi-error*) '(:tautology :contradiction :formula-not-well-formed))
             (consp (cddr *fi-error*))
             (equal (third *fi-error*) (sentence-without-universal-quantifiers sentence)))
    (setf *fi-error* (list* (first *fi-error*) (second *fi-error*) sentence (cdddr *fi-error*))))
  nil)

(defun clyc-absent-tautology? (sentence)
  "[Clyc] Whether the unassert just done found nothing and SENTENCE is a
tautology: each of its clauses has some literal both ways, as in
(implies (and (P ?X) (Q ?X)) (Q ?X))."
  (and (consp *fi-warning*)
       (eq :formula-not-in-kb (car *fi-warning*))
       (consp sentence)
       (let ((clauses (ignore-errors (funcall 'clyc-el-propositional-clauses sentence t))))
         (and clauses
              (every (lambda (clause)
                       (some (lambda (literal)
                               (member (cons (not (car literal)) (cdr literal)) clause :test #'equal))
                             clause))
                     clauses)))))

(defun cyc-unassert (sentence &optional mt)
  "[Cyc] Remove the assertions canonicalized from FORMULA in the microtheory MT.
   Return T if the operation succeeded, otherwise return NIL."
  ;; [Clyc] 2026-12-30 (illops2, illops3): NIL for what is no sentence or no
  ;; microtheory, as on the server; each was a type error.
  ;; [Clyc] 2027-01-01 (random index scenarios qz7, qz14, qz16, qz22; steps
  ;; test symindex): T for a sentence that names a term that has been
  ;; killed, as for any sentence that is not in the KB; it was NIL.
  (when (and (consp sentence)
             (or (null mt) (possibly-mt-p mt))
             (tree-find-if #'invalid-constant? sentence))
    (return-from cyc-unassert t))
  (unless (and (or (assertion-p sentence) (possibly-sentence-p sentence))
               (or (null mt) (possibly-mt-p mt)))
    (return-from cyc-unassert nil))
  ;; [Clyc] 2027-01-01: NIL for a sentence with a bare symbol in it (see
  ;; CLYC-SENTENCE-HAS-BARE-SYMBOL?)
  (when (and mt (clyc-bare-symbol-sentence-not-in-kb? sentence mt))
    (return-from cyc-unassert nil))
  ;; [Clyc] An assertion in place of a sentence is taken as its formula in
  ;; its own microtheory: the Java client's unassertMtContents sends the
  ;; assertions it was given. (The server takes it without an error and
  ;; removes nothing.)
  (when (assertion-p sentence)
    (unless (valid-assertion? sentence)
      (return-from cyc-unassert nil))
    (setf mt (assertion-mt sentence)
          sentence (assertion-formula sentence)))
  (multiple-value-bind (right-sentence right-mt)
      (unwrap-if-ist sentence mt)
    (setf right-sentence (clyc-apply-kappa-literals right-sentence))
    (when (term-of-unit-gaf-sentence? right-sentence)
      (return-from cyc-unassert nil))
    (let ((counting-and-absent? nil)
          ;; [Clyc] 2027-01-01 (countforms test unrule1, lost in all112): a
          ;; sentence that is in the KB as it stands is no tautology,
          ;; whatever the canonicalizer makes of it now. After the rule that
          ;; gives every binary relation its arity was unasserted, a rule on
          ;; #$quotedIsa canonicalized to #$True (its predicate had no
          ;; arity), and unasserting it answered NIL though it was removed.
          (was-there? (and (consp right-sentence)
                           (ignore-errors (find-assertion-cycl right-sentence right-mt))
                           t)))
    (with-kb-journal-entry (result (list :unassert
                                         (kb-journal-term right-sentence)
                                         (kb-journal-term right-mt)))
      (setf counting-and-absent?
            (and (consp right-sentence)
                 (clyc-positive-counting-quantifier right-sentence #'identity)
                 (null (ignore-errors (find-assertions-cycl right-sentence right-mt)))))
      (setf result (let ((exception (exception-sentence-translation right-sentence right-mt)))
                     (cond
                       ((except-sentence? right-sentence)
                        (dolist (translation (except-sentence-translations right-sentence right-mt) t)
                          (fi-unassert-int translation right-mt)))
                       (t
                     (if exception
                         (fi-unassert-int exception right-mt)
                         (or (skolem-unassert right-sentence right-mt)
                             (fi-unassert-int (or (sentence-without-universal-quantifiers right-sentence)
                                                  right-sentence)
                                              right-mt)))))))
      ;; [Clyc] The server returns T whatever the sentence: one that is not
      ;; in the KB, one that could not be asserted, one with the wrong
      ;; number of arguments (nine kinds asked). So T here as well.
      ;; 2026-12-27, the one exception found: NIL for a sentence that is not
      ;; in the KB and has a counting quantifier in a positive place.
      ;; And NIL for a tautology, such as the rule (implies (P ?X) (P ?X)),
      ;; which is never stored (steps tests tms1 to tms6).
      ;; 2026-12-28: the server's error for it names the sentence as it was
      ;; given, universal quantifiers included.
      (clyc-fi-error-names-sentence right-sentence)
      ;; and it gives the error for every sentence that is true or false by
      ;; its form, with a quantifier or #$equiv as well (probe of 14
      ;; sentences, notes/kb-editing.md)
      (unless (and (consp *fi-error*)
                   (member (car *fi-error*) '(:tautology :contradiction)))
        ;; [Clyc] 2027-01-01 (random canonicalizer scenarios pz4, pz5):
        ;; also when only the canonicalizer sees it, as for
        ;; (#$xor (P ?X) (P ?X)), which comes to #$False.
        (let ((kind (or (clyc-el-truth-by-form right-sentence)
                        (let ((canonical (and (not was-there?) (ignore-errors
                                          (let ((*clyc-czer-create-narts?* nil))
                                            (declare (special *clyc-czer-create-narts?*))
                                            (canonicalize-cycl right-sentence right-mt))))))
                          (cond ((eq canonical #$True) :tautology)
                                ((eq canonical #$False) :contradiction))))))
          (when kind
            (signal-fi-error (list kind
                                   (if (eq kind :tautology)
                                       "Sentence ~%  ~S ~%in ~S was a tautology."
                                       "Sentence ~%  ~S ~%in ~S was a contradiction.")
                                   right-sentence right-mt)))))
      (setf result (not (or counting-and-absent?
                            (and (consp *fi-error*)
                                 (member (car *fi-error*) '(:tautology :contradiction)))
                            (clyc-absent-tautology? right-sentence))))
      (skolem-table-sweep)))))

;; (defun cyc-edit (old-sentence new-sentence &optional old-mt new-mt properties) ...) -- active declareFunction, no body
;; (defun cyc-add-argument (sentence cycl-supports &optional mt properties verify-supports) ...) -- active declareFunction, no body
;; (defun cyc-remove-argument (sentence cycl-supports &optional mt) ...) -- active declareFunction, no body
;; (defun cyc-remove-all-arguments (sentence &optional mt) ...) -- active declareFunction, no body
;; (defun legacy-query-properties-p (object) ...) -- active declareFunction, no body
;; (defun query-results-p (object) ...) -- active declareFunction, no body
;; (defun cyc-query (sentence &optional mt properties) ...) -- active declareFunction, no body
;; (defun query-success-result-p (object) ...) -- active declareFunction, no body
;; (defun open-query-result-p (object) ...) -- active declareFunction, no body
;; (defun open-query-success-result-p (object) ...) -- active declareFunction, no body
;; (defun closed-query-bindings-p (object) ...) -- active declareFunction, no body
;; (defun closed-query-justified-bindings-p (object) ...) -- active declareFunction, no body
;; (defun closed-query-success-token () ...) -- active declareFunction, no body
;; (defun closed-query-success-token-p (object) ...) -- active declareFunction, no body
;; (defun closed-query-success-result-p (object) ...) -- active declareFunction, no body
;; (defun closed-query-justified-success-result-p (object) ...) -- active declareFunction, no body
;; (defun query-id-p (object) ...) -- active declareFunction, no body
;; (defun cyc-continue-query (&optional query-id properties) ...) -- active declareFunction, no body
;; (defun cyc-tms-reconsider-sentence (sentence &optional mt) ...) -- active declareFunction, no body
;; (defun cyc-tms-reconsider-term (term &optional mt) ...) -- active declareFunction, no body
;; (defun cyc-tms-reconsider-mt (mt) ...) -- active declareFunction, no body
;; (defun cyc-rename-variables (sentence rename-variable-list &optional mt) ...) -- active declareFunction, no body

;;; Init section

(deflexical *closed-query-bindings* nil)
(deflexical *closed-query-success-token* (list *closed-query-bindings*))

;;; Setup section

(register-cyc-api-function 'cyc-create-new-permanent '(name)
  "Creates a new constant with name NAME, gives it a
   permanent unique external ID, and adds the constant
   creation operation to the transcript queue."
  '((name new-constant-name-spec-p))
  '(constant-p))

(register-cyc-api-function 'cyc-create-new-ephemeral '(name)
  "Creates a new constant with name NAME, but makes
   no effort to synchronize its external ID with
   other Cyc images.  This is intended for constants
   that will not be transmitted to other Cyc images."
  '((name new-constant-name-spec-p))
  '(constant-p))

(register-cyc-api-function 'cyc-create '(name external-id)
  "Create a new constant with id EXTERNAL-ID.
   If NAME is anything other than :unnamed,
   the new constant will be given the name NAME."
  '((name new-constant-name-spec-p) (external-id (nil-or constant-external-id-p)))
  '(constant-p))

(register-cyc-api-function 'cyc-find-or-create '(name external-id)
  "Return constant with NAME if it is present.
   If not present, then create constant with NAME, using EXTERNAL-ID if given.
   If EXTERNAL-ID is not given, generate a new one for the new constant."
  '((name valid-constant-name-p) (external-id (nil-or constant-external-id-p)))
  '(constant-p))

(register-cyc-api-function 'cyc-rename '(constant name)
  "Change name of CONSTANT to NAME. Return the constant if no error, otherwise return NIL."
  '((constant constant-p) (name valid-constant-name-p))
  '((nil-or constant-p)))

(register-cyc-api-function 'cyc-recreate '(constant)
  "Doesn't unassert the bookkeeping info,
   but it might actually move it, or change
   its format somehow."
  '((constant constant-p))
  '(constant-p))

(register-cyc-api-function 'cyc-kill '(fort)
  "Kill FORT and all its uses from the KB.  If FORT is a microtheory, all assertions
   in that microtheory are removed."
  '((fort fort-p))
  '(booleanp))

(register-cyc-api-function 'cyc-rewrite '(source-fort target-fort)
  "'moves' all asserted arguments from SOURCE-FORT to TARGET-FORT
   @return fort-p; TARGET-FORT"
  '((source-fort fort-p) (target-fort fort-p))
  '(fort-p))

(register-cyc-api-function 'cyc-merge '(kill-fort keep-fort)
  "Move asserted assertions on KILL-TERM onto KEEP-TERM before killing KILL-TERM.
   @return fort-p; KEEP-FORT"
  '((kill-fort fort-p) (keep-fort fort-p))
  '(fort-p))

(register-cyc-api-function 'cyc-assert '(sentence &optional mt properties)
  "Assert SENTENCE in the specified MT.
   properties; :strength el-strength-p (:default or :monotonic)
               :direction direction-p  (:forward or :backward)
   GAF assertion direction defaults to :forward, and rule
   assertion direction defaults to :backward.
   @return booleanp; t iff the assert succeeded.  If the assertion
   already existed, it is considered a success."
  '((sentence possibly-sentence-p) (mt (nil-or possibly-mt-p)) (properties assert-properties-p))
  '(booleanp))

(register-cyc-api-function 'cyc-unassert '(sentence &optional mt)
  "Remove the assertions canonicalized from FORMULA in the microtheory MT.
   Return T if the operation succeeded, otherwise return NIL."
  '((sentence possibly-sentence-p) (mt (nil-or possibly-mt-p)))
  '(booleanp))

(register-cyc-api-function 'cyc-edit '(old-sentence new-sentence &optional old-mt (new-mt old-mt) properties)
  "Unassert OLD-SENTENCE in OLD-MT, and assert NEW-SENTENCE in the specified NEW-MT.
   @see cyc-unassert and @xref cyc-assert"
  '((old-sentence possibly-sentence-p) (new-sentence possibly-sentence-p) (old-mt (nil-or possibly-mt-p)) (new-mt (nil-or possibly-mt-p)))
  '(booleanp))

(register-cyc-api-function 'cyc-add-argument '(sentence cycl-supports &optional mt properties verify-supports)
  "Tell Cyc to conclude SENTENCE (optionally in MT) based on the list of CYCL-SUPPORTS which should themselves be assertions or
   otherwise valid for support-p. If VERIFY-SUPPORTS is non-nil, then this function will attempt to verify the list of supports
   before making the assertion.
   Properties: :direction :forward or :backward"
  '((sentence possibly-sentence-p) (cycl-supports list-of-cycl-support-p) (mt (nil-or possibly-mt-p)) (properties assert-properties-p) (verify-supports booleanp))
  '(booleanp))

(register-cyc-api-function 'cyc-remove-argument '(sentence cycl-supports &optional mt)
  "Remove the argument for SENTENCE specified by CYCL-SUPPORTS."
  '((sentence possibly-sentence-p) (cycl-supports list-of-cycl-support-p) (mt (nil-or possibly-mt-p)))
  '(booleanp))

(register-cyc-api-function 'cyc-remove-all-arguments '(sentence &optional mt)
  "Remove all arguments for SENTENCE within MT, including both those
   arguments resulting the direct assertion of SENTENCE, and
   those arguments supporting SENTENCE which were derived through inference.
   Return T if successful, otherwise return NIL."
  '((sentence possibly-sentence-p) (mt (nil-or possibly-mt-p)))
  '(booleanp))

(register-cyc-api-function 'cyc-query '(sentence &optional mt properties)
  "Query for bindings for free variables which will satisfy SENTENCE within MT.
   Properties: :backchain NIL or an integer or T
               :number    NIL or an integer
               :time      NIL or an integer
               :depth     NIL or an integer
               :conditional-sentence boolean
   If :backchain is NIL, no backchaining is performed.
   If :backchain is an integer, then at most that many backchaining steps using rules
   are performed.
   If :backchain is T, then inference is performed without limit on the number of
   backchaining steps when searching for bindings.
   If :number is an integer, then at most that number of bindings are returned.
   If :time is an integer, then at most that many seconds are consumed by the search for
   bindings.
   If :depth is an integer, then the inference paths are limited to that number of
   total steps.
   Returns NIL if the operation had an error.  Otherwise returns a (possibly empty)
   binding set.  In the case where the SENTENCE has no free variables,
   the form (NIL), the empty binding set is returned, indicating that the gaf is either
   directly asserted in the KB, or that it can be derived via rules in the KB.
   If it fails to be proven, NIL will be returned.
   The second return value indicates the reason why the query halted.
   If SENTENCE is an implication, or an ist wrapped around an implication,
   and the :conditional-sentence property is non-nil, cyc-query will attempt to
   prove SENTENCE by reductio ad absurdum."
  '((sentence possibly-sentence-p) (mt (nil-or possibly-mt-p)) (properties legacy-query-properties-p))
  '(query-results-p))

(register-obsolete-cyc-api-function 'cyc-continue-query '(continue-inference)
  '(&optional (query-id :last) properties)
  "Continues a query started by @xref cyc-query.
   If QUERY-ID is :last, the most recent query is continued."
  '((query-id query-id-p) (properties legacy-query-properties-p))
  '(query-results-p))

(register-cyc-api-function 'cyc-tms-reconsider-sentence '(sentence &optional mt)
  "Reconsider all arguments for SENTENCE within MT.  Return T if the
   operation succeeded, NIL if there was an error."
  '((sentence possibly-sentence-p) (mt (nil-or possibly-mt-p)))
  '(booleanp))

(register-cyc-api-function 'cyc-rename-variables '(sentence rename-variable-list &optional mt)
  "Rename the variables in SENTENCE by resetting the EL variable names of SENTENCE assertion,
   if it is provably possible to do so without changing the logical intent of SENTENCE.
   @see simple-variable-rename-impossible?
   @return booleanp; T if the operation succeeded, NIL if there was an error."
  '((sentence possibly-sentence-p) (mt (nil-or possibly-mt-p)) (rename-variable-list alist-p))
  '(booleanp))

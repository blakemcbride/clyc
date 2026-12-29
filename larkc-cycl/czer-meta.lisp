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

;; Meta-level canonicalization: finding assertions from EL sentences,
;; handling meta-propositions (propositions about propositions).

;;; Variables

(deflexical *meta-relation-somewhere?-caching-state* nil)
(deflexical *possibly-meta-relation-somewhere?-cached-caching-state* nil)
(deflexical *cached-find-assertions-cycl-caching-state* nil)

;;; Functions — following declare_czer_meta_file() ordering

;; (defun has-exception? (object) ...) -- no body, commented declareFunction
;; (defun accessible-kb-assertions (sentence &optional mt) ...) -- no body, commented declareFunction
;; (defun accessible-kb-assertions? (sentence &optional mt) ...) -- no body, commented declareFunction
;; (defun accessible-assertions-cycl (sentence &optional mt) ...) -- no body, commented declareFunction
;; (defun kb-versions (sentence &optional mt) ...) -- no body, commented declareFunction
;; (defun literal-meta-args (literal &optional mt) ...) -- no body, commented declareFunction
;; (defun el-assertion-spec? (spec &optional mt) ...) -- no body, commented declareFunction
;; (defun el-gaf-assertion-spec? (spec &optional mt) ...) -- no body, commented declareFunction
;; (defun el-rule-assertion-spec? (spec &optional mt) ...) -- no body, commented declareFunction
;; (defun el-asserted-assertion-spec? (spec &optional mt) ...) -- no body, commented declareFunction
;; (defun el-deduced-assertion-spec? (spec &optional mt) ...) -- no body, commented declareFunction
;; (defun el-constrained-assertion-spec? (spec constraint &optional mt) ...) -- no body, commented declareFunction
;; (defun el-nl-semantic-assertion-spec? (spec &optional mt) ...) -- no body, commented declareFunction
;; (defun common-el-sentences? (sentence) ...) -- no body, commented declareFunction
;; (defun meta-predicate? (pred &optional mt) ...) -- no body, commented declareFunction
;; (defun meta-relation? (relation &optional mt) ...) -- no body, commented declareFunction
;; (defun clear-meta-relation-somewhere? () ...) -- no body, commented declareFunction
;; (defun remove-meta-relation-somewhere? (relation) ...) -- no body, commented declareFunction
;; (defun meta-relation-somewhere?-internal (relation) ...) -- no body, commented declareFunction
;; (defun meta-relation-somewhere? (relation) ...) -- no body, commented declareFunction
;; (defun meta-relation-int? (relation &optional mt) ...) -- no body, commented declareFunction
;; (defun sentence-with-meta-predicate? (sentence &optional mt) ...) -- no body, commented declareFunction
;; (defun sentence-with-meta-relation? (sentence &optional mt) ...) -- no body, commented declareFunction
;; (defun possibly-meta-predicate? (pred &optional mt) ...) -- no body, commented declareFunction
;; (defun possibly-meta-relation? (relation &optional mt) ...) -- no body, commented declareFunction
;; (defun possibly-meta-relation-somewhere? (relation) ...) -- no body, commented declareFunction
;; (defun clear-possibly-meta-relation-somewhere?-cached () ...) -- no body, commented declareFunction
;; (defun remove-possibly-meta-relation-somewhere?-cached (relation) ...) -- no body, commented declareFunction
;; (defun possibly-meta-relation-somewhere?-cached-internal (relation) ...) -- no body, commented declareFunction
;; (defun possibly-meta-relation-somewhere?-cached (relation) ...) -- no body, commented declareFunction
;; (defun possibly-meta-relation-int? (relation &optional mt) ...) -- no body, commented declareFunction
;; (defun sentence-with-possibly-meta-predicate? (sentence &optional mt) ...) -- no body, commented declareFunction
;; (defun sentence-with-possibly-meta-relation? (sentence &optional mt) ...) -- no body, commented declareFunction
;; (defun possibly-meta-arg? (relation argnum &optional mt) ...) -- no body, commented declareFunction
;; (defun possibly-but-not-definitely-meta-arg? (relation argnum &optional mt) ...) -- no body, commented declareFunction
;; (defun definitely-meta-arg? (relation argnum &optional mt) ...) -- no body, commented declareFunction

(defun find-assertion-cycl (sentence &optional (mt *mt*))
  "[Cyc] May return an arbitrary assertion if more than one assertion matches SENTENCE."
  (when (or (el-formula-p sentence)
            (kb-assertion? sentence))
    (first (find-kb-assertions sentence mt))))

;; (defun find-unique-assertion-cycl (sentence &optional mt) ...) -- no body, commented declareFunction
;; (defun find-visible-assertion-cycl (sentence &optional mt) ...) -- no body, commented declareFunction

(defun find-kb-assertions (sentence &optional (mt *mt*))
  "[Cyc] Find KB assertions matching SENTENCE in MT."
  (cond
    ((kb-assertion? sentence)
     (list sentence))
    ((mt-designating-literal? sentence)
     ;; [Clyc] RECONSTRUCTED 2026-12-27: the stripped calls 30500 and 30480
     ;; took the designated sentence and microtheory out of the literal; the
     ;; server finds (#$ist M (R A B)) as (R A B) in M (steps test elrt).
     (let ((designated-sentence (designated-sentence sentence))
           (designated-mt (designated-mt sentence)))
       (and designated-sentence
            designated-mt
            (find-kb-assertions designated-sentence designated-mt))))
    (t
     ;; [Clyc] 2026-12-26: a lookup makes no function term (steps test
     ;; fwdnat: (find-assertion-cycl '(#$isa (F "abc" C) C) mt) reified
     ;; the term, and its result types were then drawn).
     (let ((*clyc-czer-create-narts?* nil))
       (or (find-assertions-cycl sentence mt)
           ;; [Clyc] see below
           (find-gaf-assertions-robustly sentence mt)
           ;; [Clyc] The server finds a false fact by the bare sentence too
           ;; (forms test sampas).
           (and (consp sentence)
                (not (eq (first sentence) #$not))
                (find-gaf-assertions-robustly (list #$not sentence) mt))
           ;; [Clyc] see FIND-RULE-ASSERTIONS-ROBUSTLY
           (find-rule-assertions-robustly sentence mt))))))

;;; [Clyc] NEW. The stored KB has rules that the canonicalizer no longer
;;; makes of their own formulas (46 that the server cannot find either:
;;; commutative arguments stored unsorted, a function term stored in place
;;; where an #$evaluate literal is made now, an #$ist around an #$ist). Such
;;; a rule is found by its formula as it reads: the rules filed under a term
;;; of the sentence are gone through and their EL formulas compared with it,
;;; the names of the variables apart. Only when everything else found nothing.
(defun find-rule-assertions-robustly (sentence mt)
  (when (and (consp sentence)
             (tree-find-if (lambda (x) (and (symbolp x) x (el-var? x))) sentence))
    (let ((terms nil)
          (sought (robust-comparison-form sentence))
          (found nil))
      (labels ((walk (x)
                 (cond ((fort-p x) (pushnew x terms))
                       ((nart-p x))
                       ((consp x) (walk (car x)) (walk (cdr x))))))
        (walk sentence))
      (setf terms (sort (remove-if-not #'indexed-term-p terms) #'<
                        :key (lambda (term) (or (ignore-errors (num-index term)) 0))))
      (let ((*mt* #$EverythingPSC)
            (*relevant-mt-function* #'relevant-mt-is-everything))
        (dolist (term terms)
          (do-term-index (assertion term :type :rule)
            (when (and (valid-assertion? assertion)
                       (not (gaf-assertion? assertion))
                       (equal (assertion-mt assertion) mt)
                       (not (member assertion found))
                       (equal (robust-comparison-form
                               (ignore-errors
                                (progv '(*clyc-el-formula-keeps-true-sentence?*) '(t)
                                  (assertion-el-formula assertion))))
                              sought))
              (push assertion found)))
          (when found (return))))
      found)))

;;; [Clyc] NEW. The lookup above canonicalizes the sentence and compares the
;;; result with what is stored. A check over 19,000 stored assertions showed
;;; that about 500 could not be found by their own formulas, of four kinds:
;;; a false assertion, written (#$not ...); a fact of a symmetric predicate,
;;; stored with its arguments in an order the canonicalizer does not
;;; reproduce; a fact in a microtheory with a time dimension; and a fact
;;; with a term that binds variables. This second look, made only when the
;;; first finds nothing, goes through the facts of the predicate that
;;; mention one of the sentence's terms and compares them more loosely.

(defun robust-comparison-form (formula)
  "FORMULA with its NARTs written out and its variables numbered in order of
first appearance, so that two formulas that differ only in the names of
their variables come out the same."
  (let ((names nil))
    (labels ((walk (object)
               (cond ((nart-p object) (walk (nart-hl-formula object)))
                     ((and (symbolp object) object (cyc-var? object))
                      (let ((seen (assoc object names)))
                        (unless seen
                          (setf seen (cons object (length names)))
                          (push seen names))
                        (list :var (cdr seen))))
                     ((consp object) (cons (walk (car object)) (walk (cdr object))))
                     (t object))))
      (walk formula))))

(defun robust-formulas-match? (stored sought)
  (let ((stored (robust-comparison-form stored))
        (sought (robust-comparison-form sought)))
    (or (equal stored sought)
        (and (consp stored) (consp sought)
             (equal (first stored) (first sought))
             (= (length stored) (length sought))
             (if (and (fort-p (first sought)) (commutative-relation? (first sought)))
                 (terms-equal-modulo-order? (cons #$TheSet (rest stored))
                                            (cons #$TheSet (rest sought)))
                 (every #'terms-equal-modulo-order? (rest stored) (rest sought)))))))

(defun find-gaf-assertions-robustly (sentence mt)
  "The assertions in MT of the atomic sentence SENTENCE, or of its negation
when SENTENCE is a #$not, compared as ROBUST-FORMULAS-MATCH? compares."
  (let* ((negated? (and (consp sentence) (eq (first sentence) #$not) (= 2 (length sentence))))
         (asent (if negated? (second sentence) sentence))
         (truth (if negated? :false :true)))
    (when (and (consp asent)
               (listp (cdr (last asent)))
               (fort-p (first asent))
               (not (member (first asent) (list #$and #$or #$not #$implies #$forAll #$thereExists))))
      (let* ((pred (first asent))
             (terms (remove-duplicates
                     (remove-if-not #'indexed-term-p
                                    (mapcar (lambda (arg)
                                              (if (and (consp arg) (ignore-errors (find-nart arg)))
                                                  (find-nart arg)
                                                  arg))
                                            (rest asent)))))
             (candidates
               (let ((*relevant-mt-function* #'relevant-mt-is-everything)
                     (*mt* #$EverythingPSC))
                 (if terms
                     ;; the term with the fewest facts of this predicate
                     (let ((best nil) (best-size nil))
                       (dolist (term terms)
                         (let ((found (loop for argnum from 1 to (length (rest asent))
                                            append (ignore-errors
                                                    (gather-gaf-arg-index term argnum pred nil truth)))))
                           (when (or (null best-size) (< (length found) best-size))
                             (setf best found best-size (length found)))))
                       best)
                     (ignore-errors (gather-predicate-extent-index pred nil truth))))))
        (remove-duplicates
         (remove-if-not (lambda (assertion)
                          (and (valid-assertion? assertion)
                               (eq truth (assertion-truth assertion))
                               (or (null mt) (hlmt-equal (assertion-mt assertion) mt))
                               (robust-formulas-match? (gaf-formula assertion) asent)))
                        candidates))))))

;; (defun find-visible-kb-assertions (sentence &optional mt) ...) -- no body, commented declareFunction
;; (defun find-visible-sibling-mt-assertions (sentence) ...) -- no body, commented declareFunction
;; (defun find-some-assertion-cycl (sentence &optional mt) ...) -- no body, commented declareFunction
;; (defun all-kb-assertions-findable? (sentence &optional mt) ...) -- no body, commented declareFunction
;; (defun recanonicalized-candidate-assertion-equals-cnf? (cnf assertion) ...) -- no body, commented declareFunction
;; (defun recanonicalized-candidate-assertion-equals-gaf? (gaf assertion) ...) -- no body, commented declareFunction
;; (defun recanonicalize-candidate-assertion () ...) -- no body, commented declareFunction
;; (defun candidate-assertion-el-formula () ...) -- no body, commented declareFunction
;; (defun candidate-assertion-fi-formula () ...) -- no body, commented declareFunction

(defun robust-assertion-lookup? ()
  "[Cyc] Returns t iff we want to look up assertions robustly (by recanonicalization of assertions already existing in the KB). This can be set to t or nil by the global variable *robust-assertion-lookup*, but can also be set to :default. If it's set to :default, it used to be t iff we're in the canonicalizer, the wff-checker, or the recanonicalizer, but now (after Nov 2002) the default is nil. It's too inefficient to try this by default; the problem should be solved at its root by recanonicalizing the uncanonical assertions."
  (if (eq :default *robust-assertion-lookup*)
      nil
      *robust-assertion-lookup*))

(defun find-assertions-cycl (sentence &optional (mt *mt*))
  "[Cyc] Finds a list of assertions in the KB which match the EL sentence SENTENCE.
It does this by finding the best index, then looping through that index and using *cnf-matching-predicate*
to check the equality of the canonical version of SENTENCE and the cnf expansion of each assertion.
Assumes that the assertions in the KB are in canonical form, unless robust-assertion-lookup? is true.
@return 0 list; a list of assertions
@return 1 booleanp; whether there are some assertions specified by SENTENCE which were _not_ found.
This could happen for example when SENTENCE is a conjunction.
@see robust-assertion-lookup?"
  (cond
    ((el-formula-p sentence)
     (let ((fort-mt (reify-when-closed-naut mt)))
       (when (hlmt-p fort-mt)
         (if (or *within-canonicalizer?*
                 *within-wff?*)
             ;; missing-larkc 9602 likely calls a variant of find-assertions-cycl-int
             ;; that uses the czer memoization state for caching within the canonicalizer
             (missing-larkc 9602)
             ;; [Clyc] 2026-12-27: a lookup makes no function term, here
             ;; as in FIND-ASSERTION-CYCL: a sentence with
             ;; (#$CollectionUnionFn C) in it that was never stored left
             ;; the term and its three facts behind (steps test elist).
             (let ((*clyc-czer-create-narts?* nil))
               (find-assertions-cycl-int sentence fort-mt nil))))))
    ((kb-assertion? sentence)
     (list sentence))
    (t nil)))

;; (defun find-visible-assertions-cycl (sentence &optional mt) ...) -- no body, commented declareFunction

;; Partially missing-larkc defun-cached, where the clearing functionality is still called
(defun clear-cached-find-assertions-cycl ()
  "[Cyc] Clear the cached find-assertions-cycl results."
  (let ((cs *cached-find-assertions-cycl-caching-state*))
    (when cs
      (caching-state-clear cs)))
  nil)

;; (defun remove-cached-find-assertions-cycl (sentence mt include-genl-mts?) ...) -- no body, commented declareFunction
;; (defun cached-find-assertions-cycl-internal (sentence mt include-genl-mts?) ...) -- no body, commented declareFunction
;; (defun cached-find-assertions-cycl (sentence mt include-genl-mts?) ...) -- no body, commented declareFunction

(defun find-assertions-cycl-int (sentence mt include-genl-mts?)
  "[Cyc] Find assertions for SENTENCE in MT, with optional genl-mt inclusion."
  (multiple-value-bind (result missing?)
      (find-assertions-cycl-int-2 sentence mt include-genl-mts?)
    (when (and (null result)
               (robust-assertion-lookup?))
      (let ((*cnf-matching-predicate* 'recanonicalized-candidate-assertion-equals-cnf?)
            (*gaf-matching-predicate* 'recanonicalized-candidate-assertion-equals-gaf?))
        (multiple-value-setq (result missing?)
          (find-assertions-cycl-int-2 sentence mt include-genl-mts?))))
    ;; [Clyc] 2026-12-27: a sentence with an existential is stored with a
    ;; skolem function in its place, as one assertion or several, and is
    ;; found by the sentence as it was asserted, as on the server (steps
    ;; test skfn). Only for what this image skolemized itself.
    ;; [Clyc] 2026-12-27: an assert takes #$forAll and an existential in an
    ;; antecedent off before it canonicalizes (cyc-kernel.lisp); the lookup
    ;; does the same, so that such a rule is found by its own sentence, as
    ;; on the server (steps test elrt).
    (when (and (null result)
               (consp sentence)
               (fboundp 'sentence-without-universal-quantifiers))
      (let ((plain (ignore-errors (funcall 'sentence-without-universal-quantifiers sentence))))
        (when plain
          (multiple-value-setq (result missing?)
            (find-assertions-cycl-int-2 plain mt include-genl-mts?)))))
    (when (and (null result)
               (consp sentence)
               (fboundp 'skolem-assert-entry-for-lookup))
      (let ((entry (ignore-errors (funcall 'skolem-assert-entry-for-lookup sentence mt))))
        (when entry
          (setf result (copy-list (third entry))))))
    (values result missing?)))

(defun find-assertions-cycl-int-2 (sentence mt include-genl-mts?)
  "[Cyc] @return 0 a list of assertions found corresponding to SENTENCE in MT
@return 1 booleanp; whether there are some assertions specified by SENTENCE which were _not_ found.
This could happen for example when SENTENCE is a conjunction.
@return 2 something else"
  (let* ((new-var-sentence (el-nununiquify-vars sentence))
         (all-assertions nil)
         (canon-cnf-tvs nil)
         (blists nil)
         (missing? nil)
         (given-mt mt))
    (multiple-value-setq (canon-cnf-tvs blists mt)
      (canon-cnfs-sentence new-var-sentence t mt))
    (unless (cycl-truth-value-p blists)
      (loop for cnf-tv in canon-cnf-tvs
            for blist in blists
            do (destructuring-bind (cnf . hl-tv) cnf-tv
                 (declare (ignore hl-tv))
                 (let ((assertions-for-cnf
                         (or (find-assertions-from-cnf cnf blist mt include-genl-mts?)
                             ;; [Clyc] The canonicalizer may move the sentence
                             ;; to another microtheory than the one the stored
                             ;; assertion is in ((#$implies (#$ist-Asserted ?MT
                             ;; ?F) (#$ist ?MT (#$assertedSentence ?F))) is in
                             ;; #$BaseKB); the server finds it where it was
                             ;; asked for (self-check rulefind).
                             (and (not (equal mt given-mt))
                                  (hlmt-p given-mt)
                                  (find-assertions-from-cnf cnf blist given-mt include-genl-mts?)))))
                   (when (null assertions-for-cnf)
                     (setf missing? t))
                   (setf all-assertions (nconc all-assertions assertions-for-cnf))))))
    (when (null all-assertions)
      (setf missing? t))
    (values (nreverse all-assertions) missing?)))

;; [Clyc] RECONSTRUCTED: stands for three stripped calls in the function below.
(defun find-all-assertions-with-cnf (cnf any-mt?)
  "The assertions whose clause is CNF, in every microtheory when ANY-MT? and
otherwise in the relevant ones."
  (flet ((find-them ()
           ;; [Clyc] A fact with a variable ((#$isa ?X #$Thing)) is stored
           ;; as a rule, so it is looked up as one (self-check rulefind).
           ;; [Clyc] 2026-12-29 (asrtsweep9): a negated fact is found the
           ;; same way, among the false assertions. It was looked up as a
           ;; rule and not found, so the (#$not (#$isa #$Dog #$Collection))
           ;; that an assert of (#$nor ...) stores in the predicate's
           ;; convention microtheory stayed after the unassert.
           (if (and (atomic-clause-p cnf)
                    (not (tree-find-if #'variable-p (atomic-cnf-asent cnf))))
               (let* ((asent (atomic-cnf-asent cnf))
                      (pred (atomic-sentence-predicate asent))
                      (argnum (position-if #'indexed-term-p (atomic-sentence-args asent)))
                      (candidates (cond (argnum
                                         (gather-gaf-arg-index (nth argnum (atomic-sentence-args asent))
                                                               (1+ argnum)
                                                               (and (fort-p pred) pred)
                                                               nil nil))
                                        ((fort-p pred) (gather-predicate-extent-index pred nil nil)))))
                 ;; both truths are gathered; the one wanted is the one
                 ;; whose clause is CNF (a false fact's clause as this
                 ;; image stores it), or failing that the sign of CNF
                 (remove-if-not (lambda (assertion)
                                  (and (equal asent (gaf-formula assertion))
                                       (or (equal cnf (ignore-errors (assertion-cnf assertion)))
                                           (eq (assertion-truth assertion)
                                               (if (pos-atomic-cnf-p cnf) :true :false)))))
                                candidates))
               (non-null-answer-to-singleton (find-cnf cnf)))))
    (if any-mt?
        (let ((*mt* #$EverythingPSC)
              (*relevant-mt-function* #'relevant-mt-is-everything))
          (find-them))
        (find-them))))

(defun find-assertions-from-cnf (cnf blist mt include-genl-mts?)
  "[Cyc] Find assertions from a specific CNF clause."
  (let ((assertions-for-cnf nil))
    ;; Handle mt-designating literals
    (when (and (pos-atomic-cnf-p cnf)
               (mt-designating-literal? (atomic-cnf-asent cnf))
               ;; [Clyc] stripped (30481, 9633). RECONSTRUCTED, ASSUMPTION
               ;; 2026-12-29: the microtheory the literal designates, and
               ;; the literal's assertion there. Without it the unassert of
               ;; (#$approvalStatement M (#$isa #$Dog #$Collection)) ended
               ;; in an error and left the assertion (asrtsweep4); the
               ;; server removes it. The ordinary search below still runs.
               (hlmt-p (ignore-errors (designated-mt (atomic-cnf-asent cnf)))))
      (let ((new-assertions
              (ignore-errors
               (non-null-answer-to-singleton
                (find-assertion cnf (designated-mt (atomic-cnf-asent cnf)))))))
        (setf assertions-for-cnf (nconc assertions-for-cnf new-assertions))))
    ;; Handle decontextualized literals
    (if (decontextualized-atomic-cnf? cnf)
        (let ((new-assertions
                ;; [Clyc] stripped (9632): FIND-ASSERTIONS-FROM-DECONTEXTUALIZED-LITERAL.
                ;; A decontextualized literal is the same wherever it is
                ;; asserted, so every assertion of it is found.
                (find-all-assertions-with-cnf cnf t)))
          (setf assertions-for-cnf (nconc assertions-for-cnf new-assertions)))
        ;; Normal case
        (let ((new-assertions
                (cond
                  ((all-mts-are-relevant?)
                   ;; [Clyc] stripped (12712): the assertions in any mt
                   (find-all-assertions-with-cnf cnf t))
                  (include-genl-mts?
                   ;; [Clyc] stripped (12714): the assertions in MT and its genl mts
                   (let ((*mt* mt)
                         (*relevant-mt-function* #'relevant-mt-is-genl-mt))
                     (find-all-assertions-with-cnf cnf nil)))
                  (t
                   (non-null-answer-to-singleton (find-assertion cnf mt))))))
          (when new-assertions
            (setf assertions-for-cnf (nconc assertions-for-cnf new-assertions)))))
    assertions-for-cnf))

;; (defun find-assertions-from-mt-designating-literal (cnf blist) ...) -- no body, commented declareFunction
;; (defun find-assertions-from-decontextualized-literal (cnf blist) ...) -- no body, commented declareFunction
;; (defun canon-versions (sentence &optional mt) ...) -- no body, commented declareFunction

(defun canon-versions-sentence (sentence &optional (mt *mt*))
  "[Cyc] Canonicalize SENTENCE in MT for assertion purposes."
  (let ((canon-versions nil))
    (let ((*noting-at-violations?* nil)
          (*accumulating-at-violations?* nil)
          (*noting-wff-violations?* nil)
          (*accumulating-wff-violations?* nil)
          (*within-assert* nil)
          (*within-ask* nil))
      ;; TODO - clearly a macroexpansion from somewhere, but this test & error message are nowhere to be found
      (unless (valid-tense-czer-mode-p :assert)
        (error "Cannot set tense czer to invalid mode."))
      (let ((*tense-czer-mode* :assert))
        (multiple-value-setq (canon-versions mt)
          (canonicalize-wf-cycl-sentence sentence mt))))
    (values canon-versions mt)))

;; (defun canon-cnfs (sentence &optional canon-gaf? mt) ...) -- no body, commented declareFunction

(defun canon-cnfs-sentence (sentence &optional canon-gaf? (mt *mt*))
  "[Cyc] Canonicalize SENTENCE to CNF form."
  (let ((canon-versions nil))
    (multiple-value-setq (canon-versions mt)
      (canon-versions-sentence sentence mt))
    (let ((blists (extract-blists canon-versions))
          (result nil))
      (when (el-formula-p canon-versions)
        (dolist (canon-version canon-versions)
          (multiple-value-bind (cnf v-variables hl-tv)
              (fi-canonicalize canon-version canon-gaf?)
            (declare (ignore v-variables))
            (if canon-gaf?
                (push (cons cnf hl-tv) result)
                (push cnf result)))))
      (values (nreverse result) blists mt))))

(defun canonicalize-meta-clauses (v-clauses)
  "[Cyc] Canonicalize meta-proposition clauses."
  (cond
    ((eq #$True v-clauses) v-clauses)
    ((eq #$False v-clauses) v-clauses)
    (t
     (let ((result nil))
       (dolist (clause v-clauses)
         (cond
           ((distributing-meta-proposition-clause? clause)
            ;; [Clyc] NOT RECONSTRUCTED (9628, 9630): a meta-proposition
            ;; clause is not rewritten. Its sentence argument stays an EL
            ;; sentence, which is what the removal modules for #$ist,
            ;; #$knownSentence and the like take.
            (push clause result))
           ((meta-proposition-clause? clause)
            (push clause result))
           (t
            (push clause result))))
       (nreverse result)))))

;; (defun express-as-meta-proposition (clause) ...) -- no body, commented declareFunction
;; (defun transform-delta (formula old-pred new-pred &optional old-mt new-mt) ...) -- no body, commented declareFunction
;; (defun ntransform-delta (formula old-pred new-pred &optional old-mt new-mt) ...) -- no body, commented declareFunction
;; (defun ntransform-delta-int (formula old-pred new-pred &optional old-mt new-mt) ...) -- no body, commented declareFunction
;; (defun express-as-meta-formula (clause) ...) -- no body, commented declareFunction
;; (defun meta-assertion-formulas (assertion) ...) -- no body, commented declareFunction
;; (defun express-as-meta-formula-int (clause assertion) ...) -- no body, commented declareFunction
;; (defun express-as-distributed-meta-proposition (clause) ...) -- no body, commented declareFunction
;; (defun express-asent-as-distributed-meta-proposition (asent) ...) -- no body, commented declareFunction

(defun meta-proposition-clause? (clause)
  "[Cyc] Return T iff CLAUSE contains a meta-proposition (a formula about formulas)."
  (dolist (asent (neg-lits clause))
    (when (contains-subformula-p asent)
      (if *within-ask*
          (when (expression-find-if 'el-meta-formula? asent)
            (return-from meta-proposition-clause? t))
          (when (expression-find-if 'ground-el-meta-formula? asent)
            (return-from meta-proposition-clause? t)))))
  (dolist (asent (pos-lits clause))
    (when (contains-subformula-p asent)
      (if *within-ask*
          (when (expression-find-if 'el-meta-formula? asent)
            (return-from meta-proposition-clause? t))
          (when (expression-find-if 'ground-el-meta-formula? asent)
            (return-from meta-proposition-clause? t)))))
  nil)

(defun distributing-meta-proposition-clause? (clause)
  "[Cyc] Return T iff CLAUSE consists of exactly one pos-lit which is both a meta-literal and a distributing-meta-literal."
  (when (null (neg-lits clause))
    (let* ((pos-lits (pos-lits clause))
           (literal (first pos-lits)))
      (when (singleton? pos-lits)
        (and (distributing-meta-literal? literal)
             ;; [Clyc] was (missing-larkc 9646), probably the meta-literal
             ;; test; reached by asserting (#$comment #$Dog <sentence>)
             (literal-has-sentence-arg? literal))))))

(defun literal-has-sentence-arg? (literal)
  "[Clyc] T iff some argument of LITERAL is a formula headed by a predicate or
a sentential relation, i.e. a sentence, not a function term."
  (dolist (arg (formula-args literal :ignore) nil)
    (when (el-formula-p arg)
      (let ((operator (formula-arg0 arg)))
        (when (or (cyc-const-sentential-relation-p operator)
                  (and (fort-p operator) (predicate? operator)))
          (return t))))))

(defun distributing-meta-literal? (literal)
  "[Cyc] Return T iff LITERAL is a distributing meta-literal."
  (when (and (contains-subformula-p literal)
             ;; [Clyc] The test here was stripped. RECONSTRUCTED: a meta-literal
             ;; has a sentence among its arguments, as opposed to a function term.
             (literal-has-sentence-arg? literal))
    (or (distributing-meta-pred? (literal-arg0 literal))
        ;; [Clyc] NOT RECONSTRUCTED (9612, 9642): the two special cases in
        ;; which a meta-literal is distributed although its predicate is not
        ;; a distributing one. Neither is applied.
        nil)))

;; (defun distributing-meta-mt-literal? (literal) ...) -- no body, commented declareFunction
;; (defun meta-mt-literal? (literal) ...) -- no body, commented declareFunction
;; (defun meta-mt-formula? (formula) ...) -- no body, commented declareFunction
;; (defun meta-literal? (literal &optional mt) ...) -- no body, commented declareFunction
;; (defun meta-formula? (formula &optional mt) ...) -- no body, commented declareFunction
;; (defun meta-args-wff? (literal &optional mt check-mt?) ...) -- no body, commented declareFunction
;; (defun findable-assertion-arg? (literal argnum asent mt) ...) -- no body, commented declareFunction
;; (defun meta-args-have-common-el-sentences? (formula &optional mt) ...) -- no body, commented declareFunction
;; [Clyc] Stripped in LarKC. RECONSTRUCTED: a formula that has a sentence among
;; its arguments.
(defun el-meta-formula? (formula &optional mt)
  (declare (ignore mt))
  (and (el-formula-p formula)
       (literal-has-sentence-arg? formula)))
;; (defun ground-meta-formula? (formula &optional mt check-mt?) ...) -- no body, commented declareFunction
;; [Clyc] Had no body in LarKC; written from its name.
(defun ground-el-meta-formula? (formula &optional mt check-mt?)
  (declare (ignore check-mt?))
  (and (el-meta-formula? formula mt)
       (ground? formula)
       t))

;;; [Clyc] NEW, 2026-12-27. Sentences about assertions. The functions that
;;; did this are stripped (EXPRESS-AS-META-PROPOSITION, FINDABLE-ASSERTION-ARG?,
;;; META-ARGS-WFF?); this is written from what the server does (steps test
;;; elrt3 and a probe of fourteen sentences):
;;;   - Where a predicate wants an assertion, or an indexed term
;;;     (*META-ARG-TYPE*, *POSSIBLY-META-ARG-TYPE* or a kind of the first, by
;;;     #$argQuotedIsa), an argument that is a sentence stands for the
;;;     assertion of that sentence: (#$salientAssertions A (#$ist M (#$isa A
;;;     C))) is stored with the assertion as its second argument. A sentence
;;;     with no #$ist around it is looked up in the microtheory of the assert.
;;;   - When there is no such assertion the sentence is not well formed.
;;;   - Any other place keeps the sentence as it is written.
;;; The sentence is rewritten before anything else looks at it, so the type
;;; check, the canonicalizer, a lookup and a question all see the assertion.
(defun clyc-el-sentence-argument? (arg)
  (and (consp arg)
       (proper-list-p arg)
       (let ((operator (car arg)))
         (or (cyc-const-sentential-relation-p operator)
             (and (fort-p operator) (ignore-errors (predicate? operator)))))))

(defun clyc-meta-argument-position? (pred argnum)
  (let ((cols (let ((*mt* #$EverythingPSC)
                    (*relevant-mt-function* #'relevant-mt-is-everything))
                (ignore-errors (argn-quoted-isa pred argnum)))))
    (some (lambda (col)
            (or (eq col *meta-arg-type*)
                (eq col *possibly-meta-arg-type*)
                (and (fort-p col)
                     (ignore-errors (genl? col *meta-arg-type* #$EverythingPSC)))))
          cols)))

(defun clyc-find-assertion-for-argument (arg mt)
  (ignore-errors
   (if (and (eq (car arg) #$ist) (= (length arg) 3))
       (find-assertion-cycl (third arg) (second arg))
       (find-assertion-cycl arg mt))))

;; [Clyc] NEW 2026-12-29 (steps test distfam). A sentence argument may come to
;; more than one assertion: a conjunction (each part looked up by itself, and
;; each may have its own #$ist), or a rule that is stored as two clauses. On
;; the server
;;   - a part that is not in the KB makes the whole sentence ill formed;
;;   - a #$DistributingMetaKnowledgePredicate is then stored once for each
;;     assertion, and an unassert of the same sentence takes them all away;
;;   - any other predicate refuses a sentence that comes to more than one.
;; (The stripped half of CANONICALIZE-META-CLAUSES, 9628 and 9630, did the
;; distributing.)
(defun clyc-find-assertions-for-argument (arg mt)
  "The assertions the sentence ARG stands for, or :MISSING when some part of
it is not in the KB."
  (if (and (eq (car arg) #$and) (cdr arg))
      (let ((all nil))
        (dolist (part (cdr arg) (nreverse all))
          (let ((found (if (clyc-el-sentence-argument? part)
                           (clyc-find-assertions-for-argument part mt)
                           :missing)))
            (when (eq found :missing)
              (return :missing))
            (dolist (assertion found)
              (pushnew assertion all)))))
      (multiple-value-bind (inner inner-mt)
          (if (and (eq (car arg) #$ist) (= (length arg) 3))
              (values (third arg) (second arg))
              (values arg mt))
        (multiple-value-bind (found missing?)
            (ignore-errors (find-assertions-cycl inner inner-mt))
          (cond ((and found (not missing?)) (remove-duplicates found))
                (t (let ((one (ignore-errors (find-assertion-cycl inner inner-mt))))
                     (if (and one (not found)) (list one) :missing))))))))

(defun clyc-distribute-assertion-arguments (pred alternatives)
  "The sentences of PRED with one choice from each list of ALTERNATIVES."
  (if (null alternatives)
      (list (list pred))
      (let ((rest (clyc-distribute-assertion-arguments pred (cdr alternatives)))
            (result nil))
        (dolist (choice (car alternatives) (nreverse result))
          (dolist (tail rest)
            (push (list* pred choice (cdr tail)) result))))))

(defun clyc-reify-assertion-arguments (sentence mt &optional question?)
  "SENTENCE with each sentence that stands where an assertion is wanted
replaced by that assertion, when it is in the KB. In a question (QUESTION?)
a predicate that has removal modules of its own is left alone: those modules
(#$assertionMt, #$assertedSentence and the like) take the sentence."
  (cond ((atom sentence) sentence)
        ((not (proper-list-p sentence)) sentence)
        ((member (car sentence) (list #$and #$or #$not #$implies #$equiv #$xor))
         (let ((args (mapcar (lambda (arg) (clyc-reify-assertion-arguments arg mt question?)) (cdr sentence))))
           (if (every #'eq args (cdr sentence))
               sentence
               (cons (car sentence) args))))
        ((and (member (car sentence) (list #$forAll #$thereExists)) (= (length sentence) 3))
         (let ((body (clyc-reify-assertion-arguments (third sentence) mt question?)))
           (if (eq body (third sentence))
               sentence
               (list (first sentence) (second sentence) body))))
        ((and (fort-p (car sentence))
              (some #'clyc-el-sentence-argument? (cdr sentence))
              (not (and question?
                        (or (ignore-errors (removal-modules-specific-for-sense (car sentence) :pos))
                            (ignore-errors (removal-modules-specific-for-sense (car sentence) :neg))))))
         (let* ((pred (car sentence))
                (several? nil)
                (alternatives
                  (loop for arg in (cdr sentence)
                        for argnum from 1
                        collect (if (and (clyc-el-sentence-argument? arg)
                                         (clyc-meta-argument-position? pred argnum))
                                    (if question?
                                        (list (or (clyc-find-assertion-for-argument arg mt) arg))
                                        (let ((found (clyc-find-assertions-for-argument arg mt)))
                                          (cond ((or (eq found :missing) (null found))
                                                 (list arg))
                                                ((null (cdr found)) found)
                                                ((ignore-errors (distributing-meta-pred? pred))
                                                 (setf several? t)
                                                 found)
                                                (t (list arg)))))
                                    (list arg))))
                (args (mapcar #'first alternatives)))
           (cond (several?
                  (cons #$and (clyc-distribute-assertion-arguments pred alternatives)))
                 ((every #'eq args (cdr sentence))
                  sentence)
                 (t (cons pred args)))))
        (t sentence)))

;;; Setup phase

(toplevel
  (note-globally-cached-function 'meta-relation-somewhere?)
  (note-globally-cached-function 'possibly-meta-relation-somewhere?-cached)
  (note-globally-cached-function 'cached-find-assertions-cycl))

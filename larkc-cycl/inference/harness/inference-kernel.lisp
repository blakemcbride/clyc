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

;; [Clyc] 2026-12-30: *kb-journal-replaying?* is defined in a file (or at a place) that loads
;; later; without this the LET below bound it as a lexical variable, so the
;; binding reached nothing outside its own form (notes/port-bugs.md).
(declaim (special *kb-journal-replaying?*))

(defvar *new-cyc-trivial-query-enabled?* t
  "[Cyc] Temporary control variable. When non-nil, new-cyc-query uses
new-cyc-trivial-query-int for trivial queries. Eventually should stay T.")

;; (defun new-browsable-cyc-query (sentence &optional mt query-properties) ...) -- active declareFunction, no body
;; (defun new-browsable-cyc-query-from-dnf (dnf mt &optional scoped-vars query-properties) ...) -- active declareFunction, no body

;;; [Clyc] Disjunctive queries. In Cyc a query in several DNF clauses becomes one
;;; problem worked through union links, and LarKC stripped the whole union
;;; worker (inference-worker-union.lisp). This is NEW and much simpler: the
;;; query is put into disjunctive normal form at the EL level, each disjunct is
;;; run as its own query, and the answers are merged. It gives the same
;;; answers for a top-level query. It does not share work between the
;;; disjuncts, apply :max-time across them, or keep one inference object, so
;;; :continuable? and :browsable? queries are not supported this way.

(defun query-top-level-disjuncts (sentence mt)
  "The disjuncts of SENTENCE in disjunctive normal form, when there are at least
two and normalizing introduced no new variables; otherwise NIL."
  ;; [Clyc] 2026-12-28 (expfam): a negated literal of a macro predicate
  ;; whose #$expansion is a conjunction is a disjunction once expanded, and
  ;; the expansion came only in the canonicalizer, after this point: the
  ;; problem then had two clauses and its tactics were stripped code (35213,
  ;; swallowed, no answer). The server answers (#$not (p c a)) when the
  ;; negation of one conjunct of the expansion is known. Expanded here first.
  (when (and (consp sentence)
             ;; (also a positive literal: (#$nand A B) is (#$not (#$and A B)))
             (tree-find-if (lambda (x)
                             (and (consp x) (fort-p (car x))
                                  (not (member (car x) (list #$or #$implies #$equiv #$xor #$and #$not)))
                                  (ignore-errors (expandible-el-relation-expression? x mt))))
                           sentence))
    (let ((expanded (ignore-errors (precanonicalizations (copy-tree sentence) (or mt *mt*)))))
      (when (and (consp expanded) (not (equal expanded sentence)))
        (setf sentence expanded))))
  (when (and (consp sentence)
             (or (tree-find-if (lambda (x) (member x (list #$or #$implies #$equiv #$xor)))
                               sentence)
                 ;; [Clyc] a negated conjunction is a disjunction too
                 (tree-find-if (lambda (x)
                                 (and (consp x) (eq (car x) #$not)
                                      (consp (cdr x)) (consp (cadr x))
                                      (eq (car (cadr x)) #$and)))
                               sentence)))
    (let ((dnf (ignore-errors
                (let ((*el-symbol-suffix-table* (make-hash-table :size 32 :test #'eql))
                      (*standardize-variables-memory* nil))
                  (el-dnf-int (copy-tree sentence) (or mt *mt*) nil)))))
      (when (and (el-disjunction-p dnf)
                 (rest (formula-args dnf)))
        (let ((original-vars (tree-gather sentence #'el-var?))
              (bound nil))
          ;; (2026-12-27: a variable bound twice comes out renamed, ?Y-1
          ;; and ?Y-2 for ?Y; that is no new variable)
          (when (every (lambda (v)
                         (or (member v original-vars)
                             (let* ((name (symbol-name v))
                                    (dash (position #\- name :from-end t)))
                               (and dash
                                    (< (1+ dash) (length name))
                                    (every #'digit-char-p (subseq name (1+ dash)))
                                    (member (subseq name 0 dash) original-vars
                                            :key #'symbol-name :test #'string=)))))
                       (tree-gather dnf #'el-var?))
            ;; [Clyc] A variable the sentence binds with #$thereExists comes
            ;; out of the normal form as a skolem term. It is put back, and
            ;; each disjunct that has it gets its own quantifier:
            ;; (#$thereExists ?J (#$implies (P a ?J) (Q a))) was called
            ;; ill-formed, since the disjuncts seemed to differ in their
            ;; variables (steps-test.sh hypscen).
            (labels ((unskolem (x)
                       (cond ((and (consp x)
                                   (eq (car x) #$SkolemFunctionFn)
                                   (proper-list-p x)
                                   (= 4 (length x))
                                   (el-var? (third x)))
                              (pushnew (third x) bound)
                              (third x))
                             ((consp x) (cons (unskolem (car x)) (unskolem (cdr x))))
                             (t x))))
              (mapcar (lambda (disjunct)
                        (let ((disjunct (unskolem disjunct)))
                          (dolist (variable bound disjunct)
                            (when (tree-find variable disjunct)
                              (setf disjunct (list #$thereExists variable disjunct))))))
                      (formula-args dnf)))))))))

;; [Clyc] 2026-12-27: a disjunct that is one literal around a quantified
;; sentence with a variable still open in it has no answer of its own (it is
;; decided when it is closed), and is left out: the server answers (#$or
;; (S ?X) (#$trueSentence (#$thereExistAtMost 1 ?Y (P ?X ?Y)))) with the
;; answers of (S ?X) alone (steps test kq).
(defun clyc-opaque-open-disjunct? (disjunct)
  (let* ((negated? (and (consp disjunct) (eq (first disjunct) #$not)
                        (consp (cdr disjunct)) (null (cddr disjunct))))
         (literal (if negated? (second disjunct) disjunct)))
    (and (consp literal)
         (eq (first literal) #$trueSentence)
         (consp (cdr literal))
         (null (cddr literal))
         (consp (second literal))
         (member (first (second literal))
                 (if negated?
                     (list #$thereExists #$thereExistAtLeast #$thereExistAtMost
                           #$thereExistExactly #$or)
                     (list #$forAll #$thereExistAtLeast #$thereExistAtMost
                           #$thereExistExactly #$or)))
         (ignore-errors (sentence-free-variables (second literal)))
         t)))

(defun new-cyc-query-via-disjuncts (disjuncts mt query-properties)
  (setf disjuncts (remove-if #'clyc-opaque-open-disjunct? disjuncts))
  ;; [Clyc] 2026-12-30: nothing is cached for a disjunction (or an
  ;; implication asked as one), as on the server
  (when (getf query-properties :cache-inference-results?)
    (setf query-properties (loop for (property value) on query-properties by #'cddr
                                 unless (eq property :cache-inference-results?)
                                   append (list property value))))
  (when (null disjuncts)
    (return-from new-cyc-query-via-disjuncts (values nil :exhaust-total nil nil)))
  (let ((results nil)
        (halt-reasons nil)
        (disjunct-metrics nil)
        (wanted-metrics (let ((m (getf query-properties :metrics))) (and (listp m) m)))
        (max-number (getf query-properties :max-number)))
    ;; The OpenCyc 4.0 server rejects a disjunction whose disjuncts do not all
    ;; have the same free variables (tested).
    (let ((vars (sentence-free-variables (first disjuncts))))
      (dolist (disjunct (rest disjuncts))
        (when (set-exclusive-or vars (sentence-free-variables disjunct))
          (return-from new-cyc-query-via-disjuncts
            (values nil :ill-formed nil nil)))))
    ;; [Clyc] 2027-01-01 (random property scenarios rz3, rz8, rz14): with
    ;; :return :bindings-and-hypothetical-bindings the answer is one pair,
    ;; (all the bindings, the hypothetical bindings), as the server gives
    ;; it for a disjunction; the pairs of the disjuncts were strung together.
    (when (eq (getf query-properties :return) :bindings-and-hypothetical-bindings)
      (let ((all-bindings nil) (hypothetical nil))
        (dolist (disjunct disjuncts)
          (multiple-value-bind (result halt-reason)
              (new-cyc-query disjunct mt query-properties)
            (push halt-reason halt-reasons)
            (when (and (consp result) (listp (first result)))
              (dolist (v-bindings (first result))
                (pushnew v-bindings all-bindings :test #'equal))
              (dolist (v-bindings (second result))
                (pushnew v-bindings hypothetical :test #'equal)))))
        (return-from new-cyc-query-via-disjuncts
          (values (list (nreverse all-bindings) (nreverse hypothetical))
                  (or (find :exhaust-total halt-reasons :test-not #'eq)
                      :exhaust-total)
                  nil nil))))
    (dolist (disjunct disjuncts)
      (multiple-value-bind (result halt-reason inference metrics)
          (new-cyc-query disjunct mt
                         ;; [Clyc] with :total-steps among the metrics a
                         ;; disjunct is not answered by the trivial
                         ;; strategist, which has no problem store to count
                         ;; (the server's disjunction has a store)
                         (if (and (consp wanted-metrics)
                                  (not (member :total-steps wanted-metrics)))
                             (list* :metrics (append wanted-metrics (list :total-steps))
                                    query-properties)
                             query-properties))
        (declare (ignore inference))
        (push halt-reason halt-reasons)
        (push metrics disjunct-metrics)
        (dolist (answer result)
          (pushnew answer results :test #'equal))))
    (setf results (nreverse results))
    ;; [Clyc] 2027-01-01 (random property scenarios rz1): also when there are
    ;; exactly as many answers as were asked for; the server's halt reason
    ;; is :MAX-NUMBER then, not :EXHAUST-TOTAL.
    (when (and (integerp max-number) (>= (length results) max-number))
      (setf results (subseq results 0 max-number))
      (push :max-number halt-reasons))
    (values results
            (or (find :exhaust-total halt-reasons :test-not #'eq)
                :exhaust-total)
            nil
            (clyc-disjunction-metrics (getf query-properties :metrics)
                                      (nreverse disjunct-metrics)
                                      (length results)))))

(defun clyc-disjunction-metrics (names disjunct-metrics answer-count)
  "[Clyc] NEW 2027-01-02, ASSUMPTION. The metrics of a disjunction, which
Clyc answers with one inference for each disjunct where the server has one
store: a disjunctive root problem with a union tactic and a union link for
each disjunct, one answer link, and a union proof above every proof. So the
counts of the disjuncts are added up and the root's share put on top, which
gives the server's numbers for (#$or (#$isa ?X #$Planet) (#$genls ?X #$Planet))
(3 problems, 4 tactics, 21 links, 36 proofs; tools/tests/metrics-forms.txt)."
  (when (and (consp names) (every #'listp disjunct-metrics))
    (let ((n (length disjunct-metrics)))
      (loop for name in names
            for i from 0
            for values = (mapcar (lambda (metrics) (nth i metrics)) disjunct-metrics)
            collect
            (cond
              ((eq name :answer-count) answer-count)
              ((notevery #'realp values) (find-if-not #'null values))
              (t
               (let ((sum (reduce #'+ values)))
                 (case name
                   ((:problem-count :finished-problem-count :disjunctive-problem-count
                     :link-count :structural-link-count :neutral-problem-count)
                    (+ sum 1))
                   (:good-problem-count (if (plusp answer-count) (+ sum 1) sum))
                   (:no-good-problem-count (if (plusp answer-count) sum (+ sum 1)))
                   ((:tactic-count :executed-tactic-count) (+ sum n))
                   (:proof-count (* 2 sum))
                   ;; the server counts one step less for each disjunct
                   ;; than for the same literal asked alone (26 for 16 and 12)
                   (:total-steps (- sum n))
                   (t sum)))))))))

;;; [Clyc] Hypothetical reasoning. NEW: the original's code for conditional
;;; sentences is not in LarKC. This does what the OpenCyc server can be seen
;;; to do (steps-test.sh hypscen and the probes recorded in notes/modules.md).
;;; - (#$forAll ?X BODY): a new constant stands for ?X (the server names its
;;;   own HYP-Planet-188117 and the like) and BODY is asked of it.
;;; - (#$implies A B) asked with :conditional-sentence? t: a new constant
;;;   stands for each variable of A, the conjuncts of A are asserted in a
;;;   microtheory made for the purpose, and B is then asked there, itself as
;;;   an ordinary question (an implication inside B is not supposed). With
;;;   that property any other kind of sentence is ill-formed.
;;; - (#$implies A B) asked without the property is the plain truth
;;;   function: see NEW-CYC-QUERY.
;;; Supposing what the KB denies proves nothing by itself under
;;; :conditional-sentence?: B is asked all the same. Under a #$forAll it makes
;;; the sentence true. Unlike the server, which leaves its hypothetical terms in the KB,
;;; everything made here is removed again, and none of it is written to the
;;; journal.

(defvar *hypothetical-term-counter* 0)

(defun hypothetical-query-sentence? (sentence)
  (and (consp sentence)
       ;; [Clyc] a sentence may end in a sequence variable: (P ?X . ?ARGS)
       (proper-list-p sentence)
       (= 3 (length sentence))
       (or (and (eq (first sentence) #$forAll)
                (el-var? (second sentence)))
           (and (eq (first sentence) #$implies)
                (null (sentence-free-variables (second sentence)))))))

;; [Clyc] NEW 2027-01-02. The terms that stand in for the variable of a
;; #$forAll. Such a term is any thing at all, so what the KB does not say of
;; it is not thereby false (see REMOVAL-COMPLETELY-DECIDABLE-NEG-REQUIRED).
(defglobal *clyc-hypothetical-stand-ins* (make-hash-table :test #'eq))

;; T while the #$forAll code itself asks whether the antecedent can hold of
;; the stand-in at all (a closed antecedent); that test is meant to see the
;; closed world.
(defvar *clyc-stand-in-closed-world-ok?* nil)

(defun clyc-hypothetical-stand-in? (term)
  (and (not *clyc-stand-in-closed-world-ok?*)
       (constant-p term)
       (gethash term *clyc-hypothetical-stand-ins*)
       t))

(defun new-hypothetical-constant (prefix)
  (loop for name = (format nil "~a-~d" prefix (incf *hypothetical-term-counter*))
        unless (find-constant name)
          return (cyc-create-new-ephemeral name)))

(defun hypothetical-term-prefix (variable body)
  "HYP- and the name of the first collection BODY's antecedent puts VARIABLE under."
  (let ((type nil))
    (labels ((scan (object)
               (when (and (consp object) (null type))
                 (if (and (member (first object) (list #$isa #$genls))
                          (eq (second object) variable)
                          (constant-p (third object)))
                     (setf type (third object))
                     (mapc #'scan (if (listp (cdr (last object))) object nil))))))
      (scan (if (and (consp body) (eq (first body) #$implies)) (second body) nil)))
    (format nil "HYP-~a" (if type (constant-name type) "Thing"))))

(defun new-cyc-query-via-hypothesis (sentence mt query-properties)
  "Answer SENTENCE, a #$forAll or an #$implies, by supposing: see the comment
above."
  (let ((made nil)
        (stand-ins nil)                 ; (term . variable) for each universal
        (hypothetical-mt nil)
        (contradiction? nil)
        (for-all? (eq (first sentence) #$forAll))
        (real-mt? (and mt (fort-p mt) (not (member mt (list #$EverythingPSC #$InferencePSC)))))
        (plain-properties (loop for (property value) on query-properties by #'cddr
                                unless (eq property :conditional-sentence?)
                                  append (list property value)))
        (*kb-journal-replaying?* t))    ; nothing here goes into the journal
    (labels ((suppose-mt ()
               (or hypothetical-mt
                   (let ((new-mt (new-hypothetical-constant "HypotheticalContext")))
                     (push new-mt made)
                     (cyc-assert (list #$isa new-mt #$Microtheory) #$UniversalVocabularyMt)
                     (when real-mt?
                       (cyc-assert (list #$genlMt new-mt mt) #$UniversalVocabularyMt))
                     (setf hypothetical-mt new-mt))))
             (suppose (antecedent)
               (cond ((and (consp antecedent) (eq (first antecedent) #$and))
                      (mapc #'suppose (rest antecedent)))
                     (t
                      ;; A term made here has no types of its own. It gets
                      ;; those the predicate requires of the place it stands
                      ;; in, or supposing (#$genls X #$Dog) of a new X would
                      ;; not make X a collection and nothing would follow.
                      (when (and (consp antecedent) (fort-p (first antecedent)))
                        (loop for argument in (rest antecedent)
                              for argnum from 1
                              when (member argument made)
                                do (dolist (type (ignore-errors
                                                  (let ((*relevant-mt-function* #'relevant-mt-is-everything)
                                                        (*mt* #$EverythingPSC))
                                                    (argn-isa (first antecedent) argnum))))
                                     (when (fort-p type)
                                       (ignore-errors
                                        (cyc-assert-wff (list #$isa argument type) (suppose-mt)))))))
                      ;; Under a #$forAll, what the KB already denies of the
                      ;; new term cannot be supposed, and the sentence then
                      ;; holds, as on the server: (#$not (#$thereExists ?X
                      ;; (#$and (#$elementOf ?X (#$TheSet 1 2)) ...))), which
                      ;; is asked as a #$forAll (answers-test.sh notexists).
                      ;; Not so for an implication asked with
                      ;; :conditional-sentence? (steps-test.sh hypscen).
                      (if (and for-all?
                               (ignore-errors
                                (let ((*clyc-stand-in-closed-world-ok?* t))
                                  (new-cyc-query (list #$not antecedent)
                                                 (if real-mt? (suppose-mt) mt)
                                                 '(:max-number 1)))))
                          (setf contradiction? t)
                          (ignore-errors (cyc-assert-wff antecedent (suppose-mt)))))))
             (stand-in (variable sentence)
               (let ((term (new-hypothetical-constant
                            (hypothetical-term-prefix variable sentence))))
                 (push term made)
                 (setf (gethash term *clyc-hypothetical-stand-ins*) t)
                 (push (cons term variable) stand-ins)
                 term))
             ;; [Clyc] 2026-12-30 (steps test schoolscen). When the new term
             ;; cannot be supposed to satisfy the antecedent because the
             ;; antecedent is closed (a #$completeExtentAsserted predicate,
             ;; #$elementOf a #$TheSet), "the sentence then holds" was wrong:
             ;; every such universal came out true, "all of s2's courses are
             ;; passed" as well as "all of s6's courses are labs". The server
             ;; answers these by going through what satisfies the antecedent
             ;; and asking the consequent of each, without rules; with
             ;; nothing satisfying it the sentence holds. A variable left
             ;; open in the consequent gives no answer (server).
             (exhaust (implication)
               (let* ((open (sublis stand-ins implication))
                      (variables (mapcar #'cdr stand-ins))
                      (properties (list* :max-transformation-depth 0
                                         (loop for (property value) on plain-properties by #'cddr
                                               unless (member property '(:max-transformation-depth :max-number :return))
                                                 append (list property value))))
                      (rows (cl:remove-duplicates
                             (mapcar (lambda (answer)
                                       (loop for variable in variables
                                             for pair = (assoc variable answer)
                                             when pair collect pair))
                                     (ignore-errors (new-cyc-query (second open) mt properties)))
                             :test #'equal)))
                 (if (every (lambda (row)
                              (let ((instance (sublis row (third open))))
                                (and (null (sentence-free-variables instance))
                                     (ignore-errors
                                      (new-cyc-query instance mt (list* :max-number 1 properties))))))
                            rows)
                     (values (list nil) :exhaust-total nil nil)
                     (values nil :exhaust-total nil nil))))
             (ask (sentence)
               (cond ((and (hypothetical-query-sentence? sentence)
                           (eq (first sentence) #$forAll))
                      (destructuring-bind (variable body) (rest sentence)
                        ;; "for all X, if X equals T then B" is B of T
                        (if (and (consp body) (proper-list-p body)
                                 (= 3 (length body))
                                 (eq (first body) #$implies)
                                 (consp (second body)) (proper-list-p (second body))
                                 (= 3 (length (second body)))
                                 (eq (first (second body)) #$equals)
                                 (or (and (eq (second (second body)) variable)
                                          (not (tree-find variable (third (second body)))))
                                     (and (eq (third (second body)) variable)
                                          (not (tree-find variable (second (second body)))))))
                            (let ((term (if (eq (second (second body)) variable)
                                            (third (second body))
                                            (second (second body)))))
                              (ask (subst term variable (third body))))
                            (ask (subst (stand-in variable body) variable body)))))
                     ((and (consp sentence) (proper-list-p sentence)
                           (= 3 (length sentence))
                           (eq (first sentence) #$implies))
                      (dolist (variable (sentence-free-variables (second sentence)))
                        (setf sentence (subst (stand-in variable sentence) variable sentence)))
                      (suppose (second sentence))
                      (if contradiction?
                          (if (and for-all? stand-ins)
                              (exhaust sentence)
                              (values (list nil) :exhaust-total nil nil))
                          (new-cyc-query (third sentence)
                                         (if (and hypothetical-mt real-mt?) hypothetical-mt mt)
                                         ;; Under a #$forAll the consequent is
                                         ;; asked without rules, as the server
                                         ;; does: a rule with #$unknownSentence
                                         ;; holds of a term nothing is known
                                         ;; of, and "every staff member is
                                         ;; idle" came out true (hypscen).
                                         (if for-all?
                                             (list* :max-transformation-depth 0
                                                    (loop for (property value) on plain-properties by #'cddr
                                                          unless (eq property :max-transformation-depth)
                                                            append (list property value)))
                                             plain-properties))))
                     (t
                      (new-cyc-query sentence
                                     (if (and hypothetical-mt real-mt?) hypothetical-mt mt)
                                     plain-properties)))))
      (unwind-protect (ask sentence)
        (dolist (term made)
          (when (valid-constant? term)
            (ignore-errors (cyc-kill term))))))))

;; [Clyc] The server answers (#$thereExistExactly 3 ?X (#$isa ?X #$Planet)),
;; and the same with #$thereExistAtLeast 30 and #$thereExistAtMost 3, as true:
;; in a query the number is not looked at. The same is done here.
(defun query-plain-existentials (sentence)
  "SENTENCE with each counting quantifier among its logical operators made a
#$thereExists; SENTENCE itself when it has none."
  (cond ((or (atom sentence) (not (proper-list-p sentence)))
         sentence)
        ((and (member (first sentence)
                      (list #$thereExistExactly #$thereExistAtLeast #$thereExistAtMost))
              (= 4 (length sentence))
              (el-var? (third sentence)))
         (list #$thereExists (third sentence)
               (query-plain-existentials (fourth sentence))))
        ((member (first sentence)
                 (list #$and #$or #$not #$implies #$equiv #$xor #$forAll #$thereExists
                       #$ist #$knownSentence #$unknownSentence))
         (let ((args (mapcar #'query-plain-existentials (rest sentence))))
           (if (every #'eq args (rest sentence))
               sentence
               (cons (first sentence) args))))
        (t sentence)))

;; [Clyc] ((#$Kappa (?A ?B) <sentence>) x y) is <sentence> with x for ?A and
;; y for ?B, and ((#$Lambda (?A) <term>) x) likewise for a term. The server
;; answers such queries; nothing in LarKC expands them.
(defun query-apply-kappas (object)
  (cond ((or (atom object) (not (proper-list-p object)))
         object)
        ((and (consp (car object))
              (proper-list-p (car object))
              (member (caar object) (list #$Kappa #$Lambda))
              (= 3 (length (car object)))
              (listp (second (car object)))
              (every #'el-var? (second (car object)))
              (= (length (second (car object))) (length (cdr object))))
         (query-apply-kappas
          (sublis (mapcar #'cons (second (car object)) (cdr object))
                  (third (car object)))))
        (t (mapcar #'query-apply-kappas object))))

(defun query-properties-with-plain-limits (properties)
  "[Clyc] NEW. PROPERTIES with each limit that means 'none' written the way the
harness expects it: NIL for :max-number, :max-step, :max-time,
:max-transformation-depth and :max-proof-depth, and :positive-infinity for
:max-problem-count and :productivity-limit. (:max-number :positive-infinity
and :max-problem-count nil were type errors.) The same list when nothing
needs changing."
  (if (and (listp properties)
           (loop for (key value) on properties by #'cddr
                 thereis (or (and (eq value :positive-infinity)
                                  (member key '(:max-number :max-step :max-time
                                                :max-transformation-depth :max-proof-depth)))
                             (and (null value)
                                  (member key '(:max-problem-count :productivity-limit
                                                :removal-backtracking-productivity-limit))))))
      (loop for (key value) on properties by #'cddr
            append (list key
                         (cond ((and (eq value :positive-infinity)
                                     (member key '(:max-number :max-step :max-time
                                                   :max-transformation-depth :max-proof-depth)))
                                nil)
                               ((and (null value)
                                     (member key '(:max-problem-count :productivity-limit
                                                   :removal-backtracking-productivity-limit)))
                                :positive-infinity)
                               (t value))))
      properties))

(defun clyc-new-cyc-query-1 (sentence &optional mt query-properties)
  "[Cyc] Creates, runs, and destroys an inference.  Returns the results,
whose format is specified by the :return property of QUERY-PROPERTIES.
If :problem-store is specified in QUERY-PROPERTIES, uses that store,
otherwise creates a new one and destroys it afterwards.
@param QUERY-PROPERTIES query-properties-p; see the definition of
  query-properties-p for explanations of all query properties.
@return 0 results, format specified by :return property
@return 1 query-halt-reason-p, why the query halted
@return 2 nil or inference-p; the inference object used to carry out
this inference, if the inference was specified to be :continuable?
or :browsable?.  This inference object can be examined or continued.
One example use of the inference object is for sharing a problem store;
one can extract the problem store from the inference
 (@see inference-problem-store), and then start a new cyc query passing
in the :problem-store property with the value you got from the first
inference.  Don't forget to @xref destroy-problem-store when you're done.
@return 3 metrics, format specified by :metrics property"
  ;; [Clyc] A universally quantified sentence, or an implication with nothing
  ;; open in its antecedent, is answered by supposing; see
  ;; NEW-CYC-QUERY-VIA-HYPOTHESIS above.
  ;; [Clyc] A counting quantifier is asked as #$thereExists, and a compound
  ;; sentence under #$ist with a given microtheory is asked in that
  ;; microtheory; both as the server can be seen to do.
  ;; [Clyc] 2026-12-30: a question nested too deep is ill formed (see
  ;; CLYC-NESTED-TOO-DEEP?)
  (when (or (clyc-nested-too-deep? sentence) (clyc-nested-too-deep? mt))
    (return-from clyc-new-cyc-query-1 (values nil :ill-formed nil nil)))
  ;; [Clyc] 2026-12-30: and so is one with more variables than the engine
  ;; has (*VARIABLE-MAX*, 200): the canonicalizer did not come back from a
  ;; question with a thousand.
  (when (clyc-el-variable-count-exceeds? sentence *variable-max*)
    (return-from clyc-new-cyc-query-1 (values nil :ill-formed nil nil)))
  ;; [Clyc] 2026-12-30 (forms test illq): a :max-time that is no number and a
  ;; :problem-store that is no store are passed over, as on the server; each
  ;; was an error that came back as no answer and no halt reason.
  (when (and (proper-list-p query-properties) (evenp (length query-properties)))
    (let ((time (getf query-properties :max-time))
          (store (getf query-properties :problem-store)))
      (when (or (and time (not (realp time)))
                (and store (not (problem-store-p store))))
        (return-from clyc-new-cyc-query-1
          (new-cyc-query sentence mt
                         (loop for (property value) on query-properties by #'cddr
                               unless (or (and (eq property :max-time) (not (realp value)))
                                          (and (eq property :problem-store)
                                               (not (problem-store-p value))))
                                 append (list property value)))))))
  ;; [Clyc] "no limit" may be written either way for any limit
  (let ((normal (query-properties-with-plain-limits query-properties)))
    (unless (eq normal query-properties)
      (return-from clyc-new-cyc-query-1 (new-cyc-query sentence mt normal))))
  ;; [Clyc] 2026-12-27: (#$trueSentence S) as the whole question is S, and
  ;; (#$not (#$trueSentence S)) is (#$not S) unless S is an existential,
  ;; which stays one literal (server: no answer). Then a universal inside
  ;; the question is made one literal (CLYC-QUERY-ENCAPSULATE-UNIVERSALS in
  ;; czer-main.lisp), before the counting quantifiers are made plain and the
  ;; question is taken apart.
  (when (and (consp sentence) (proper-list-p sentence) (= 2 (length sentence)))
    (cond ((and (eq (first sentence) #$trueSentence)
                (consp (second sentence))
                (proper-list-p (second sentence)))
           (return-from clyc-new-cyc-query-1
             (new-cyc-query (second sentence) mt query-properties)))
          ((and (eq (first sentence) #$not)
                (consp (second sentence))
                (proper-list-p (second sentence))
                (= 2 (length (second sentence)))
                (eq (first (second sentence)) #$trueSentence)
                (consp (second (second sentence))))
           (return-from clyc-new-cyc-query-1
             (if (member (first (second (second sentence)))
                         (list #$thereExists #$thereExistAtLeast #$thereExistAtMost
                               #$thereExistExactly #$or))
                 (values nil :exhaust-total nil nil)
                 (new-cyc-query (list #$not (second (second sentence))) mt query-properties))))))
  (let ((encapsulated (clyc-query-encapsulate-universals sentence t)))
    (unless (equal encapsulated sentence)
      (return-from clyc-new-cyc-query-1 (new-cyc-query encapsulated mt query-properties))))
  (let ((plain (query-plain-existentials sentence)))
    (unless (eq plain sentence)
      (return-from clyc-new-cyc-query-1 (new-cyc-query plain mt query-properties))))
  ;; [Clyc] a #$Kappa or #$Lambda expression applied to arguments is
  ;; replaced by its body with the arguments put in
  (let ((applied (query-apply-kappas sentence)))
    (unless (equal applied sentence)
      (return-from clyc-new-cyc-query-1 (new-cyc-query applied mt query-properties))))
  (when (and (consp sentence)
             (eq (first sentence) #$ist)
             (proper-list-p sentence)
             (= 3 (length sentence))
             (hlmt-p (second sentence))
             (consp (third sentence))
             (member (first (third sentence))
                     (list #$and #$or #$not #$implies #$equiv #$xor #$forAll #$thereExists)))
    (return-from clyc-new-cyc-query-1
      (new-cyc-query (third sentence) (second sentence) query-properties)))
  ;; [Clyc] (#$not (#$thereExists ?X BODY)) says BODY fails for everything.
  ;; Left to the canonicalizer the variable came out free, and one case
  ;; where BODY fails was taken for an answer. As the server can be seen to
  ;; do (answers-test.sh notexists, steps-test.sh negfam): a conjunction
  ;; (#$and A B) is asked as "whatever is A is not B", by supposing; of
  ;; anything else nothing is concluded.
  (when (and (consp sentence)
             (eq (first sentence) #$not)
             (proper-list-p sentence)
             (= 2 (length sentence))
             (consp (second sentence))
             (eq (first (second sentence)) #$thereExists)
             (proper-list-p (second sentence))
             (= 3 (length (second sentence)))
             (el-var? (second (second sentence))))
    (let ((variable (second (second sentence)))
          (body (third (second sentence))))
      (return-from clyc-new-cyc-query-1
        (cond
          ;; the variable is not used: just the negation
          ((not (tree-find variable body))
           (new-cyc-query (list #$not body) mt query-properties))
          ((and (consp body) (eq (first body) #$and) (proper-list-p body) (cddr body))
            (new-cyc-query (list #$forAll variable
                                 (list #$implies (second body)
                                       (list #$not (if (cdddr body)
                                                       (cons #$and (cddr body))
                                                       (third body)))))
                           mt query-properties))
          (t (values nil :exhaust-total nil nil))))))
  ;; [Clyc] :conditional-sentence? t asks for an implication to be answered
  ;; by supposing its antecedent; the server calls any other sentence
  ;; ill-formed then. Without it an implication with a closed antecedent is
  ;; the plain truth function: it holds when the antecedent is known false
  ;; or the consequent is proved. A #$forAll is answered by supposing
  ;; (steps-test.sh hypscen).
  (when (getf query-properties :conditional-sentence?)
    (return-from clyc-new-cyc-query-1
      (if (and (consp sentence) (proper-list-p sentence)
               (= 3 (length sentence))
               (eq (first sentence) #$implies))
          (new-cyc-query-via-hypothesis sentence mt query-properties)
          (values nil :ill-formed nil nil))))
  (when (hypothetical-query-sentence? sentence)
    (return-from clyc-new-cyc-query-1
      (cond ((eq (first sentence) #$forAll)
             (new-cyc-query-via-hypothesis sentence mt query-properties))
            ;; A variable in the consequent: the server calls the question
            ;; ill-formed. Here the answers of the consequent are given,
            ;; each of which makes the implication true (not copied: true
            ;; and fuller; logic2-sweep.sh asks this of 261 facts).
            ((sentence-free-variables (third sentence))
             (new-cyc-query (third sentence) mt query-properties))
            (t
             (new-cyc-query (list #$or (list #$not (second sentence)) (third sentence))
                            mt query-properties)))))
  ;; [Clyc] A disjunctive query is answered one disjunct at a time; see
  ;; NEW-CYC-QUERY-VIA-DISJUNCTS below.
  (let ((disjuncts (query-top-level-disjuncts sentence mt)))
    (when disjuncts
      (return-from clyc-new-cyc-query-1
        (new-cyc-query-via-disjuncts disjuncts mt query-properties))))
  (let ((result nil)
        (halt-reason nil)
        (inference nil)
        (metrics nil)
        (timing-info nil)
        (timing-info-1 nil)
        (clock-time nil)
        (time-var (get-internal-real-time)))
    (let ((resource-tracking-env-var (get-internal-real-time)))
      (let ((*janus-within-something?* t))
        (catch-inference-abort halt-reason
          (when *new-cyc-trivial-query-enabled?*
            (multiple-value-setq (result halt-reason metrics)
              (new-cyc-trivial-query-int sentence mt query-properties)))
          (when (or (not *new-cyc-trivial-query-enabled?*)
                    (eq :non-trivial halt-reason))
            (let* ((input-query-properties (copy-list query-properties))
                   (input-static-properties (extract-query-static-properties input-query-properties))
                   (input-dynamic-properties (extract-query-dynamic-properties input-query-properties))
                   (overridden-query-properties (explicify-inference-mode-defaults query-properties))
                   (query-static-properties (extract-query-static-properties overridden-query-properties))
                   (query-dynamic-properties (extract-query-dynamic-properties overridden-query-properties))
                   (problem-store-private? (null (inference-properties-problem-store query-static-properties))))
              (setf inference (new-continuable-inference-int sentence mt input-static-properties query-static-properties))
              (set-inference-input-query-properties inference input-query-properties)
              (possibly-set-kbq-runstate-inference inference)
              (multiple-value-setq (result halt-reason inference metrics)
                (new-cyc-query-int inference input-dynamic-properties query-dynamic-properties problem-store-private?))))))
      (janus-note-query-finished sentence mt query-properties result halt-reason)
      (setf timing-info-1 (compute-with-process-resource-tracking-results resource-tracking-env-var)))
    (setf clock-time (/ (- (get-internal-real-time) time-var) internal-time-units-per-second))
    (setf timing-info (convert-process-resource-tracking-timing-info-to-seconds
                        (nadd-clock-time-to-process-resource-timing-info clock-time timing-info-1)))
    (setf metrics (update-query-metrics-wrt-timing-info metrics timing-info))
    (values result halt-reason inference metrics)))

;; [Clyc] 2026-12-31 (tools/tests/apiport-test.sh illask): asked through its
;; API port the server signals for an ill-formed question ("Formula (#$isa ?X)
;; was not well formed because: The #$arity of #$isa is 2."), for NEW-CYC-QUERY
;; and CYC-QUERY as for FI-ASK and ASK-VARIABLE, where at its own prompt the
;; value is NIL with the halt reason :ILL-FORMED. So for an API request
;; (*CLYC-API-REQUEST?*, see the end of ke.lisp) that halt reason is an error.
(deflexical *clyc-server-query-properties*
  '(:abduction-allowed? :add-restriction-layer-of-indirection?
    :allow-abnormality-checking? :allowed-modules :allowed-rules
    :allow-evaluatable-predicate-transformation?
    :allow-hl-predicate-transformation? :allow-indeterminate-results?
    :allow-unbound-predicate-transformation? :answer-language :block?
    :browsable? :cache-inference-results?
    :completeness-minimization-allowed? :compute-answer-justifications?
    :conditional-sentence? :continuable? :direction
    :disjunction-free-el-vars-policy :equality-reasoning-domain
    :equality-reasoning-method :evaluate-subl-allowed? :events
    :forbidden-rules :forget-extra-results? :forward-max-time
    :halt-conditions :inference-mode :intermediate-step-validation-level
    :maintain-term-working-set? :max-number :max-problem-count
    :max-proof-depth :max-step :max-time :max-transformation-depth
    :metrics :min-rule-utility :negation-by-failure? :new-terms-allowed?
    :non-explanatory-sentence :probably-approximately-done
    :problem-store :problem-store-name :productivity-limit :proof-spec
    :removal-allowed? :removal-backtracking-productivity-limit
    :result-uniqueness :return :rewrite-allowed?
    :transformation-allowed? :transitive-closure-mode)
  "[Clyc] NEW 2027-01-02. What (all-query-properties) gives on the OpenCyc 4.0
server.")

(defun clyc-check-query-properties (query-properties)
  "[Clyc] NEW 2027-01-02. The server refuses a query property it does not
know (:FOO, also :MAX-PROOF-COUNT) with this error; Clyc passed it over, so
a misspelt limit went unnoticed."
  (when (and (listp query-properties) (evenp (or (ignore-errors (list-length query-properties)) 1)))
    (loop for (key nil) on query-properties by #'cddr
          do (unless (or (member key *clyc-server-query-properties*)
                         (query-property-p key))
               (error "Got invalid type for object: ~s. Wanted type: QUERY-PROPERTY-P Actual type: ~a"
                      key (if (symbolp key) "SYMBOL" (type-of key)))))))

(defun new-cyc-query (sentence &optional mt query-properties)
  "[Cyc] Creates, runs, and destroys an inference. Returns the results, why the query halted, the inference when it is kept, and the metrics."
  (clyc-check-query-properties query-properties)
  (multiple-value-bind (results halt-reason inference metrics)
      ;; [Clyc] 2027-01-01 (random property scenarios rz6, rz9, rz11):
      ;; :min-rule-utility N. The server uses no rule whose historical
      ;; utility (TRANSFORMATION-RULE-HISTORICAL-UTILITY, from how often
      ;; the rule has succeeded) is below N; the property was passed over
      ;; here. It is the pruning threshold that
      ;; TRANSFORMATION-RULE-HAS-INSUFFICIENT-HISTORICAL-UTILITY? reads.
      (let ((min-utility (ignore-errors (getf query-properties :min-rule-utility)))
            ;; [Clyc] a fresh cache of the rules' requirement checks for
            ;; this question (inference-worker-transformation.lisp)
            (*clyc-rule-requirement-cache* nil))
        (declare (special *clyc-rule-requirement-cache*))
        (if (realp min-utility)
            (let ((*transformation-rule-historical-utility-pruning-threshold* min-utility))
              (declare (special *transformation-rule-historical-utility-pruning-threshold*))
              (clyc-new-cyc-query-1 sentence mt query-properties))
            (clyc-new-cyc-query-1 sentence mt query-properties)))
    (when (and (eq halt-reason :ill-formed)
               (boundp '*clyc-api-request?*)
               (symbol-value '*clyc-api-request?*))
      (error "Formula ~s was not well formed because: ~s" sentence
             (ignore-errors (why-not-wff-ask sentence mt))))
    ;; [Clyc] 2027-01-02: a question answered on the quick path had NIL for
    ;; the metric :COMPLETE-TOTAL-TIME; the server always gives a number.
    (let ((wanted (and (listp query-properties) (ignore-errors (getf query-properties :metrics)))))
      (when (and (consp wanted) (consp metrics)
                 (eql (ignore-errors (list-length wanted)) (ignore-errors (list-length metrics))))
        (loop for name in wanted
              for cell on metrics
              when (and (member name '(:complete-total-time :complete-user-time
                                       :complete-system-time :total-time))
                        (null (car cell)))
                do (setf (car cell) 0)
              ;; [Clyc] 2027-01-02: :ANSWER-COUNT counted the answers of
              ;; the quick path before the same bindings found twice were
              ;; dropped (21,685 for the 20,913 answers of (#$arg2Isa ?R ?C)
              ;; with no productivity limit; the server: 20,913).
              when (and (eq name :answer-count)
                        (integerp (car cell))
                        (listp results)
                        (> (car cell) (length results)))
                do (setf (car cell) (length results)))))
    ;; [Clyc] 2027-01-02: the halt reason :EXHAUST of a continuable question
    ;; is no longer set here (it was, for every question at depth 0): it
    ;; comes from the problems the strategy leaves set aside, see
    ;; BALANCED-STRATEGY-CHOOSES-TO-LEAVE-PROBLEM-SET-ASIDE?.
    (values results halt-reason inference metrics)))

(defun update-query-metrics-wrt-timing-info (metrics timing-info)
  (when metrics
    ;; [Clyc] the three extractions were stripped (10258, 10257, 10259);
    ;; the process times are not tracked and are reported as NIL
    (let ((complete-user-time (and (consp timing-info) (ignore-errors (getf timing-info :user-time))))
          (complete-system-time (and (consp timing-info) (ignore-errors (getf timing-info :system-time))))
          ;; [Clyc] 2027-01-02: always a number of seconds, as on the
          ;; server (a quick question gave NIL, a slow one a ratio)
          (complete-total-time (let ((time (and (consp timing-info)
                                                (ignore-errors (getf timing-info :wall-clock-time)))))
                                 (if (realp time) (float time 1.0d0) 0))))
      (setf metrics (nsubstitute complete-user-time :complete-user-time metrics))
      (setf metrics (nsubstitute complete-system-time :complete-system-time metrics))
      (setf metrics (nsubstitute complete-total-time :complete-total-time metrics))))
  metrics)

(defun new-cyc-query-from-dnf (dnf mt &optional scoped-vars query-properties)
  "[Cyc] Like @xref new-cyc-query except skips the canonicalization step by taking a
canonicalized DNF as input.
@param SCOPED-VARS; the variables assumed to be scoped (i.e. not free) in DNF.
@param QUERY-PROPERTIES query-properties-p; see the definition of
  query-properties-p for explanations of all query properties."
  (declare (type list scoped-vars))
  (let ((result nil)
        (halt-reason nil)
        (inference nil)
        (metrics nil)
        (timing-info nil)
        (timing-info-1 nil)
        (clock-time nil)
        (time-var (get-internal-real-time)))
    (let ((resource-tracking-env-var (get-internal-real-time)))
      (catch-inference-abort halt-reason
        (when *new-cyc-trivial-query-enabled?*
          (multiple-value-setq (result halt-reason metrics)
            (new-cyc-trivial-query-from-dnf-int dnf mt scoped-vars query-properties)))
        (when (or (not *new-cyc-trivial-query-enabled?*)
                  (eq :non-trivial halt-reason))
          (let* ((input-query-properties (copy-list query-properties))
                 (input-static-properties (extract-query-static-properties input-query-properties))
                 (input-dynamic-properties (extract-query-dynamic-properties input-query-properties))
                 (overridden-query-properties (explicify-inference-mode-defaults query-properties))
                 (query-static-properties (extract-query-static-properties overridden-query-properties))
                 (query-dynamic-properties (extract-query-dynamic-properties overridden-query-properties))
                 (problem-store-private? (null (inference-properties-problem-store query-static-properties))))
            (setf inference (new-continuable-inference-from-dnf-int dnf mt scoped-vars input-static-properties query-static-properties))
            (set-inference-input-query-properties inference input-query-properties)
            (multiple-value-setq (result halt-reason inference metrics)
              (new-cyc-query-int inference input-dynamic-properties query-dynamic-properties problem-store-private?)))))
      (setf timing-info-1 (compute-with-process-resource-tracking-results resource-tracking-env-var)))
    (setf clock-time (/ (- (get-internal-real-time) time-var) internal-time-units-per-second))
    (setf timing-info (convert-process-resource-tracking-timing-info-to-seconds
                        (nadd-clock-time-to-process-resource-timing-info clock-time timing-info-1)))
    (setf metrics (update-query-metrics-wrt-timing-info metrics timing-info))
    (values result halt-reason inference metrics)))

(defun new-cyc-query-int (inference input-dynamic-properties query-dynamic-properties problem-store-private?)
  (let* ((*clyc-cache-proofs-now?*
           (and (inference-properties-cache-inference-results?
                 (extract-inference-dynamic-properties query-dynamic-properties))
                (clyc-cacheable-question? (ignore-errors (inference-input-el-query inference)))))
         (inference-dynamic-properties (extract-inference-dynamic-properties query-dynamic-properties))
         (destroy-store? (and problem-store-private?
                              (not (inference-properties-browsable? inference-dynamic-properties))))
         (browsable? (inference-properties-browsable? inference-dynamic-properties)))
    (when destroy-store?
      (let ((store (inference-problem-store inference)))
        (note-problem-store-destruction-imminent store)))
    (let ((results nil)
          (halt-reason nil)
          (continued-inference nil)
          (metrics nil))
      (if (continuable-inference-p inference)
          (multiple-value-setq (results halt-reason continued-inference metrics)
            (continue-inference-int inference input-dynamic-properties query-dynamic-properties))
          ;; [Clyc] stripped (36247). RECONSTRUCTED: an inference that cannot be
          ;; run was settled when it was prepared, so its status is the answer:
          ;; an ill-formed or contradictory query has no results and a
          ;; tautology has the one empty binding set.
          (let ((status (inference-status inference)))
            (setf results (if (eq status :tautology) (list nil) nil)
                  halt-reason status
                  metrics nil)))
      (let ((inference-problem-store (inference-problem-store inference))
            (destroy-inference? (not browsable?)))
        (when destroy-inference?
          (destroy-inference inference))
        (when destroy-store?
          (destroy-problem-store inference-problem-store)))
      (if browsable?
          (values results halt-reason inference metrics)
          (values results halt-reason nil metrics)))))

;; (defun new-continuable-inference (sentence &optional mt query-properties) ...) -- active declareFunction, no body

(defun new-continuable-inference-int (sentence &optional mt input-static-properties query-static-properties)
  (multiple-value-bind (inference-static-properties non-explanatory-sentence problem-store-private? store)
      (extract-some-inference-properties query-static-properties)
    (let* ((hypothesize? (getf inference-static-properties :conditional-sentence?))
           (disjunction-free-el-vars-policy (inference-properties-disjunction-free-el-vars-policy inference-static-properties))
           (strategy-type (strategy-type-from-sentence-and-static-properties sentence mt query-static-properties))
           (inference (simplest-inference-prepare-new store sentence mt strategy-type disjunction-free-el-vars-policy hypothesize? non-explanatory-sentence problem-store-private?)))
      (initialize-inference-properties inference input-static-properties inference-static-properties query-static-properties)
      inference)))

;; (defun new-continuable-inference-from-dnf (dnf mt &optional scoped-vars query-properties) ...) -- active declareFunction, no body

(defun new-continuable-inference-from-dnf-int (dnf mt scoped-vars input-static-properties query-static-properties)
  (multiple-value-bind (inference-static-properties non-explanatory-sentence problem-store-private? store)
      (extract-some-inference-properties query-static-properties)
    (let* ((strategy-type (strategy-type-from-dnf-and-static-properties dnf mt query-static-properties))
           (inference (simplest-inference-prepare-new-from-dnf store dnf mt strategy-type scoped-vars non-explanatory-sentence problem-store-private?)))
      (initialize-inference-properties inference input-static-properties inference-static-properties query-static-properties)
      inference)))

(defun extract-some-inference-properties (query-static-properties)
  (let* ((inference-static-properties (extract-inference-static-properties query-static-properties))
         (non-explanatory-sentence (getf inference-static-properties :non-explanatory-sentence))
         (problem-store-private? (null (inference-properties-problem-store query-static-properties)))
         (store (problem-store-from-properties query-static-properties)))
    (values inference-static-properties non-explanatory-sentence problem-store-private? store)))

(defun initialize-inference-properties (inference input-static-properties inference-static-properties query-static-properties)
  (set-inference-input-query-properties inference input-static-properties)
  (inference-set-static-properties inference inference-static-properties)
  (let* ((strategy (simplest-inference-strategy inference))
         (strategy-static-properties (extract-strategy-static-properties query-static-properties)))
    (strategy-initialize-properties strategy strategy-static-properties))
  inference)

(defun problem-store-from-properties (static-properties)
  (let ((problem-store (inference-properties-problem-store static-properties)))
    (if problem-store
        problem-store
        (let ((problem-store-properties (extract-problem-store-properties-from-query-static-properties static-properties)))
          (new-problem-store problem-store-properties)))))

(defun extract-problem-store-properties-from-query-static-properties (query-static-properties)
  (filter-plist query-static-properties #'problem-store-property-p))

;; [Clyc] declared with no body. RECONSTRUCTED after NEW-CYC-QUERY, which
;; passes the same two property lists.
(defun continue-inference (inference &optional query-properties)
  "Run a suspended continuable INFERENCE further, under QUERY-PROPERTIES
(:max-number, :max-time and the other dynamic ones). Returns the new answers,
the reason it stopped, the inference and the metrics."
  ;; [Clyc] 2027-01-02, from the server (tools/tests/contq4-forms.txt):
  ;; whether it can be continued again is one of the properties of each run
  ;; and is NIL when not given, so a run continued with no properties ends
  ;; :EXHAUST-TOTAL; and an inference that cannot be continued is refused
  ;; with an error (Clyc gave no answers and the old halt reason).
  (let ((dynamic-properties (extract-query-dynamic-properties query-properties)))
    (unless (continuable-inference-p inference)
      (error "Got invalid type for object: ~a. Wanted type: CONTINUABLE-INFERENCE-P Actual type: ~a"
             inference (type-of inference)))
    (continue-inference-int inference dynamic-properties dynamic-properties)))

(defun continue-inference-int (inference input-dynamic-properties overridden-dynamic-properties)
  (inference-update-properties inference input-dynamic-properties overridden-dynamic-properties)
  (consider-switching-strategies inference)
  (reset-inference-new-answers inference)
  (within-controlling-inference inference
    (inference-run inference))
  (inference-postprocess inference))

(defun inference-update-properties (inference input-dynamic-properties query-dynamic-properties)
  (let ((inference-dynamic-properties (extract-inference-dynamic-properties query-dynamic-properties)))
    (if (prepared-inference-p inference)
        (progn
          (inference-update-dynamic-properties inference inference-dynamic-properties)
          (strengthen-query-properties-using-inference inference))
        (inference-update-dynamic-properties inference inference-dynamic-properties)))
  (update-inference-input-query-properties inference input-dynamic-properties)
  (let* ((strategy-dynamic-properties (extract-strategy-dynamic-properties query-dynamic-properties))
         (strategy (simplest-inference-strategy inference)))
    (strategy-update-properties strategy strategy-dynamic-properties))
  (finalize-problem-store-properties (inference-problem-store inference))
  inference)

(defun inference-postprocess (inference)
  (declare (type inference inference))
  (let ((result nil)
        (halt-reason nil)
        (return-inference nil)
        (metrics nil))
    (with-inference-error-handling halt-reason
      (when (not (valid-inference-p inference))
        (error "Inference was destroyed while running."))
      (let ((answers (inference-all-new-answers inference)))
        (setf halt-reason (inference-suspend-status inference))
        (when (inference-browsable? inference)
          (setf return-inference inference))
        (setf metrics (inference-compute-metrics inference))
        (setf result (inference-result-from-answers inference answers))
        (when (inference-forget-extra-results? inference)
          ;; Likely filters down to max-number results;
          ;; debug path: 36245, non-debug path: 36246
          ;; [Clyc] was (missing-larkc 36245): with :forget-extra-results?
          ;; only the first :max-number results are returned
          (let ((max-number (inference-max-number inference)))
            (when (and (integerp max-number) (listp result) (> (length result) max-number))
              (setf result (subseq result 0 max-number)))))
        (when (inference-cache-results? inference)
          ;; [Clyc] was (missing-larkc 35551), the caching of each answer
          ;; for :cache-inference-results?. RECONSTRUCTED 2026-12-30 from
          ;; the server's behaviour (clyc-cache-inference-results, in
          ;; api-functions5-clyc.lisp).
          ;; (done as each rule's proof is made: *clyc-cache-proofs-now?*)
          ;; An answer with a new function term may be there twice, as
          ;; found by the rule and as stored a moment later: once is enough.
          (when (and (listp result) (eq :bindings (inference-return-type inference)))
            (setf result (remove-duplicates
                          result :from-end t
                          :test (lambda (a b)
                                  (equal (ignore-errors (inference-answer-hl-to-el a))
                                         (ignore-errors (inference-answer-hl-to-el b))))))))))
    (values result halt-reason return-inference metrics)))

(defun inference-result-from-answers (inference answers)
  (let ((answer-language (inference-answer-language inference))
        (return-type (inference-return-type inference))
        (result nil))
    (declare (ignore answer-language))
    (let ((pcase-var return-type))
      (cond
        ((eql pcase-var :answer)
         (setf result answers))
        ((eql pcase-var :bindings)
         (setf result (inference-result-from-answers-via-template answers :bindings)))
        ((eql pcase-var :supports)
         (setf result (inference-result-from-answers-via-template answers :supports)))
        ((eql pcase-var :bindings-and-supports)
         (setf result (inference-result-from-answers-via-template answers '(:bindings :supports))))
        ((eql pcase-var :bindings-and-hypothetical-bindings)
         ;; [Clyc] both parts were stripped (35766, 36248): the bindings as
         ;; for :bindings, and the bindings the inference made for a
         ;; hypothesized antecedent
         (let ((hypothetical-bindings
                 (ignore-errors (inference-hypothetical-bindings inference))))
           (setf result (list
                          (inference-result-from-answers-via-template answers :bindings)
                          hypothetical-bindings))))
        (t
         (cond
           ((inference-template-return-type-p return-type)
            (let ((template
                    ;; Likely extracts the template from the return type spec
                    ;; [Clyc] was (missing-larkc 36251): (:template <template>)
                    (second return-type)))
              (setf result (inference-result-from-answers-via-template answers template))))
           ;; [Clyc] a test for another special return type and its handling
           ;; were stripped here (36499, 36249); a return type that is not
           ;; known is an error, as below
           (t
            (error "Unexpected return type specified: ~a" return-type))))))
    result))

;; (defun inference-result-from-all-answers (inference) ...) -- active declareFunction, no body
;; (defun inference-template-return-type-template (return-type) ...) -- active declareFunction, no body

(defun inference-result-from-answers-via-template (answers template)
  (let ((process-supports? (simple-tree-find? :supports template))
        (results nil))
    (dolist (answer answers)
      (let* ((v-bindings (inference-answer-result-bindings answer))
             (result (inference-one-result-from-bindings-via-template v-bindings template)))
        (cond ((not process-supports?)
               (push result results))
              ;; [Clyc] 2026-12-29 (forms test qprops2): an answer of a query
              ;; asked with :compute-answer-justifications? NIL has no
              ;; justification; the server still returns it, with NIL for
              ;; its supports
              ((null (inference-answer-justifications answer))
               (push (subst nil :supports result) results))
              (t
               (dolist (justification (inference-answer-justifications answer))
                 (let* ((supports (inference-answer-justification-supports justification))
                        (support-result (subst supports :supports result)))
                   (push support-result results)))))))
    (nreverse results)))

;; (defun inference-result-from-binding-lists-via-template (binding-lists template) ...) -- active declareFunction, no body

(defun inference-one-result-from-bindings-via-template (v-bindings template)
  (let ((result template))
    (setf result (apply-bindings v-bindings result))
    (when (simple-tree-find? :bindings result)
      (setf result (subst v-bindings :bindings result)))
    result))

;; (defun inference-answers-via-format (inference format) ...) -- active declareFunction, no body
;; (defun inference-all-answer-result-bindings (inference) ...) -- active declareFunction, no body
;; (defun filter-out-extra-inference-results (result inference) ...) -- active declareFunction, no body
;; (defun handle-non-continuable-inference-status (inference) ...) -- active declareFunction, no body
;; (defun inference-answers-to-bindings (answers answer-language) ...) -- active declareFunction, no body
;; (defun inference-answer-to-bindings (answer answer-language) ...) -- active declareFunction, no body

(defun inference-answer-el-bindings (answer)
  (let ((answer-bindings (inference-answer-bindings answer)))
    (inference-bindings-hl-to-el answer-bindings)))

(defun inference-bindings-hl-to-el (hl-bindings)
  (let ((el-bindings nil))
    (dolist (binding hl-bindings)
      (destructuring-bind (variable . value) binding
        (let ((el-value (inference-answer-hl-to-el value)))
          (push (make-variable-binding variable el-value) el-bindings))))
    (setf el-bindings (nreverse el-bindings))
    el-bindings))

(defun inference-answer-hl-to-el (expression)
  (setf expression (assertion-expand expression))
  (setf expression (nart-expand expression))
  expression)

;; (defun inference-answer-supports (answer) ...) -- active declareFunction, no body
;; (defun inference-answer-bindings-and-supports (answer) ...) -- active declareFunction, no body
;; (defun inference-answer-el-bindings-and-supports (answer) ...) -- active declareFunction, no body

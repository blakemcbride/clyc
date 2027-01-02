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

(deflexical *default-tva-check-cost* 2)

;; Functions in declareFunction order:

(defun clyc-predicate-has-no-facts? (pred)
  (and (fort-p pred)
       (every (lambda (p) (and (fort-p p) (zerop (num-predicate-extent-index p))))
              (cons pred (append (ignore-errors (all-spec-predicates pred))
                                 (ignore-errors (all-spec-inverses pred)))))))

(defun tva-pos-preference (asent bindable-vars strategic-context)
  (let* ((inference (strategic-context-inference strategic-context))
         (allow-all? (null inference))
         (check-allowed? (or allow-all?
                              (inference-allows-use-of-module? inference
                                (find-hl-module-by-name :removal-tva-check))))
         (unify-allowed? (or allow-all?
                              (inference-allows-use-of-module? inference
                                (find-hl-module-by-name :removal-tva-unify))))
         (unify-closure-allowed? (or allow-all?
                                     (inference-allows-use-of-module? inference
                                       (find-hl-module-by-name :removal-tva-unify-closure)))))
    (when (and inference
               (eq :none (inference-transitive-closure-mode inference)))
      (setf unify-closure-allowed? nil))
    (cond
      ((not check-allowed?)
       (if (and (not unify-allowed?)
                (not unify-closure-allowed?))
           nil
           :preferred))
      ((fully-bound-p asent)
       :preferred)
      ;; [Clyc] 2026-12-26: a predicate with no fact at all, under itself or
      ;; a spec predicate, has nothing for the tva modules to find, so the
      ;; open literal is the best place to start a join. The forward rule
      ;; with (#$identityPreservedUnder ?C ?F) and
      ;; (#$functionCorrespondingPredicate ?F ?P ?N) joined 2,451 functions
      ;; for every new collection before finding that out: restoring the
      ;; rule that gives function terms their #$resultIsa types took hours.
      ((clyc-predicate-has-no-facts? (atomic-sentence-predicate asent))
       :preferred)
      ((and (tva-cache-enabled-p)
            (formula-matches-pattern asent '(:fully-bound :anything :fully-bound))
            (tva-cache-predicate-index-arg-cached-p (atomic-sentence-predicate asent) 2))
       :preferred)
      ((and (tva-cache-enabled-p)
            (formula-matches-pattern asent '(:fully-bound :fully-bound :anything))
            (tva-cache-predicate-index-arg-cached-p (atomic-sentence-predicate asent) 1))
       :preferred)
      ((and (fort-p (atomic-sentence-predicate asent))
            (removal-tva-required asent)
            (tva-applicable-to-some-bindable-arg? asent bindable-vars))
       (cond
         ((not (tva-asent-has-fully-bound-arg? asent))
          ;; [Clyc] was :disallowed
          :grossly-dispreferred)
         ((eq :tactical strategic-context)
          :dispreferred)
         ((and unify-closure-allowed?
               (eq :all (inference-transitive-closure-mode inference)))
          :preferred)
         ((and (not unify-allowed?)
               (not unify-closure-allowed?))
          :grossly-dispreferred)
         (t :dispreferred)))
      (t nil))))

(defun tva-asent-has-fully-bound-arg? (asent)
  (let ((found-fully-bound-arg? nil))
    (dolist (arg (formula-args asent :ignore))
      (when found-fully-bound-arg? (return))
      (when (fully-bound-p arg)
        (setf found-fully-bound-arg? t)))
    found-fully-bound-arg?))

(defun tva-applicable-to-some-bindable-arg? (asent bindable-vars)
  (let ((applicable? nil)
        (tva-asent-pred (atomic-sentence-predicate asent))
        (argnum 0))
    (dolist (arg (formula-args asent :ignore))
      (when applicable? (return))
      (incf argnum)
      (when (tree-find-any bindable-vars arg)
        (when (any-tva-for-arg? tva-asent-pred argnum)
          (setf applicable? t))))
    applicable?))

;; POSSIBLE-TVA-CHECK-SOLVED-BY-OTHER-HL-MODULE is defined below, with the other [Clyc] functions.
;; (defun tva-determine-lookup-success (asent) ...) -- active declareFunction, no body
;; (defun tva-determine-genl-preds-success (asent) ...) -- active declareFunction, no body
;; (defun tva-determine-genl-preds-lookup-int (asent) ...) -- active declareFunction, no body
;; (defun tva-determine-genl-inverse-success (asent) ...) -- active declareFunction, no body
;; (defun tva-determine-genl-inverse-lookup-int (asent) ...) -- active declareFunction, no body
;; (defun tva-check (asent &optional sense) ...) -- active declareFunction, no body
;; (defun tva-justify (asent &optional sense) ...) -- active declareFunction, no body
;; (defun tva-max-floor-mts-of-just (asent) ...) -- active declareFunction, no body
;; (defun inference-tva-check (asent &optional sense) ...) -- active declareFunction, no body
;; (defun inference-tva-unify (asent &optional sense) ...) -- active declareFunction, no body
;; (defun inference-tva-justify (asent &optional sense) ...) -- active declareFunction, no body
;; (defun inference-tva-max-floor-mts (asent) ...) -- active declareFunction, no body
;; (defun make-tva-support (asent) ...) -- active declareFunction, no body

(defun removal-tva-required (asent)
  "[Cyc] Return booleanp. Whether ASENT meets the requirements to be proved by :tva"
  (let ((predicate (atomic-sentence-predicate asent)))
    (and (fort-p predicate)
         (or (some-tva-for-predicate predicate)
             (some-cva-for-predicate predicate))
         (not (tree-find-if #'fast-non-skolem-indeterminate-term? asent)))))

(defun removal-tva-check-required (asent &optional sense)
  (declare (ignore sense))
  (removal-tva-required asent))

;;; [Clyc] The functions from here to REMOVAL-TVA-CHECK-EXPAND are NEW. The
;;; originals (TVA-CHECK, INFERENCE-TVA-UNIFY, REMOVAL-TVA-UNIFY-ITERATOR and
;;; the tva-inference files under them) were stripped; these do the same job
;;; from the meaning of the two predicates:
;;;   (#$transitiveViaArg P T N)         (P ... a ...) and (T a b) give (P ... b ...)
;;;   (#$transitiveViaArgInverse P T N)  (P ... a ...) and (T b a) give (P ... b ...)
;;; with a and b in argument place N. So an assertion can stand in for the
;;; literal when each bound argument of the literal can be reached from the
;;; assertion's; an open argument is answered by the assertion's value.

(defparameter *tva-closure-limit* 5000
  "A closure with more terms than this is not used: the literal is too general
for this module to enumerate.")

(defvar *tva-closure-follows-inverses?* t)
(defvar *tva-unify?* nil
  "T while REMOVAL-TVA-UNIFY-ITERATOR answers an open literal.")

(defun tva-specs (pred)
  "A list of (ARGNUM TRANSITIVE-PREDICATE DIRECTION) for PRED. DIRECTION is :UP
when an asserted argument may be replaced by anything above it and :DOWN when
by anything below it."
  ;; [Clyc] The declarations are read in the microtheory of the question:
  ;; one asserted in a more specific microtheory does not count (tvafam).
  (let ((specs nil))
    (loop for (meta-pred direction) in (list (list #$transitiveViaArg :up)
                                             (list #$transitiveViaArgInverse :down))
          do (dolist (assertion (ignore-errors (gather-gaf-arg-index pred 1 meta-pred)))
               (let ((formula (gaf-formula assertion)))
                 (when (and (= 4 (length formula))
                            (fort-p (third formula))
                            (integerp (fourth formula)))
                   (pushnew (list (fourth formula) (third formula) direction) specs
                            :test #'equal)))))
    specs))

;; [Clyc] The walk is kept for the last few (TRANS NODE DIRECTION) while the
;; KB and the microtheories in view stay the same. A forward rule checked
;; (#$identityPreservedUnder #$Dog F) for each of 2,393 functions F, and the
;; walk above #$Dog by #$subsetOf (which #$genls specializes) was made anew
;; for every one: asserting (#$isa #$Dog #$Collection) took 15 seconds.
(defglobal *tva-closure-walk-cache* nil
  "A list of (KEY . NODES), newest first.")

(defun tva-closure-by-walk (trans node direction)
  (let* ((key (list trans node direction *mt* *relevant-mt-function* *relevant-mts*
                    (assertion-count) (id-index-next-id *assertion-from-id*)))
         (entry (assoc key *tva-closure-walk-cache* :test #'equal)))
    (unless entry
      (let ((preds (adjoin trans (ignore-errors (all-spec-predicates trans))))
            (seen (list node))
            (frontier (list node)))
        (loop while (and frontier (<= (length seen) *tva-closure-limit*))
              do (let ((next nil))
                   (dolist (current frontier)
                     (when (indexed-term-p current)
                       ;; [Clyc] 2026-12-26: only the predicates CURRENT
                       ;; has facts with in that place. #$subsetOf has
                       ;; many spec predicates, and asking the index for
                       ;; each at every node made one walk take seconds.
                       (dolist (pred (let ((here (ignore-errors
                                                  (key-gaf-arg-index current (if (eq direction :up) 1 2)))))
                                       (if (< (length here) (length preds))
                                           (remove-if-not (lambda (p) (member p preds)) here)
                                           (remove-if-not (lambda (p) (member p here)) preds))))
                         (dolist (value (ignore-errors
                                         (if (eq direction :up)
                                             (pred-values current pred 1 2)
                                             (pred-values current pred 2 1))))
                           (unless (member value seen :test #'equal)
                             (push value seen)
                             (push value next))))
                       ;; [Clyc] 2026-12-29 (countforms test fwdjoin1, line
                       ;; 68): a symmetric spec predicate is read from the
                       ;; other place too. After a forward rule concluded
                       ;; (#$coExtensional #$PurposefulAction
                       ;; #$CycLSentence-Assertible), the server's walk
                       ;; above #$CycLAssertion by #$subsetOf goes on from
                       ;; #$CycLSentence-Assertible to #$PurposefulAction
                       ;; and its 34 coverings.
                       (dolist (pred (remove-if-not
                                      (lambda (p)
                                        (and (member p preds)
                                             (ignore-errors (symmetric-predicate? p))))
                                      (ignore-errors
                                       (key-gaf-arg-index current (if (eq direction :up) 2 1)))))
                         (dolist (value (ignore-errors
                                         (if (eq direction :up)
                                             (pred-values current pred 2 1)
                                             (pred-values current pred 1 2))))
                           (unless (member value seen :test #'equal)
                             (push value seen)
                             (push value next))))))
                   (setf frontier next)))
        (setf entry (cons key seen))
        (push entry *tva-closure-walk-cache*)
        (when (> (length *tva-closure-walk-cache*) 64)
          (setf *tva-closure-walk-cache* (subseq *tva-closure-walk-cache* 0 64)))))
    ;; [Clyc] 2026-12-26: an entry that is used moves to the front. The
    ;; walk above one collection was pushed out by the walks for sixteen
    ;; functions and made again, 150 times in one forward question.
    (unless (eq entry (first *tva-closure-walk-cache*))
      (setf *tva-closure-walk-cache*
            (cons entry (delete entry *tva-closure-walk-cache* :test #'eq))))
    (copy-list (cdr entry))))

;; [Clyc] NEW. The closures are asked for again and again in one question
;; (the cost of a tactic, then the tactic itself, for every problem with the
;; same collection): in (#$relationExistsAll P ?C ?V) at depth 2 three quarters
;; of 36 seconds went into walking the same hierarchies (steps-test.sh
;; macscen). An answer is kept while no assertion is made or removed, for
;; the same microtheory relevance.
(defglobal *tva-closure-cache* (make-hash-table :test #'equal))
(defglobal *tva-closure-cache-stamp* nil)

(defun tva-closure (trans node direction)
  "The terms above NODE (DIRECTION :UP) or below it (:DOWN) by the transitive
predicate TRANS, without NODE; or :TOO-MANY."
  (let ((stamp (cons (assertion-count) (id-index-next-id *assertion-from-id*)))
        (key (list trans node direction *tva-closure-follows-inverses?* *tva-unify?*
                   *mt* *relevant-mt-function* *relevant-mts*
                   (and (eq trans #$genls) (eq direction :down) (tva-genls-down-limit)))))
    (unless (and (equal stamp *tva-closure-cache-stamp*)
                 (< (hash-table-count *tva-closure-cache*) 2000))
      (clrhash *tva-closure-cache*)
      (setf *tva-closure-cache-stamp* stamp))
    (multiple-value-bind (cached found?) (gethash key *tva-closure-cache*)
      (if found?
          (if (listp cached) (copy-list cached) cached)
          (let ((result (tva-closure-uncached trans node direction)))
            (setf (gethash key *tva-closure-cache*)
                  (if (listp result) (copy-list result) result))
            result)))))

(defun tva-genls-down-limit ()
  "The most specs (by the KB's estimate) a collection may have for its specs
to be enumerated: a hundredth of the productivity limit of the question being
answered, NIL when that has no limit, 20,000 outside a question."
  (let ((limit (cond ((and (boundp '*controlling-strategy*)
                           (strategy-p *controlling-strategy*))
                      (ignore-errors (strategy-productivity-limit *controlling-strategy*)))
                     ;; a question of one literal is answered with no strategy
                     (t *clyc-trivial-query-productivity-limit*))))
    (cond ((eq limit :positive-infinity) nil)
          ((and (realp limit) (plusp limit)) (/ limit 100))
          (t 20000))))

(defun tva-closure-uncached (trans node direction)
  (let ((nodes
          (cond ((not (fort-p node)) nil)
                ;; [Clyc] Going down #$genls the server decides by the KB's
                ;; estimate of the number of specs, and the line is 20,000:
                ;; it closes (#$arg1Isa ?X #$Artifact-NonAgentive) (estimate
                ;; 19,758, 13,502 specs) and not (#$arg1Isa ?X #$Action)
                ;; (20,180, 10,957 specs). answers-test.sh tvap, tvap2.
                ;; [Clyc] 2026-12-31: that line is the productivity limit of
                ;; the question (2,000,000 by default; a tactic's
                ;; productivity is a hundred times its cost). Asked of the
                ;; server: #$Action closes at a limit of 2,020,000 (1,799
                ;; answers, 42 without), and with :positive-infinity
                ;; (#$arg1Genl ?X #$Event) gives 825 and not 222, which is
                ;; what its browser's literal query shows.
                ((and (eq trans #$genls) (eq direction :down))
                 (return-from tva-closure-uncached
                   (let ((limit (tva-genls-down-limit)))
                     (if (and limit
                              (>= (or (ignore-errors (spec-cardinality node)) 0) limit))
                         :too-many
                         (remove node (all-specs node))))))
                ((eq trans #$genls) (all-genls node))
                ((eq trans #$genlPreds)
                 ;; [Clyc] the server's closure also follows #$genlInverse
                 ;; links: (#$typedGenlInverse ?X #$parts) includes #$runsOS,
                 ;; whose asserted value reaches #$parts only that way
                 ;; (not for #$genlInverse and #$genlPreds themselves,
                 ;; which the server answers from the hierarchy)
                 (cond ((not *tva-closure-follows-inverses?*)
                        (if (eq direction :up)
                            (all-genl-predicates node)
                            (all-spec-predicates node)))
                       ((eq direction :up)
                        ;; Upward the server follows #$genlInverse for a
                        ;; closed question only: (#$strictlyFunctionalInArgs
                        ;; #$blockSubsumesInstruction ?Y) gives nothing,
                        ;; though the predicate's genl-inverse has a 2, and
                        ;; the closed question with 2 is true by :tva
                        ;; (answers test sampand2).
                        (if *tva-unify?*
                            (all-genl-predicates node)
                            (union (all-genl-predicates node)
                                   (ignore-errors (all-genl-inverses node)))))
                       (t
                        (union (all-spec-predicates node)
                               (ignore-errors (all-spec-inverses node))))))
                ((and (eq trans #$genlMt) (eq direction :up)) (all-genl-mts node))
                ;; Any other transitive predicate: walk its assertions and
                ;; those of its more specific predicates (#$genlFuncs under
                ;; #$genlFunctions, #$genls under #$subsetOf).
                (t (tva-closure-by-walk trans node direction)))))
    (if (> (length nodes) *tva-closure-limit*)
        :too-many
        (remove node nodes))))

(defun tva-related-values (pred argnum value specs way)
  "VALUE and the terms that stand in for it in argument ARGNUM of PRED. WAY is
:LOOKUP for the asserted values that give VALUE, and :ANSWER for the values an
asserted VALUE gives. :TOO-MANY when a closure is over the limit."
  (let ((values (list value))
        ;; a table for the duplicates: with PUSHNEW a closure of thousands
        ;; (it may have 20,000) was compared pair by pair on every call, 80%
        ;; of a question that asked for it often (steps-test.sh macscen)
        (seen (make-hash-table :test #'equal))
        ;; [Clyc] 2026-12-29 (answers test reqinv, assertcount-test.sh
        ;; asrtmore2): nor for the two required-argument predicates, which
        ;; name an argument place. (#$requiredArg2Pred #$Animal
        ;; #$hungerLevelOf) with (#$genlInverse #$hungerLevelOf #$isa) made
        ;; (#$requiredArg2Pred #$Animal #$isa) true here; the server says
        ;; no, and a forward rule drew a (#$relationExistsAll #$isa #$Dog
        ;; #$Dog) from it that the server does not have.
        ;; Only the closed question: asked open, (#$requiredArg2Pred ?C
        ;; #$isa) gives #$Animal on the server too, and a rule at depth 1
        ;; uses that (answers test ruled1b). The two do not agree with
        ;; each other there; both are copied, because a forward rule
        ;; depends on the closed one.
        (*tva-closure-follows-inverses?*
          (not (or (member pred (list #$genlInverse #$genlPreds))
                   (and (not *tva-unify?*)
                        (member pred (list #$requiredArg1Pred #$requiredArg2Pred)))))))
    (setf (gethash value seen) t)
    (loop for (spec-argnum trans direction) in specs
          do (when (= spec-argnum argnum)
               (let ((closure (tva-closure trans value
                                           (if (eq way :answer)
                                               direction
                                               (if (eq direction :up) :down :up)))))
                 (when (eq closure :too-many)
                   (return-from tva-related-values :too-many))
                 (dolist (node closure)
                   (unless (gethash node seen)
                     (setf (gethash node seen) t)
                     (push node values))))))
    values))

;; [Clyc] NEW. The facts of a predicate with one term at one place can be very
;; many (every WordNet mapping has the same ontology term), and a join asked
;; for them once for each of thousands of rows, each time to keep the few with
;; a given string at another place: (#$and (#$overlappingExternalConcept ?P ?O
;; ?S) (#$overlappingExternalConcept ?C ?O ?S)) did not end in a minute. A
;; large set is now grouped once by the value at such a second place. The
;; grouping is kept while no assertion is made or removed.
(defglobal *tva-candidate-groups* (make-hash-table :test #'equal))
(defglobal *tva-candidate-groups-stamp* nil)
(defparameter *tva-candidate-grouping-minimum* 500
  "A set of facts smaller than this is filtered directly.")

(defun tva-indexed-candidates (value argnum pred allowed)
  "The facts of PRED with VALUE at ARGNUM; when they are many and ALLOWED
gives a short list of values for another place, only those that have one of
them there."
  (let ((other (loop for values in allowed
                     for n from 1
                     when (and (/= n argnum) (consp values) (<= (length values) 20))
                       return n)))
    (if (or (null other)
            (< (or (ignore-errors (num-gaf-arg-index value argnum pred)) 0)
               *tva-candidate-grouping-minimum*))
        (gather-gaf-arg-index value argnum pred)
        (let ((stamp (cons (assertion-count) (id-index-next-id *assertion-from-id*))))
          (unless (equal stamp *tva-candidate-groups-stamp*)
            (clrhash *tva-candidate-groups*)
            (setf *tva-candidate-groups-stamp* stamp))
          (let* ((key (list (list *mt* *relevant-mt-function* *relevant-mts*) pred argnum value other))
                 (groups (or (gethash key *tva-candidate-groups*)
                             (setf (gethash key *tva-candidate-groups*)
                                   (let ((table (make-hash-table :test #'equal)))
                                     (dolist (assertion (gather-gaf-arg-index value argnum pred))
                                       (let ((formula (gaf-formula assertion)))
                                         (when (> (length formula) other)
                                           (push assertion (gethash (nth other formula) table)))))
                                     table)))))
            (loop for wanted in (nth (1- other) allowed)
                  append (gethash wanted groups)))))))

(defun tva-candidate-assertions (asent specs)
  "Two values: the assertions of ASENT's predicate that could stand in for
ASENT, and for each argument place the values allowed there (NIL for an open
place). NIL when a closure is over the limit."
  (let* ((pred (atomic-sentence-predicate asent))
         (args (atomic-sentence-args asent))
         (allowed (loop for arg in args
                        for argnum from 1
                        collect (if (fully-bound-p arg)
                                    (tva-related-values pred argnum arg specs :lookup)
                                    nil))))
    ;; [Clyc] A closure over the limit stops the module when it is the only
    ;; thing given: (#$arg1Isa ?X #$Action) is not closed. With another
    ;; argument given the assertions are found through that one, and the
    ;; place with the large closure is tested from the asserted value's side
    ;; instead: the server says (#$arg1Genl P #$Situation) is true for a P
    ;; asserted with a spec of #$Situation.
    (when (member :too-many allowed)
      ;; (a fort: a number counts as an indexed term, and the argument
      ;; number in (#$argIsa ?X 5 #$Thing) must not open the literal)
      (unless (some (lambda (values) (and (consp values) (every #'fort-p values))) allowed)
        (return-from tva-candidate-assertions (values nil nil)))
      (setf allowed
            (loop for values in allowed
                  for arg in args
                  for argnum from 1
                  collect (if (eq values :too-many)
                              (let ((arg arg) (argnum argnum) (cache (make-hash-table :test #'equal)))
                                (lambda (asserted)
                                  (multiple-value-bind (answer found?) (gethash asserted cache)
                                    (if found?
                                        answer
                                        (setf (gethash asserted cache)
                                              (let ((reached (tva-related-values pred argnum asserted specs :answer)))
                                                (and (listp reached)
                                                     (member arg reached :test #'equal)
                                                     t)))))))
                              values))))
    (let ((best-argnum nil) (best-size nil)
          ;; a long list of allowed values is tested through a table
          (tables (mapcar (lambda (values)
                            (cond ((functionp values) values)
                                  ((> (length values) 20)
                                   (let ((table (make-hash-table :test #'equal)))
                                     (dolist (value values) (setf (gethash value table) t))
                                     table))))
                          allowed)))
      (loop for values in allowed
            for argnum from 1
            do (when (and (consp values) (every #'indexed-term-p values)
                          (or (null best-size) (< (length values) best-size)))
                 (setf best-argnum argnum best-size (length values))))
      ;; An assertion of a more specific predicate counts as one of PRED.
      (let ((candidates
              (loop for candidate-pred in (adjoin pred (ignore-errors (all-spec-predicates pred)))
                    append (if (and best-argnum
                                    ;; with more values than the predicate has
                                    ;; assertions, walk the assertions
                                    (<= best-size
                                        (or (ignore-errors
                                             (num-predicate-extent-index candidate-pred))
                                            0)))
                               (loop for value in (nth (1- best-argnum) allowed)
                                     append (tva-indexed-candidates value best-argnum candidate-pred
                                                                    allowed))
                               (gather-predicate-extent-index candidate-pred)))))
        (values (remove-if-not
                 (lambda (assertion)
                   (let ((formula (gaf-formula assertion)))
                     (and (= (length formula) (1+ (length args)))
                          (every (lambda (values table asserted)
                                   (cond ((null values) t)
                                         ((functionp table) (funcall table asserted))
                                         (table (gethash asserted table))
                                         (t (member asserted values :test #'equal))))
                                 allowed tables (rest formula)))))
                 candidates)
                allowed)))))

;; [Clyc] 2026-12-31 (browser-lq-test.sh): the predicates below PRED that have
;; transitivity declarations, kept while the KB and the microtheories in view
;; stay the same. There was a cap instead: a predicate with more than 200
;; spec-preds was looked at alone, and (#$broaderTerm #$Dog ?X) gave 8 answers
;; where the server gives 117 (#$broaderTerm has 468 spec-preds; #$genls, one
;; of them, brings everything above #$Dog).
(defglobal *tva-declared-spec-preds-cache* (make-hash-table :test #'equal))
(defglobal *tva-declared-spec-preds-cache-state* nil)

(defun tva-declared-spec-preds (pred)
  "The predicates below PRED, PRED left out, that have a transitivity declaration."
  (let ((state (list (assertion-count) (id-index-next-id *assertion-from-id*)))
        (key (list pred *mt* *relevant-mt-function* *relevant-mts*)))
    (unless (equal state *tva-declared-spec-preds-cache-state*)
      (clrhash *tva-declared-spec-preds-cache*)
      (setf *tva-declared-spec-preds-cache-state* state))
    (multiple-value-bind (found found?) (gethash key *tva-declared-spec-preds-cache*)
      (if found?
          found
          (setf (gethash key *tva-declared-spec-preds-cache*)
                (remove-if-not #'tva-specs
                               (remove pred (ignore-errors (all-spec-predicates pred)))))))))

(defun tva-cases (asent)
  "A list of (ASENT-FOR-Q SPECS): ASENT with each predicate Q that has
transitivity declarations put for its own, Q being ASENT's predicate or one of
its more specific predicates. A fact of Q is a fact of the predicate, so what
Q inherits the predicate has too: the server answers
(#$argSometimesIsa ?X 1 #$IntelligentAgent) with what #$argIsa inherits
(answers-test.sh ternary)."
  (let* ((pred (atomic-sentence-predicate asent))
         (cases nil))
    ;; not for #$genlInverse and #$genlPreds, which the server answers from
    ;; the predicate hierarchy alone
    (dolist (q (cons pred (and (fort-p pred)
                               (not (member pred (list #$genlInverse #$genlPreds)))
                               (tva-declared-spec-preds pred))))
      (let ((specs (tva-specs q)))
        (when specs
          (push (list (cons q (atomic-sentence-args asent)) specs) cases)
          ;; [Clyc] 2027-01-02 (forms test gpcnt): a symmetric predicate
          ;; below the one asked is read the other way round too. The server
          ;; answers (#$no #$EndingAnAgreement ?X) (#$disjointWith is below
          ;; #$no) with #$Collection, #$Person and eleven more that are
          ;; asserted as (#$disjointWith <answer> <a genl of the term>);
          ;; only the facts with the genl in first place were found.
          ;; (The predicate asked is the case that matters: the facts of
          ;; the predicates below it are gathered for it, in stored order.)
          (when (and (= 2 (length (atomic-sentence-args asent)))
                     (ignore-errors (symmetric-predicate? q)))
            (push (list (list q (atomic-sentence-arg2 asent) (atomic-sentence-arg1 asent)) specs)
                  cases)))))
    (nreverse cases)))

;; [Clyc] 2026-12-26: what the lookup module passes over, the tva modules
;; give: a :code fact always, and a :backward fact inside forward inference.
;; On the server a new (#$TerritoryFn X) term gets (#$isa ... #$GeographicalRegion)
;; from the forward rule for #$resultIsa with the support
;; (:TVA (#$resultIsa #$TerritoryFn #$GeographicalRegion)), the #$resultIsa
;; fact being stored :backward.
(defun clyc-lookup-takes-assertion? (assertion)
  (and (not (eq :code (assertion-direction assertion)))
       (direction-is-relevant assertion)))

(defun removal-tva-unify-iterator (asent)
  "A list of bindings for ASENT, one for each answer that transitiveViaArg
reasoning gives and a plain lookup does not. An open argument takes the
asserted value only: going on from it to everything above or below is the
work of :REMOVAL-TVA-UNIFY-CLOSURE, which an inference does not use unless its
transitive closure mode asks for it, and whose code was stripped."
  (let* ((args (atomic-sentence-args asent))
         (results (make-hash-table :test #'equal))
         (ordered nil)
         (*tva-unify?* t))
    (loop for (case-asent specs) in (tva-cases asent)
          do (multiple-value-bind (assertions allowed) (tva-candidate-assertions case-asent specs)
               (dolist (assertion assertions)
                 (let* ((asserted (rest (gaf-formula assertion)))
                        ;; [Clyc] 2027-01-02: a case of TVA-CASES may have
                        ;; the two arguments the other way round (a
                        ;; symmetric predicate); its tuple is turned back.
                        (case-args (atomic-sentence-args case-asent))
                        (swapped? (not (equal case-args args)))
                        (case-tuple (loop for arg in case-args
                                          for value in asserted
                                          for values in allowed
                                          collect (if values arg value)))
                        (tuple (if swapped? (reverse case-tuple) case-tuple))
                        (asserted (if swapped? (reverse asserted) asserted)))
                   ;; the assertion itself is the lookup module's answer,
                   ;; unless its direction is :code, which lookup passes
                   ;; over: the server gives (#$resultIsa #$DBEntryFn #$Thing),
                   ;; a :code fact, with a :tva support (answers test sampand).
                   (unless (and (not swapped?)
                                (equal tuple asserted)
                                (clyc-lookup-takes-assertion? assertion))
                     (let ((v-bindings (term-unify args tuple t t)))
                       (when (and v-bindings (not (gethash v-bindings results)))
                         (setf (gethash v-bindings results) t)
                         (push v-bindings ordered))))))))
    (nreverse ordered)))

(defun tva-unify-useful? (asent)
  "Whether some bound argument of ASENT is in a transitivity place of its
predicate, as the original's docstring says."
  (loop for (nil specs) in (tva-cases asent)
        thereis (loop for arg in (atomic-sentence-args asent)
                      for argnum from 1
                      thereis (and (fully-bound-p arg)
                                   (find argnum specs :key #'first)
                                   t))))

(defun possible-tva-check-solved-by-other-hl-module (asent &optional sense)
  "Whether ASENT is asserted as it stands, so that the lookup module answers it."
  (declare (ignore sense))
  (and (consp asent)
       (fully-bound-p asent)
       ;; (a :code assertion is not found by lookup)
       (some (lambda (assertion) (clyc-lookup-takes-assertion? assertion))
             (ignore-errors (asserted-gafs-matching asent)))
       t))

(defun removal-tva-check-expand (asent &optional sense)
  (declare (ignore sense))
  ;; [Clyc] The server gives no :tva proof of a sentence that is asserted as
  ;; it stands, also when another assertion would give one (sampsup, sampsup2:
  ;; #$covering, #$requiredActorSlots, #$singleEntryFormatInArgs). The ported
  ;; :removal-tva-unify verifies its answers with the same function.
  (when (possible-tva-check-solved-by-other-hl-module asent)
    (return-from removal-tva-check-expand nil))
  (loop for (case-asent specs) in (tva-cases asent)
        do (let ((assertion (first (tva-candidate-assertions case-asent specs))))
             (when (and assertion
                        (or (not (equal (gaf-formula assertion) asent))
                            (not (clyc-lookup-takes-assertion? assertion))))
               ;; [Clyc] The assertion is listed as a second support. The
               ;; server shows the :tva support alone (forms test andsup:
               ;; #$resultIsa of #$EditionFn), and for a day Clyc did too,
               ;; but conclusions are stored with these supports and need the
               ;; assertion: without it, taking out (#$genlFunctions
               ;; #$ThePartition #$TheCovering) removed 81 result types of
               ;; function terms for good (steps test sampcount2). They are
               ;; made by a hook, not by a forward rule, so no test for
               ;; forward inference covers them.
               (removal-add-node (make-hl-support :tva asent) nil (list assertion))
               (return))))
  nil)

(defparameter *clyc-tva-useful-ported?* t)

(defun removal-tva-unify-required (asent &optional sense)
  (declare (ignore sense))
  (and (removal-tva-unify-required-int asent)
       ;; [Clyc] 2026-12-28: the ported test as well, now that the
       ;; cardinality it asks for is written for every predicate
       ;; (GHL-PREDICATE-CARDINALITY). The server has no such tactic for
       ;; (#$functionalInArgs <predicate> ?X) where the predicate has no
       ;; #$genlPreds: there is nothing to go through.
       ;; [Clyc] later the same day: the ported test decides alone where it
       ;; runs without an error. It was asked beside Clyc's own, which says
       ;; no for (#$broaderTerm <term> ?X): the predicate has no transitivity
       ;; fact of its own, only its spec-preds have, and the server makes the
       ;; tactic there (cost 8; tacs-sweep.sh tqm, tqp, tqt).
       (if *clyc-tva-useful-ported?*
           (let ((ported (multiple-value-list (ignore-errors (tva-unify-useful?-ported asent)))))
             (if (typep (second ported) 'condition)
                 (tva-unify-useful? asent)
                 (first ported)))
           (tva-unify-useful? asent))))

(defun-memoized removal-tva-unify-required-int (asent &optional (mt *mt*)) (:test equal)
  "[Cyc] Internal memoized helper for removal-tva-unify-required."
  (and (removal-tva-required asent)
       (no-nested-variables-p asent)))

;; [Clyc] Kept for reference under another name. As ported, this expansion
;; answers NIL for (#$covering <collection> ?X) although argument 1 is a
;; transitivity place of #$covering; TVA-UNIFY-USEFUL? below replaces it.
(defun tva-unify-useful?-ported (asent)
  "[Cyc] TVA will only be useful on ASENT if ASENT has some non-variable terms in transitivity arg positions."
  (let* ((tva-asent-pred (atomic-sentence-predicate asent))
         (tva-term-argnums (determine-term-argnums asent))
         (found-use-for-unify? (tva-unify-from-cache-possible? asent)))
    (unless found-use-for-unify?
      ;; Inline expansion of do-all-spec-predicates-and-inverses over genlPreds
      (let ((node-var tva-asent-pred)
            (deck-type :queue)
            (recur-deck (create-deck :queue))
            (node-and-predicate-mode nil))
        (let ((*sbhl-space* (get-sbhl-marking-space)))
          (unwind-protect
               (let* ((tv-var nil)
                      (*sbhl-tv* (if tv-var tv-var (get-sbhl-true-tv)))
                      (*relevant-sbhl-tv-function* (if tv-var
                                                       #'relevant-sbhl-tv-is-general-tv
                                                       *relevant-sbhl-tv-function*)))
                 (when tv-var
                   (when (sbhl-object-type-checking-p)
                     (unless (sbhl-true-tv-p tv-var)
                       (let ((pcase-var *sbhl-type-error-action*))
                         (cond
                           ((eq pcase-var :error)
                            (sbhl-error 1 "~A is not a ~A" tv-var 'sbhl-true-tv-p))
                           ((eq pcase-var :cerror)
                            (missing-larkc 2139))
                           ((eq pcase-var :warn)
                            (warn "~A is not a ~A" tv-var 'sbhl-true-tv-p))
                           (t
                            (warn "~A is not a valid *sbhl-type-error-action* value" *sbhl-type-error-action*)
                            (cerror "continue anyway" "~A is not a ~A" tv-var 'sbhl-true-tv-p)))))))
                 (let* ((*sbhl-search-module* (get-sbhl-module #$genlPreds))
                        (*sbhl-search-module-type* (get-sbhl-module-type (get-sbhl-module #$genlPreds)))
                        (*sbhl-add-node-to-result-test* (get-sbhl-add-node-to-result-test (get-sbhl-module #$genlPreds)))
                        (*genl-inverse-mode-p* nil)
                        (*sbhl-module* (get-sbhl-module #$genlPreds)))
                   (if (or (suspend-sbhl-type-checking?)
                           (apply-sbhl-module-type-test tva-asent-pred (get-sbhl-module)))
                       (let* ((*sbhl-search-direction* (get-sbhl-backward-search-direction))
                              (*sbhl-link-direction* (sbhl-search-direction-to-link-direction
                                                      (get-sbhl-backward-search-direction)
                                                      (get-sbhl-module #$genlPreds)))
                              (*genl-inverse-mode-p* nil))
                         (sbhl-mark-node-marked node-var)
                         (setf node-and-predicate-mode (list tva-asent-pred (genl-inverse-mode-p)))
                         (loop while (and node-and-predicate-mode
                                         (not found-use-for-unify?))
                               do (let* ((node-var-38 (first node-and-predicate-mode))
                                         (predicate-mode (second node-and-predicate-mode))
                                         (pred node-var-38)
                                         (*genl-inverse-mode-p* predicate-mode))
                                    (let ((inverse-mode? predicate-mode))
                                      (unless found-use-for-unify?
                                        (dolist (tva-pred (get-tva-predicates))
                                          (when found-use-for-unify? (return))
                                          (unless found-use-for-unify?
                                            (dolist (argnum tva-term-argnums)
                                              (when found-use-for-unify? (return))
                                              (let ((trans-preds (tva-gather-transitive-predicates-for-arg
                                                                  tva-pred pred argnum inverse-mode?)))
                                                (unless found-use-for-unify?
                                                  (dolist (trans-pred trans-preds)
                                                    (when found-use-for-unify? (return))
                                                    (let ((*gt-handle-non-transitive-predicate?* t))
                                                      (let ((arg (atomic-sentence-arg asent argnum)))
                                                        (cond
                                                          ((or (eq tva-pred #$transitiveViaArg)
                                                               (eq tva-pred #$conservativeViaArg))
                                                           (when (> (ghl-inverse-cardinality trans-pred arg) 0)
                                                             (setf found-use-for-unify? t)))
                                                          ((or (eq tva-pred #$transitiveViaArgInverse)
                                                               (eq tva-pred #$conservativeViaArgInverse))
                                                           (when (> (ghl-predicate-cardinality trans-pred arg) 0)
                                                             (setf found-use-for-unify? t)))))))))))))
                                      ;; Iterate accessible modules
                                      (dolist (module-var (get-sbhl-accessible-modules (get-sbhl-module #$genlPreds)))
                                        (when found-use-for-unify? (return))
                                        (let* ((*sbhl-module* module-var)
                                               (*genl-inverse-mode-p* (if (flip-genl-inverse-mode?)
                                                                          (not *genl-inverse-mode-p*)
                                                                          *genl-inverse-mode-p*)))
                                          (let ((node (naut-to-nart node-var-38)))
                                            (if (sbhl-node-object-p node)
                                                (let ((d-link (get-sbhl-graph-link node (get-sbhl-module))))
                                                  (if d-link
                                                      (let ((mt-links (get-sbhl-mt-links d-link (get-sbhl-link-direction) (get-sbhl-module))))
                                                        (when mt-links
                                                          (do-hash-table (mt tv-links mt-links)
                                                            (when found-use-for-unify? (return))
                                                            (when (relevant-mt? mt)
                                                              (let ((*sbhl-link-mt* mt))
                                                                (do-hash-table (tv link-nodes tv-links)
                                                                  (when found-use-for-unify? (return))
                                                                  (when (relevant-sbhl-tv? tv)
                                                                    (let ((*sbhl-link-tv* tv))
                                                                      (let ((new-list (if (sbhl-randomize-lists-p)
                                                                                          (missing-larkc 9303)
                                                                                          link-nodes)))
                                                                        (dolist (node-vars-link-node new-list)
                                                                          (when found-use-for-unify? (return))
                                                                          (unless (sbhl-search-path-termination-p node-vars-link-node)
                                                                            (sbhl-mark-node-marked node-vars-link-node)
                                                                            (deck-push (list node-vars-link-node (genl-inverse-mode-p))
                                                                                       recur-deck))))))))))))
                                                      (sbhl-error 5 "attempting to bind direction link variable, to NIL. macro body not executed.")))
                                                (when (cnat-p node)
                                                  (let ((new-list (if (sbhl-randomize-lists-p)
                                                                      (missing-larkc 9304)
                                                                      (missing-larkc 2621))))
                                                    (dolist (generating-fn new-list)
                                                      (when found-use-for-unify? (return))
                                                      (let ((*sbhl-link-generator* generating-fn))
                                                        (let ((link-nodes (funcall generating-fn node)))
                                                          (let ((new-list-51 (if (sbhl-randomize-lists-p)
                                                                                 (missing-larkc 9305)
                                                                                 link-nodes)))
                                                            (dolist (node-vars-link-node new-list-51)
                                                              (when found-use-for-unify? (return))
                                                              (unless (sbhl-search-path-termination-p node-vars-link-node)
                                                                (sbhl-mark-node-marked node-vars-link-node)
                                                                (deck-push (list node-vars-link-node (genl-inverse-mode-p))
                                                                           recur-deck)))))))))))))))
                                  (setf node-and-predicate-mode (deck-pop recur-deck))))
                       (sbhl-warn 2 "Node ~a does not pass sbhl-type-test ~a~%"
                                  tva-asent-pred (get-sbhl-type-test (get-sbhl-module))))))
            (free-sbhl-marking-space *sbhl-space*)))))
    found-use-for-unify?))

(defun tva-unify-from-cache-possible? (asent)
  (let ((arg0 (atomic-sentence-predicate asent))
        (cached? nil)
        (index-argnum 0))
    (dolist (index-arg (formula-args asent :ignore))
      (when cached? (return))
      (incf index-argnum)
      (setf cached? (and (fully-bound-p index-arg)
                         (tva-cache-predicate-index-arg-cached-p arg0 index-argnum))))
    cached?))

(defun no-nested-variables-p (asent)
  "[Cyc] @hack. Temporary addition to prevent TVA module from firing when it can't handle
what it is attempting to unify."
  (let ((found? nil))
    (unless found?
      (dolist (arg (formula-args asent))
        (when found? (return))
        (unless (hl-variable-p arg)
          (when (tree-gather arg #'hl-variable-p)
            (setf found? t)))))
    (not found?)))

;; [Clyc] The ported estimate, kept under another name. For
;; (#$argIsa ?X 2 #$CharacterString) it gives 21705, which is over the
;; default limit on a tactic's cost, so the module was never run and 519
;; answers the server gives were missing. The estimate in use is the number
;; of assertions the module will look at.
(defparameter *clyc-tva-unify-estimate-cap* 200
  "[Clyc] The most the ported estimate adds to the cost of :removal-tva-unify.")

(defparameter *clyc-tva-unify-estimate-limit* 20000
  "[Clyc] A ported estimate above this is taken to mean that the closure is
too large to walk, as the server decides at 20,000 specs.")

(defparameter *clyc-tva-unify-ported-cost?* t)

(defun removal-tva-unify-cost (asent &optional sense)
  (declare (ignore sense))
  ;; a closure over the limit gives no assertions: nothing will be enumerated
  (let ((count (loop for (case-asent specs) in (tva-cases asent)
                     sum (length (tva-candidate-assertions case-asent specs))))
        ;; [Clyc] The larger of the count and the ported estimate. The count
        ;; alone is 0 for (#$relationAllExistsMax P C ?W ?N) with nothing
        ;; stored, where the estimate says 8: at 0 such a literal was the
        ;; first choice of every join, and a second one with it (cheap
        ;; backtracking, up to 200), which the server does not do; the
        ;; rule macros at depth 2 then ran to the cap of 100,000 problems
        ;; (steps-test.sh macscen; with it they end). The estimate alone
        ;; lost lines (it is 0 where 96 assertions are looked at).
        ;; An estimate over the closure limit is not used: nothing is
        ;; enumerated then, and (#$arg9Isa ?X #$Thing), estimate 185,055,
        ;; is the literal the server starts a join from (answers-test.sh
        ;; sampand).
        (estimate (or (ignore-errors (removal-tva-unify-cost-ported asent)) 0)))
    (cond
      ;; [Clyc] 2026-12-28: the ported estimate as it is, and 1 at least.
      ;; The server's productivities for 26 literals (tacs-sweep.sh tqp) are
      ;; a hundred times it to the digit wherever it is large (20,274 for
      ;; (#$arg1Isa ?X #$Animal), 172,137 for (#$typeGenls ?X #$Individual))
      ;; and 100 where it is 0. What made the estimate unusable before (the
      ;; server starts a join from (#$arg9Isa ?X #$Thing), estimate 185,055)
      ;; has another cause: such a literal has a complete meta-removal
      ;; tactic there and is preferred for that, whatever it costs.
      (*clyc-tva-unify-ported-cost?* (max 1 estimate))
      ((> estimate *clyc-tva-unify-estimate-limit*) count)
      (t (max count (min estimate *clyc-tva-unify-estimate-cap*))))))

(defun removal-tva-unify-cost-ported (asent &optional sense)
  (declare (ignore sense))
  (let* ((tva-asent-pred (atomic-sentence-predicate asent))
         (tva-term-argnums (determine-term-argnums asent)))
    ;; First pass: check argnums without TVA, try fast total via SBHL traversal
    (dolist (tva-term-argnum tva-term-argnums)
      (unless (any-tva-for-arg? tva-asent-pred tva-term-argnum)
        (let ((v-term (sentence-arg asent tva-term-argnum))
              (fast-total 0))
          ;; Inline expansion of do-all-spec-predicates-and-inverses over genlPreds
          (let ((node-var tva-asent-pred)
                (recur-deck (create-deck :queue))
                (node-and-predicate-mode nil))
            (let ((*sbhl-space* (get-sbhl-marking-space)))
              (unwind-protect
                   (let* ((tv-var nil)
                          (*sbhl-tv* (if tv-var tv-var (get-sbhl-true-tv)))
                          (*relevant-sbhl-tv-function* (if tv-var
                                                           #'relevant-sbhl-tv-is-general-tv
                                                           *relevant-sbhl-tv-function*)))
                     (when tv-var
                       (when (sbhl-object-type-checking-p)
                         (unless (sbhl-true-tv-p tv-var)
                           (let ((pcase-var *sbhl-type-error-action*))
                             (cond
                               ((eq pcase-var :error)
                                (sbhl-error 1 "~A is not a ~A" tv-var 'sbhl-true-tv-p))
                               ((eq pcase-var :cerror)
                                (missing-larkc 2140))
                               ((eq pcase-var :warn)
                                (warn "~A is not a ~A" tv-var 'sbhl-true-tv-p))
                               (t
                                (warn "~A is not a valid *sbhl-type-error-action* value" *sbhl-type-error-action*)
                                (cerror "continue anyway" "~A is not a ~A" tv-var 'sbhl-true-tv-p)))))))
                     (let* ((*sbhl-search-module* (get-sbhl-module #$genlPreds))
                            (*sbhl-search-module-type* (get-sbhl-module-type (get-sbhl-module #$genlPreds)))
                            (*sbhl-add-node-to-result-test* (get-sbhl-add-node-to-result-test (get-sbhl-module #$genlPreds)))
                            (*genl-inverse-mode-p* nil)
                            (*sbhl-module* (get-sbhl-module #$genlPreds)))
                       (if (or (suspend-sbhl-type-checking?)
                               (apply-sbhl-module-type-test tva-asent-pred (get-sbhl-module)))
                           (let* ((*sbhl-search-direction* (get-sbhl-backward-search-direction))
                                  (*sbhl-link-direction* (sbhl-search-direction-to-link-direction
                                                          (get-sbhl-backward-search-direction)
                                                          (get-sbhl-module #$genlPreds)))
                                  (*genl-inverse-mode-p* nil))
                             (sbhl-mark-node-marked node-var)
                             (setf node-and-predicate-mode (list tva-asent-pred (genl-inverse-mode-p)))
                             (loop while node-and-predicate-mode
                                   do (let* ((node-var-59 (first node-and-predicate-mode))
                                             (predicate-mode (second node-and-predicate-mode))
                                             (pred node-var-59)
                                             (*genl-inverse-mode-p* predicate-mode))
                                        (let ((inverse-mode? predicate-mode))
                                          (declare (ignore inverse-mode?))
                                          ;; [Clyc] 2026-12-28: only a FORT is counted here.
                                          ;; For (#$argIsa ?X 1 COL) the 1 gave 25,786
                                          ;; whatever COL was (the KB has that many #$argIsa
                                          ;; facts for place 1); the server's cost follows
                                          ;; the collection: 108 for #$EducationalOrganization,
                                          ;; 2,144 for #$CharacterString at place 1 or 7,
                                          ;; which is what the second pass below gives.
                                          (when (fort-p v-term)
                                            (incf fast-total (num-gaf-arg-index v-term tva-term-argnum pred)))
                                          ;; Iterate accessible modules
                                          (dolist (module-var (get-sbhl-accessible-modules (get-sbhl-module #$genlPreds)))
                                            (let* ((*sbhl-module* module-var)
                                                   (*genl-inverse-mode-p* (if (flip-genl-inverse-mode?)
                                                                              (not *genl-inverse-mode-p*)
                                                                              *genl-inverse-mode-p*)))
                                              (let ((node (naut-to-nart node-var-59)))
                                                (if (sbhl-node-object-p node)
                                                    (let ((d-link (get-sbhl-graph-link node (get-sbhl-module))))
                                                      (if d-link
                                                          (let ((mt-links (get-sbhl-mt-links d-link (get-sbhl-link-direction) (get-sbhl-module))))
                                                            (when mt-links
                                                              (do-hash-table (mt tv-links mt-links)
                                                                (when (relevant-mt? mt)
                                                                  (let ((*sbhl-link-mt* mt))
                                                                    (do-hash-table (tv link-nodes tv-links)
                                                                      (when (relevant-sbhl-tv? tv)
                                                                        (let ((*sbhl-link-tv* tv))
                                                                          (let ((new-list (if (sbhl-randomize-lists-p)
                                                                                              (missing-larkc 9306)
                                                                                              link-nodes)))
                                                                            (dolist (node-vars-link-node new-list)
                                                                              (unless (sbhl-search-path-termination-p node-vars-link-node)
                                                                                (sbhl-mark-node-marked node-vars-link-node)
                                                                                (deck-push (list node-vars-link-node (genl-inverse-mode-p))
                                                                                           recur-deck)))))))))))))
                                                          (sbhl-error 5 "attempting to bind direction link variable, to NIL. macro body not executed.")))
                                                    (when (cnat-p node)
                                                      (let ((new-list (if (sbhl-randomize-lists-p)
                                                                          (missing-larkc 9307)
                                                                          (missing-larkc 2623))))
                                                        (dolist (generating-fn new-list)
                                                          (let ((*sbhl-link-generator* generating-fn))
                                                            (let ((link-nodes (funcall generating-fn node)))
                                                              (let ((new-list-70 (if (sbhl-randomize-lists-p)
                                                                                     (missing-larkc 9308)
                                                                                     link-nodes)))
                                                                (dolist (node-vars-link-node new-list-70)
                                                                  (unless (sbhl-search-path-termination-p node-vars-link-node)
                                                                    (sbhl-mark-node-marked node-vars-link-node)
                                                                    (deck-push (list node-vars-link-node (genl-inverse-mode-p))
                                                                               recur-deck))))))))))))))
                                      (setf node-and-predicate-mode (deck-pop recur-deck))))
                           (sbhl-warn 2 "Node ~a does not pass sbhl-type-test ~a~%"
                                      tva-asent-pred (get-sbhl-type-test (get-sbhl-module))))))
                (free-sbhl-marking-space *sbhl-space*))))
          (when (> fast-total 0)
            (return-from removal-tva-unify-cost-ported fast-total)))))
    ;; Second pass: full cost computation with spec-preds/inverse-preds
    (let ((total 0))
      (dolist (argnum tva-term-argnums)
        (let ((spec-preds nil)
              (inverse-preds nil))
          ;; Inline expansion of do-all-spec-predicates-and-inverses over genlPreds
          (let ((node-var tva-asent-pred)
                (recur-deck (create-deck :queue))
                (node-and-predicate-mode nil))
            (let ((*sbhl-space* (get-sbhl-marking-space)))
              (unwind-protect
                   (let* ((tv-var nil)
                          (*sbhl-tv* (if tv-var tv-var (get-sbhl-true-tv)))
                          (*relevant-sbhl-tv-function* (if tv-var
                                                           #'relevant-sbhl-tv-is-general-tv
                                                           *relevant-sbhl-tv-function*)))
                     (when tv-var
                       (when (sbhl-object-type-checking-p)
                         (unless (sbhl-true-tv-p tv-var)
                           (let ((pcase-var *sbhl-type-error-action*))
                             (cond
                               ((eq pcase-var :error)
                                (sbhl-error 1 "~A is not a ~A" tv-var 'sbhl-true-tv-p))
                               ((eq pcase-var :cerror)
                                (missing-larkc 2141))
                               ((eq pcase-var :warn)
                                (warn "~A is not a ~A" tv-var 'sbhl-true-tv-p))
                               (t
                                (warn "~A is not a valid *sbhl-type-error-action* value" *sbhl-type-error-action*)
                                (cerror "continue anyway" "~A is not a ~A" tv-var 'sbhl-true-tv-p)))))))
                     (let* ((*sbhl-search-module* (get-sbhl-module #$genlPreds))
                            (*sbhl-search-module-type* (get-sbhl-module-type (get-sbhl-module #$genlPreds)))
                            (*sbhl-add-node-to-result-test* (get-sbhl-add-node-to-result-test (get-sbhl-module #$genlPreds)))
                            (*genl-inverse-mode-p* nil)
                            (*sbhl-module* (get-sbhl-module #$genlPreds)))
                       (if (or (suspend-sbhl-type-checking?)
                               (apply-sbhl-module-type-test tva-asent-pred (get-sbhl-module)))
                           (let* ((*sbhl-search-direction* (get-sbhl-backward-search-direction))
                                  (*sbhl-link-direction* (sbhl-search-direction-to-link-direction
                                                          (get-sbhl-backward-search-direction)
                                                          (get-sbhl-module #$genlPreds)))
                                  (*genl-inverse-mode-p* nil))
                             (sbhl-mark-node-marked node-var)
                             (setf node-and-predicate-mode (list tva-asent-pred (genl-inverse-mode-p)))
                             (loop while node-and-predicate-mode
                                   do (let* ((node-var-78 (first node-and-predicate-mode))
                                             (predicate-mode (second node-and-predicate-mode))
                                             (pred node-var-78)
                                             (*genl-inverse-mode-p* predicate-mode))
                                        (let ((inverse-mode? predicate-mode))
                                          (dolist (tva-pred (get-tva-predicates))
                                            (let ((trans-preds (tva-gather-transitive-predicates-for-arg
                                                                tva-pred pred argnum inverse-mode?)))
                                              (dolist (trans-pred trans-preds)
                                                (if (not (eq (not inverse-mode?)
                                                             (not (member-eq? tva-pred
                                                                              (list #$transitiveViaArgInverse
                                                                                    #$conservativeViaArgInverse)))))
                                                    (push trans-pred inverse-preds)
                                                    (push trans-pred spec-preds)))))
                                          ;; Iterate accessible modules
                                          (dolist (module-var (get-sbhl-accessible-modules (get-sbhl-module #$genlPreds)))
                                            (let* ((*sbhl-module* module-var)
                                                   (*genl-inverse-mode-p* (if (flip-genl-inverse-mode?)
                                                                              (not *genl-inverse-mode-p*)
                                                                              *genl-inverse-mode-p*)))
                                              (let ((node (naut-to-nart node-var-78)))
                                                (if (sbhl-node-object-p node)
                                                    (let ((d-link (get-sbhl-graph-link node (get-sbhl-module))))
                                                      (if d-link
                                                          (let ((mt-links (get-sbhl-mt-links d-link (get-sbhl-link-direction) (get-sbhl-module))))
                                                            (when mt-links
                                                              (do-hash-table (mt tv-links mt-links)
                                                                (when (relevant-mt? mt)
                                                                  (let ((*sbhl-link-mt* mt))
                                                                    (do-hash-table (tv link-nodes tv-links)
                                                                      (when (relevant-sbhl-tv? tv)
                                                                        (let ((*sbhl-link-tv* tv))
                                                                          (let ((new-list (if (sbhl-randomize-lists-p)
                                                                                              (missing-larkc 9309)
                                                                                              link-nodes)))
                                                                            (dolist (node-vars-link-node new-list)
                                                                              (unless (sbhl-search-path-termination-p node-vars-link-node)
                                                                                (sbhl-mark-node-marked node-vars-link-node)
                                                                                (deck-push (list node-vars-link-node (genl-inverse-mode-p))
                                                                                           recur-deck)))))))))))))
                                                          (sbhl-error 5 "attempting to bind direction link variable, to NIL. macro body not executed.")))
                                                    (when (cnat-p node)
                                                      (let ((new-list (if (sbhl-randomize-lists-p)
                                                                          (missing-larkc 9310)
                                                                          (missing-larkc 2625))))
                                                        (dolist (generating-fn new-list)
                                                          (let ((*sbhl-link-generator* generating-fn))
                                                            (let ((link-nodes (funcall generating-fn node)))
                                                              (let ((new-list-90 (if (sbhl-randomize-lists-p)
                                                                                     (missing-larkc 9311)
                                                                                     link-nodes)))
                                                                (dolist (node-vars-link-node new-list-90)
                                                                  (unless (sbhl-search-path-termination-p node-vars-link-node)
                                                                    (sbhl-mark-node-marked node-vars-link-node)
                                                                    (deck-push (list node-vars-link-node (genl-inverse-mode-p))
                                                                               recur-deck))))))))))))))
                                      (setf node-and-predicate-mode (deck-pop recur-deck))))
                           (sbhl-warn 2 "Node ~a does not pass sbhl-type-test ~a~%"
                                      tva-asent-pred (get-sbhl-type-test (get-sbhl-module))))))
                (free-sbhl-marking-space *sbhl-space*))))
          ;; Accumulate cost from spec-preds and inverse-preds
          (let ((*gt-handle-non-transitive-predicate?* t))
            (let ((arg (atomic-sentence-arg asent argnum)))
              ;; [Clyc] 2026-12-28: a predicate found in both lists is
              ;; counted once (*CLYC-TVA-COST-PREDICATE-ONCE?*): the
              ;; server's cost for (#$broaderTerm <term> ?X) is 8 where
              ;; this sum came to 9 or 10 (tacs-sweep.sh tqr).
              (let ((counted nil))
                (dolist (trans-pred (min-predicates spec-preds))
                  (push trans-pred counted)
                  (incf total (ghl-inverse-cardinality trans-pred arg)))
                (dolist (trans-pred (max-predicates inverse-preds))
                  (unless (and *clyc-tva-cost-predicate-once?* (member trans-pred counted))
                    (incf total (ghl-predicate-cardinality trans-pred arg)))))))))
      total)))

(defparameter *clyc-tva-cost-predicate-once?* t)

;; REMOVAL-TVA-UNIFY-ITERATOR is defined above, with the other [Clyc] functions.

(defun removal-tva-unify-closure-required (asent &optional sense)
  (declare (ignore sense))
  (let ((inference (current-controlling-inference)))
    (and (inference-p inference)
         (not (eq :none (inference-transitive-closure-mode inference)))
         (removal-tva-unify-required-int asent))))

;; (defun removal-tva-unify-closure-cost (asent &optional sense) ...) -- active declareFunction, no body
;; (defun removal-tva-unify-closure-iterator (asent) ...) -- active declareFunction, no body

(defun removal-tva-unify-closure-conjunction-applicability (contextualized-dnf-clause)
  (let ((subclause-specs nil)
        (pos-index 0))
    (dolist (pos-lit (pos-lits contextualized-dnf-clause))
      (destructuring-bind (pos-mt pos-asent) pos-lit
        (when (removal-tva-unify-closure-conjunction-appropriate-asent? pos-asent pos-mt)
          (let ((vars (literal-free-variables pos-asent))
                (pos-indices (list pos-index))
                (index 0))
            (dolist (lit (pos-lits contextualized-dnf-clause))
              (unless (eql index pos-index)
                (destructuring-bind (mt asent) lit
                  (when (and (removal-tva-unify-closure-conjunction-appropriate-asent? asent mt)
                             (sets-equal? vars (literal-free-variables asent) #'eq))
                    (push index pos-indices))))
              (incf index))
            (when (length> pos-indices 1)
              (push (new-subclause-spec nil (sort pos-indices #'<))
                    subclause-specs)))))
      (incf pos-index))
    (fast-delete-duplicates subclause-specs #'equal)))

(defun removal-tva-unify-closure-conjunction-appropriate-asent? (asent mt)
  (let ((pred (atomic-sentence-predicate asent))
        (result nil))
    (when (and (fort-p pred)
               (removal-tva-unify-closure-conjunction-appropriate-predicate? pred))
      (let* ((*mt* (update-inference-mt-relevance-mt mt))
             (*relevant-mt-function* (update-inference-mt-relevance-function mt))
             (*relevant-mts* (update-inference-mt-relevance-mt-list mt)))
        (setf result (removal-tva-unify-required-int asent))))
    result))

(defun removal-tva-unify-closure-conjunction-appropriate-predicate? (predicate)
  (not (or (hl-predicate-p predicate)
           (sbhl-predicate-p predicate)
           (solely-specific-removal-module-predicate? predicate))))

;; (defun removal-tva-unify-closure-conjunction-cost (contextualized-dnf-clause) ...) -- active declareFunction, no body
;; (defun removal-tva-unify-closure-conjunction-output-generate (contextualized-dnf-clause) ...) -- active declareFunction, no body
;; (defun new-tva-closure-crm-iterator (closure-iterator support-templates) ...) -- active declareFunction, no body
;; (defun tva-closure-crm-iterator-state (closure-iterator support-templates) ...) -- active declareFunction, no body
;; (defun tva-closure-crm-iterator-done (state) ...) -- active declareFunction, no body
;; (defun tva-closure-crm-iterator-next (state) ...) -- active declareFunction, no body
;; (defun tva-closure-crm-iterator-finalize (state) ...) -- active declareFunction, no body

;; Setup / toplevel forms

(toplevel
  (inference-preference-module :tva-pos
    (list :sense :pos
          :required-pattern '(:fully-bound . :anything)
          :preference 'tva-pos-preference)))

(toplevel
  (inference-removal-module :removal-tva-check
    (list :sense :pos
          :arity nil
          :required-pattern '(:fort . :fully-bound)
          :required 'removal-tva-check-required
          :cost-expression '*default-tva-check-cost*
          :expand 'removal-tva-check-expand
          :documentation "(<fort> . <fully-bound>)
using true assertions and GAF indexing in the KB
via #$transitiveViaArg or #$transitiveViaArgInverse
and transitivity reasoning"
          :example "(#$relationAllExists #$physicalParts #$Dog #$Head)
via
 (#$relationAllExists #$anatomicalParts #$Vertebrate #$Head-Vertebrate)
and
 (#$transitiveViaArg #$relationAllExists #$genlPreds 1)
 (#$transitiveViaArgInverse #$relationAllExists #$genls 2)
 (#$transitiveViaArg #$relationAllExists #$genls 3)
 (#$genlPreds #$anatomicalParts #$physicalParts)
 (#$genls #$Dog #$Vertebrate)
 (#$genls #$Head-Vertebrate #$Head)
")))

(toplevel
  (note-memoized-function 'removal-tva-unify-required-int))

(toplevel
  (inference-removal-module :removal-tva-unify
    (list :sense :pos
          :arity nil
          :required-pattern '(:fort . :not-fully-bound)
          :required 'removal-tva-unify-required
          :cost 'removal-tva-unify-cost
          :input-extract-pattern '(:template (:bind asent) (:value asent))
          :output-generate-pattern '(:call removal-tva-unify-iterator :input)
          :output-decode-pattern '(:call subst-bindings :input (:value asent))
          :output-verify-pattern '(:not (:test possible-tva-check-solved-by-other-hl-module))
          :support-module :tva
          :support-strength :default
          :documentation "(<fort> . <not-fully-bound>)
using true assertions and GAF indexing in the KB
via #$transitiveViaArg or #$transitiveViaArgInverse
and transitivity reasoning"
          :example "(#$relationAllExists #$physicalParts #$Dog ?COL)
via
 (#$relationAllExists #$anatomicalParts #$Vertebrate #$Head-Vertebrate)
and
 (#$transitiveViaArg #$relationAllExists #$genlPreds 1)
 (#$transitiveViaArgInverse #$relationAllExists #$genls 2)
 (#$genlPreds #$anatomicalParts #$physicalParts)
 (#$genls #$Dog #$Vertebrate)
")))

(toplevel
  (inference-removal-module :removal-tva-unify-closure
    (list :sense :pos
          :arity nil
          :required-pattern '(:fort . :not-fully-bound)
          :required 'removal-tva-unify-closure-required
          :cost 'removal-tva-unify-closure-cost
          :input-extract-pattern '(:template (:bind asent) (:value asent))
          :output-generate-pattern '(:call removal-tva-unify-closure-iterator :input)
          :output-decode-pattern '(:call subst-bindings :input (:value asent))
          :support-module :tva
          :support-strength :default
          :documentation "(<fort> . <not-fully-bound>)
using true assertions and GAF indexing in the KB
via #$transitiveViaArg or #$transitiveViaArgInverse
and transitivity reasoning"
          :example "(#$relationAllExists #$physicalParts #$Dog ?COL)
via
 (#$relationAllExists #$anatomicalParts #$Vertebrate #$Head-Vertebrate)
and
 (#$transitiveViaArg #$relationAllExists #$genlPreds 1)
 (#$transitiveViaArgInverse #$relationAllExists #$genls 2)
 (#$genlPreds #$anatomicalParts #$physicalParts)
 (#$genls #$Dog #$Vertebrate)
")))

(toplevel
  (inference-conjunctive-removal-module :removal-tva-unify-closure-conjunction
    (list :applicability 'removal-tva-unify-closure-conjunction-applicability
          :cost 'removal-tva-unify-closure-conjunction-cost
          :completeness :incomplete
          :expand-iterative-pattern '(:call removal-tva-unify-closure-conjunction-output-generate :input)
          :documentation "Solves a conjunction of positive literals each of which can be solved with TVA."
          :example "(#$and
      (#$eventOccursAt #$TerroristAttack-11-mar-2004-Madrid-Spain ?REGION)
      (#$operatesInRegion #$AlQaida ?REGION))")))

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

;;;; [Clyc] New file, not a port. Functions that removal modules registered in
;;;; ported files name and that had no body, so that those modules were
;;;; dropped. Each is written from the module's documentation string and from
;;;; what the OpenCyc 4.0 server answers (tools/tests/answers-test.sh modex,
;;;; made from the modules' own example sentences).

(in-package :clyc)

;;; (P x) from (#$relationAll P COL) and (#$isa x COL)

(defun removal-relation-all-check-expand (asent &optional sense)
  (declare (ignore sense))
  (let ((pred (atomic-sentence-predicate asent))
        (term (atomic-sentence-arg1 asent)))
    (dolist (assertion (ignore-errors (gather-gaf-arg-index pred 1 #$relationAll)))
      (let ((col (third (gaf-formula assertion))))
        (when (and (fort-p col) (isa? term col))
          ;; the rule and then the :isa support, as the server lists them
          ;; (forms test sampsup2)
          (removal-add-node assertion nil
                            (list (make-hl-support :code *relation-all-rule* #$BaseKB :true-mon)
                                  (make-hl-support :isa (list #$isa term col))))
          (return)))))
  nil)

;;; (P x (#$RelationAllExistsFn x P COL1 COL2)) from
;;; (#$relationAllExists P COL1 COL2) and (#$isa x COL1), and the same the
;;; other way round for #$relationExistsAll.

(defun relation-exists-check (asent meta-pred function)
  "The assertion and the collection that make ASENT true, or NIL."
  (let* ((pred (atomic-sentence-predicate asent))
         (all-first? (eq meta-pred #$relationAllExists))
         (term (if all-first? (atomic-sentence-arg1 asent) (atomic-sentence-arg2 asent)))
         (naut (if all-first? (atomic-sentence-arg2 asent) (atomic-sentence-arg1 asent))))
    (when (and (fort-p pred)
               (not (solely-specific-removal-module-predicate? pred))
               (not (eq pred #$constantID))
               (consp naut)
               (= 5 (length naut))
               (eq function (first naut))
               (equal term (second naut))
               (eq pred (third naut)))
      (dolist (assertion (ignore-errors (gather-gaf-arg-index pred 1 meta-pred)))
        (destructuring-bind (col-1 col-2) (cddr (gaf-formula assertion))
          (let ((col (if all-first? col-1 col-2)))
            (when (and (equal col-1 (fourth naut))
                       (equal col-2 (fifth naut))
                       (fort-p col)
                       (fort-p term)
                       (isa? term col))
              (return (values assertion col)))))))))

(defun removal-relation-all-exists-check-required (asent &optional sense)
  (declare (ignore sense))
  (and (relation-exists-check asent #$relationAllExists #$RelationAllExistsFn) t))

(defun removal-relation-all-exists-check-expand (asent &optional sense)
  (declare (ignore sense))
  (multiple-value-bind (assertion col)
      (relation-exists-check asent #$relationAllExists #$RelationAllExistsFn)
    (when assertion
      (removal-add-node assertion nil
                        (list (make-hl-support :isa (list #$isa (atomic-sentence-arg1 asent) col))))))
  nil)

(defun removal-relation-exists-all-check-required (asent &optional sense)
  (declare (ignore sense))
  (and (relation-exists-check asent #$relationExistsAll #$RelationExistsAllFn) t))

(defun removal-relation-exists-all-check-expand (asent &optional sense)
  (declare (ignore sense))
  (multiple-value-bind (assertion col)
      (relation-exists-check asent #$relationExistsAll #$RelationExistsAllFn)
    (when assertion
      (removal-add-node assertion nil
                        (list (make-hl-support :isa (list #$isa (atomic-sentence-arg2 asent) col))))))
  nil)

;;; (?P a b): the true facts, in view, with a at that place, whatever the
;;; predicate.

(defun gafs-for-open-predicate (asent)
  "The true GAFs in the relevant microtheories that unify with ASENT, whose
predicate is a variable; looked up through its first indexed argument."
  (let* ((args (formula-args asent))
         (position (position-if #'fort-p args)))
    (when position
      (let ((argnum (1+ position))
            (arity (length args)))
        (remove-if-not
         (lambda (assertion)
           (and (gaf-assertion? assertion)
                (assertion-has-truth assertion :true)
                ;; [Clyc] 2027-01-02 (forms test codecnt): not a fact of
                ;; direction :code, which the lookup passes over for a
                ;; given predicate too: the server has no answer for
                ;; (?P #$CalendarMonth #$MonthsDuration) (36 such facts).
                (not (eq :code (assertion-direction assertion)))
                (relevant-mt? (assertion-mt assertion))
                (= arity (length (rest (gaf-formula assertion))))
                (term-unify asent (gaf-formula assertion) t t)))
         (ignore-errors (gather-gaf-arg-index (nth position args) argnum)))))))

(defun removal-pred-unbound-cost (asent &optional sense)
  (declare (ignore sense))
  (let* ((args (formula-args asent))
         (position (position-if #'fort-p args)))
    (if position
        (or (ignore-errors (num-gaf-arg-index (nth position args) (1+ position))) 100)
        most-positive-fixnum)))

(defun removal-pred-unbound-iterator (asent)
  (let ((assertions (gafs-for-open-predicate asent)))
    (when assertions
      (new-list-iterator assertions))))

;;; (#$genlsDown SPEC COL): as #$genls, enumerated downwards.

(defun removal-genls-down-arg2-bound-cost (asent &optional sense)
  (declare (ignore sense))
  (let ((col (atomic-sentence-arg2 asent)))
    (cond ((fully-bound-p (atomic-sentence-arg1 asent)) *hl-module-check-cost*)
          ((fort-p col) (or (ignore-errors (spec-cardinality col)) 100))
          (t 100))))

(defun removal-genls-down-arg2-bound-completeness (asent)
  (declare (ignore asent))
  :complete)

(defun removal-genls-down-arg2-bound-expand (asent &optional sense)
  (declare (ignore sense))
  (let ((spec (atomic-sentence-arg1 asent))
        (col (atomic-sentence-arg2 asent)))
    (dolist (result (removal-recursive-ask (list #$genls spec col) *mt*))
      (destructuring-bind (v-bindings supports) result
        (removal-add-node (make-hl-support :opaque (subst-bindings v-bindings asent))
                          v-bindings supports))))
  nil)

;;; #$elementOf with a collection

(defun removal-all-elementof-expand (asent &optional sense)
  "(#$elementOf TERM ?X): the collections TERM is an instance of."
  (declare (ignore sense))
  (dolist (result (removal-recursive-ask (list #$isa (atomic-sentence-arg1 asent)
                                               (atomic-sentence-arg2 asent))
                                         *mt*))
    (destructuring-bind (v-bindings supports) result
      (removal-add-node (make-hl-support :opaque (subst-bindings v-bindings asent))
                        v-bindings supports)))
  nil)

(defun removal-nat-all-elementof-expand (asent &optional sense)
  (removal-all-elementof-expand asent sense))

(defun removal-not-elementof-collection-check-cost (asent &optional sense)
  (declare (ignore asent sense))
  *hl-module-check-cost*)

;; [Clyc] T while (#$not (#$elementOf X C)) is asked as (#$not (#$isa X C)):
;; the #$isa sentence being inadmissible does not make the #$elementOf one
;; false (the server says (#$not (#$isa #$Dog #$Thing)) with every
;; microtheory in view, through a constraint on #$isa, and not
;; (#$not (#$elementOf #$Dog #$Thing))).
(defvar *not-admitted-neg-suspended?* nil)

(defun removal-not-elementof-collection-check-expand (asent &optional sense)
  "(#$not (#$elementOf TERM COL)) when (#$isa TERM COL) has no answer: the
server says this of #$PlanetMars and #$GasGiant, which are not disjoint."
  (declare (ignore sense))
  ;; [Clyc] as (#$not (#$isa TERM COL)): not merely for want of an answer
  ;; (steps-test.sh metafam; #$GasGiant is completely enumerable)
  (let ((sentence (list #$isa (atomic-sentence-arg1 asent) (atomic-sentence-arg2 asent))))
    (when (and (fully-bound-p sentence)
               (let ((*not-admitted-neg-suspended?* t))
                 (removal-recursive-ask-compound (list #$not sentence) *mt*)))
      (removal-add-node (make-hl-support :opaque (list #$not asent)))))
  nil)

(defun removal-not-elementof-collection-defn-check-expand (asent &optional sense)
  ;; a number or string: the same question about #$isa
  (unless (fort-p (atomic-sentence-arg1 asent))
    (removal-not-elementof-collection-check-expand asent sense)))

;;; Negations of predicates about what is stored: true when the sentence
;;; itself has no answer.

(defun removal-add-node-when-unanswered (asent)
  (when (and (fully-bound-p asent)
             (null (removal-recursive-ask asent *mt*)))
    (removal-add-node (make-hl-support :opaque (list #$not asent))))
  nil)

(defmacro define-negation-by-failure-functions (&rest prefixes)
  `(progn
     ,@(loop for prefix in prefixes
             collect `(defun ,(intern (format nil "~a-COST" prefix) :clyc) (asent &optional sense)
                        (declare (ignore asent sense))
                        *hl-module-check-cost*)
             collect `(defun ,(intern (format nil "~a-EXPAND" prefix) :clyc) (asent &optional sense)
                        (declare (ignore sense))
                        (removal-add-node-when-unanswered asent)))))

(define-negation-by-failure-functions
  removal-asserted-sentence-lookup-neg
  removal-exactly-asserted-sentence-lookup-neg
  removal-asserted-predicate-arg-neg-check
  removal-term-formulas-check-neg
  removal-asserted-term-sentences-gaf-check-neg
  removal-asserted-term-set-sentences-gaf-check-neg)

;; #$quotedIsa: by failure too, except for a collection that has stored
;; quoted instances and no defn to decide membership. The server denies
;; (#$not (#$quotedIsa #$cellNucleusOfNucleicAcidMolecule
;; #$CodeAnalysisConstant-NewInPhaseOne)) and affirms the negation for
;; #$CycLVariable, #$Collection and #$Dog as the collection.
(defun quoted-collection-without-defn? (col)
  (and (fort-p col)
       (let ((*mt* #$EverythingPSC)
             (*relevant-mt-function* #'relevant-mt-is-everything))
         (and (ignore-errors (gather-gaf-arg-index col 2 #$quotedIsa))
              (notany (lambda (pred) (ignore-errors (gather-gaf-arg-index col 1 pred)))
                      (list #$defnIff #$quotedDefnIff #$defnSufficient #$quotedDefnSufficient
                            #$defnNecessary #$quotedDefnNecessary))))))

(defun removal-quoted-isa-collection-check-neg-cost (asent &optional sense)
  (declare (ignore asent sense))
  *hl-module-check-cost*)

(defun removal-quoted-isa-collection-check-neg-expand (asent &optional sense)
  (declare (ignore sense))
  ;; [Clyc] Fitted again to the server (hookfam3): for a constant it denies
  ;; the negation with a new collection that has no definition, with
  ;; #$Individual and with #$CycLConstant, and affirms it with #$CycLVariable
  ;; (a definition rejects the constant) and with #$Dog and #$Collection.
  ;; The rule that gives all of these: the negation holds when the positive
  ;; question fails and either a quoted definition of the collection rejects
  ;; the term or the collection is disjoint with one the term is a quoted
  ;; instance of.
  (let ((v-term (atomic-sentence-arg1 asent))
        (col (atomic-sentence-arg2 asent)))
    ;; Also when the sentence is not admitted at all, as with something
    ;; that is no collection in the second place: the server affirms
    ;; (#$not (#$quotedIsa #$Dog #$PlanetMars)) (notadm, modex).
    (when (or (and (fort-p col)
                   (not (quoted-collection-without-defn? col))
                   (or (ignore-errors (defns-reject?-int col v-term *mt* t))
                       (ignore-errors (any-disjoint-with? (all-quoted-isa v-term) col))))
              (and (fully-bound-p asent)
                   (ignore-errors (hlmt-p *mt*))
                   (not (ignore-errors (el-wff? asent *mt*)))))
      (removal-add-node-when-unanswered asent))))

;; the same for #$termFormulas, whose functions are named the other way round
(defun removal-term-formulas-check-cost-neg (asent &optional sense)
  (declare (ignore asent sense))
  *hl-module-check-cost*)

(defun removal-term-formulas-check-expand-neg (asent &optional sense)
  (declare (ignore sense))
  (removal-add-node-when-unanswered asent))

;;; A pattern test of the lookup modules for a literal whose predicate is a
;;; variable. It was never defined, and an undefined pattern test fails the
;;; whole literal: (#$assertedSentence (?P #$Predicate ?X)) had no answer.
(defun asent-has-fort-arg-p (asent &optional seqvar-handling)
  (declare (ignore seqvar-handling))
  (and (consp asent)
       (find-if #'fort-p (rest asent))
       t))

;;; (#$assertedTermSentences ?TERM SENTENCE) for an asserted sentence: the
;;; sentence itself and each term in it.
(defun removal-asserted-term-sentences-gaf-iterate-cost (asent &optional sense)
  (declare (ignore asent sense))
  *clyc-core-module-cost*)

(defun removal-asserted-term-sentences-gaf-iterate-expand (asent &optional sense)
  (declare (ignore sense))
  (let ((sentence (atomic-sentence-arg2 asent)))
    (when (and (el-formula-p sentence)
               ;; stored, whether asserted or deduced, as on the server
               (ignore-errors (stored-gaf-formulas-matching sentence)))
      (removal-add-tuples asent
                          (mapcar (lambda (term) (list term sentence))
                                  (remove-duplicates (cons sentence (formula-subterms sentence))
                                                     :test #'equal)))))
  nil)

;;; A pattern test of the #$termFormulas modules that had no body.
(defun possibly-quoted-cycl-formula-p (object)
  (or (el-formula-p object)
      (and (consp object)
           (eq (first object) #$Quote)
           (el-formula-p (second object)))))

(defun removal-quoted-isa-defn-neg-cost (asent &optional sense)
  (declare (ignore asent sense))
  *hl-module-check-cost*)

(defun removal-quoted-isa-defn-neg-expand (asent &optional sense)
  (removal-quoted-isa-collection-check-neg-expand asent sense))

;;; ---------------------------------------------------------------------
;;; Second batch, from tools/tests/steps-test.sh relfam: the same kind of
;;; function, checked against facts asserted for the purpose because the
;;; OpenCyc KB has almost none for these families.

(defun gaf-lookup-unify (asent sense)
  "A list of (BINDINGS ASSERTION) for the stored GAFs in view, true for sense
:pos and false for :neg, that unify with ASENT. Looked up through the first
indexed argument, or the predicate's extent when there is none."
  (let* ((pred (atomic-sentence-predicate asent))
         (args (formula-args asent))
         (position (position-if #'fort-p args))
         (truth (if (eq sense :neg) :false :true))
         (result nil))
    (when (fort-p pred)
      (dolist (assertion (ignore-errors
                          (if position
                              (gather-gaf-arg-index (nth position args) (1+ position) pred nil truth)
                              (gather-predicate-extent-index pred nil truth))))
        (when (and (gaf-assertion? assertion)
                   (assertion-has-truth assertion truth)
                   (relevant-mt? (assertion-mt assertion))
                   (direction-is-relevant assertion)
                   (= (length args) (length (rest (gaf-formula assertion)))))
          (let ((v-bindings (gaf-asent-unify asent (gaf-formula assertion) t t)))
            (when v-bindings
              (push (list v-bindings assertion) result))))))
    (nreverse result)))

;;; (P ?X i) from (#$relationExistsInstance SPEC COL i): ?X is the unnamed
;;; thing (#$RelationExistsInstanceFn SPEC COL i). And (P i ?Y) from
;;; (#$relationInstanceExists SPEC i COL) likewise. A more general predicate
;;; P gets the term made with the asserted one, and an inverse gets it at the
;;; other place.

(defun relation-instance-candidates (asent meta-pred function mode)
  "A list of (SENTENCE ASSERTION SPEC) for the META-PRED facts in view about a
spec-predicate (MODE :genl-preds) or spec-inverse (:genl-inverse) of ASENT's
predicate: SENTENCE is what the fact says of that predicate, with the function
term in it."
  (let ((pred (atomic-sentence-predicate asent))
        (exists-first? (eq meta-pred #$relationExistsInstance))
        (result nil))
    (when (fort-p pred)
      (dolist (spec (if (eq mode :genl-preds)
                        (inference-all-spec-predicates pred)
                        (inference-all-spec-inverses pred)))
        (dolist (assertion (ignore-errors (gather-gaf-arg-index spec 1 meta-pred)))
          (when (and (gaf-assertion? assertion)
                     (relevant-mt? (assertion-mt assertion))
                     (= 4 (length (gaf-formula assertion))))
            (destructuring-bind (arg2 arg3) (cddr (gaf-formula assertion))
              (let* ((naut (list function spec arg2 arg3))
                     (object (if exists-first? arg3 arg2))
                     ;; with the predicate itself the term comes first for
                     ;; relationExistsInstance and second for the other; an
                     ;; inverse turns that round
                     (naut-first? (if (eq mode :genl-preds) exists-first? (not exists-first?))))
                (push (list (if naut-first? (list pred naut object) (list pred object naut))
                            assertion spec)
                      result)))))))
    (nreverse result)))

(defun relation-instance-unify-expand (asent meta-pred function mode)
  (let ((pred (atomic-sentence-predicate asent)))
    (dolist (candidate (relation-instance-candidates asent meta-pred function mode))
      (destructuring-bind (sentence assertion spec) candidate
        (let ((v-bindings (term-unify asent sentence t t)))
          (when v-bindings
            (removal-add-node assertion v-bindings
                              (unless (eq spec pred)
                                (list (make-hl-support :opaque
                                                       (list (if (eq mode :genl-preds)
                                                                 #$genlPreds
                                                                 #$genlInverse)
                                                             spec pred))))))))))
  nil)

(defun relation-instance-unify-cost (asent meta-pred function mode)
  (max *expensive-hl-module-check-cost*
       (length (relation-instance-candidates asent meta-pred function mode))))

;; [Clyc] NEW 2026-12-28. The :exclusive functions of the four pruning
;; modules were stripped. On the server a literal about an unnamed thing with
;; a predicate other than the thing's own is pruned: for
;; (p2 (#$RelationAllExistsFn d r0 c1 c0)) its only tactic is
;; REMOVAL-RELATION-ALL-EXISTS-PRUNE, complete at cost 0, so the literal has
;; no answer and no rule is tried on it, while (r0 <that term> ?Y) and
;; (#$isa <that term> c0) are worked as usual (store of the tnc4 question
;; (and (p2 ?X) (r0 ?X ?Y)), notes/planner.md). RECONSTRUCTED: the module
;; takes the literal over unless its predicate is an HL predicate or a more
;; general predicate or inverse of the predicate the term is made with.
(defparameter *clyc-unnamed-term-prune?* t)

(defun clyc-unnamed-term-prune? (asent function pred-argnum)
  (let ((pred (atomic-sentence-predicate asent)))
    (and *clyc-unnamed-term-prune?*
         (fort-p pred)
         (not (hl-predicate-p pred))
         (let ((nauts nil))
           ;; (the term may be a NART)
           (labels ((walk (x)
                      (cond ((nart-p x) (walk (ignore-errors (nart-el-formula x))))
                            ((consp x)
                             (when (and (eq (car x) function)
                                        (ignore-errors (nth pred-argnum x)))
                               (push x nauts))
                             (loop for y on x
                                   do (walk (car y))
                                      (when (and (cdr y) (atom (cdr y))) (return)))))))
             (walk (atomic-sentence-args asent)))
           (and nauts
                (notany (lambda (naut)
                          (let ((own (nth pred-argnum naut)))
                            (and (fort-p own)
                                 (or (eq own pred)
                                     (ignore-errors (genl-predicate? own pred))
                                     (ignore-errors (genl-inverse? own pred))))))
                        nauts))))))

(defun removal-relation-all-exists-prune (asent &optional sense)
  (declare (ignore sense))
  (clyc-unnamed-term-prune? asent #$RelationAllExistsFn 2))

(defun removal-relation-exists-all-prune (asent &optional sense)
  (declare (ignore sense))
  (clyc-unnamed-term-prune? asent #$RelationExistsAllFn 2))

(defmacro define-relation-instance-functions (prefix meta-pred function arg1-mode arg2-mode
                                              unbound-arg1-mode unbound-arg2-mode)
  (flet ((name (control &rest args) (intern (apply #'format nil control prefix args) :clyc)))
    `(progn
       ,@(loop for (kind mode) in `(("UNIFY-ARG1" ,arg1-mode) ("UNIFY-ARG2" ,arg2-mode)
                                    ("UNBOUND-ARG1" ,unbound-arg1-mode)
                                    ("UNBOUND-ARG2" ,unbound-arg2-mode))
               collect `(defun ,(name "~a-~a-COST" kind) (asent &optional sense)
                          (declare (ignore sense))
                          (relation-instance-unify-cost asent ,meta-pred ,function ,mode))
               collect `(defun ,(name "~a-~a-EXPAND" kind) (asent &optional sense)
                          (declare (ignore sense))
                          (relation-instance-unify-expand asent ,meta-pred ,function ,mode)))
       ;; the closed sentence, with the function term written out
       (defun ,(name "~a-CHECK-REQUIRED") (asent &optional sense)
         (declare (ignore sense))
         (and (or (relation-instance-check asent ,meta-pred ,function :genl-preds)
                  (relation-instance-check asent ,meta-pred ,function :genl-inverse))
              t))
       (defun ,(name "~a-CHECK-EXPAND") (asent &optional sense)
         (declare (ignore sense))
         (let ((candidate (or (relation-instance-check asent ,meta-pred ,function :genl-preds)
                              (relation-instance-check asent ,meta-pred ,function :genl-inverse))))
           (when candidate
             (removal-add-node (second candidate))))
         nil)
       ;; [Clyc] 2026-12-28: see CLYC-UNNAMED-TERM-PRUNE? (it was: never)
       (defun ,(name "~a-PRUNE") (asent &optional sense)
         (declare (ignore sense))
         (clyc-unnamed-term-prune? asent ,function 1)))))

(defun relation-instance-check (asent meta-pred function mode)
  (find asent (relation-instance-candidates asent meta-pred function mode)
        :key #'first :test #'equal))

(define-relation-instance-functions "REMOVAL-RELATION-EXISTS-INSTANCE"
  #$relationExistsInstance #$RelationExistsInstanceFn
  :genl-preds :genl-inverse :genl-inverse :genl-preds)

(define-relation-instance-functions "REMOVAL-RELATION-INSTANCE-EXISTS"
  #$relationInstanceExists #$RelationInstanceExistsFn
  :genl-inverse :genl-preds :genl-preds :genl-inverse)

;;; (#$relationExistsInstance P COL i) from a known case: (P x i) for some x
;;; in COL. The other one likewise.

(defun relation-instance-via-exemplar (asent)
  (destructuring-bind (meta-pred pred arg2 arg3) asent
    (when (and (fort-p pred)
               (not (hl-predicate-p pred))
               (< *removal-recursive-ask-depth* 3))
      (let* ((variable (intern "?EXEMPLAR" :clyc))
             (sentence (if (eq meta-pred #$relationExistsInstance)
                           (list #$and (list pred variable arg3) (list #$isa variable arg2))
                           (list #$and (list pred arg2 variable) (list #$isa variable arg3))))
             (*removal-recursive-ask-depth* (1+ *removal-recursive-ask-depth*)))
        (when (ignore-errors (new-cyc-query sentence *mt* '(:max-number 1 :new-terms-allowed? nil)))
          (removal-add-node (make-hl-support :opaque asent))))))
  nil)

(defun removal-relation-exists-instance-via-exemplar-cost (asent &optional sense)
  (declare (ignore asent sense))
  *expensive-hl-module-check-cost*)

(defun removal-relation-exists-instance-via-exemplar-expand (asent &optional sense)
  (declare (ignore sense))
  (relation-instance-via-exemplar asent))

(defun removal-relation-instance-exists-via-exemplar-cost (asent &optional sense)
  (declare (ignore asent sense))
  *expensive-hl-module-check-cost*)

(defun removal-relation-instance-exists-via-exemplar-expand (asent &optional sense)
  (declare (ignore sense))
  (relation-instance-via-exemplar asent))

;;; Commutative predicates of three or more arguments: a stored fact answers
;;; for every order of the arguments that may be exchanged.

(defun commutative-asent-permutations (asent)
  "ASENT with its exchangeable arguments in every order, without duplicates."
  (let* ((pred (atomic-sentence-predicate asent))
         (args (formula-args asent))
         (groups (if (commutative-relation-p pred)
                     (list (numlist (length args) 1))
                     (partially-commutative-argnums pred (length args))))
         (results (list args)))
    (dolist (group groups)
      (let ((new nil))
        (dolist (arglist results)
          (dolist (permutation (permute-list (mapcar (lambda (argnum) (nth (1- argnum) arglist)) group)))
            (let ((copy (copy-list arglist)))
              (loop for argnum in group
                    for value in permutation
                    do (setf (nth (1- argnum) copy) value))
              (pushnew copy new :test #'equal))))
        (setf results new)))
    (mapcar (lambda (arglist) (cons pred arglist)) results)))

(defun commutative-lookup (asent sense)
  (let ((result nil))
    (when (<= (length (formula-args asent)) 6)
      (dolist (permuted (commutative-asent-permutations asent))
        (dolist (pair (gaf-lookup-unify permuted sense))
          (pushnew pair result :test #'equal))))
    result))

(defun commutative-lookup-iterator (asent sense)
  (let ((result (commutative-lookup asent sense)))
    (when result
      (new-list-iterator result))))

;; [Clyc] 2026-12-28: as the server's tactics have it (tacs-sweep.sh tqm):
;; a closed sentence costs an expensive check, 1.5
;; ((#$commutativeInArgs #$multiplicationUnits 1 2)), and an open one the
;; best lookup index of each order of the arguments, added up
;; ((#$commutativeInArgs ?X 2 3) costs 4: the predicate has two facts and
;; the arguments two orders). It was the number of answers.
(defun commutative-lookup-cost (asent)
  (if (fully-bound-p asent)
      *expensive-hl-module-check-cost*
      (let ((cost 0))
        (when (<= (length (formula-args asent)) 6)
          (dolist (permuted (commutative-asent-permutations asent))
            (incf cost (or (ignore-errors (num-best-gaf-lookup-index permuted :true)) 0))))
        (max 1 cost))))

(defun removal-commutative-lookup-pos-cost (asent &optional sense)
  (declare (ignore sense))
  (commutative-lookup-cost asent))
(defun removal-commutative-lookup-neg-cost (asent &optional sense)
  (declare (ignore sense))
  (commutative-lookup-cost asent))
(defun removal-commutative-lookup-neg-completeness (asent)
  (removal-lookup-neg-completeness asent))
(defun removal-commutative-lookup-pos-iterator (asent)
  (commutative-lookup-iterator asent :pos))
(defun removal-commutative-lookup-neg-iterator (asent)
  (commutative-lookup-iterator asent :neg))
(defun removal-commutative-supports (assertion)
  (list assertion (additional-isa-support (gaf-predicate assertion) #$CommutativeRelation)))

(defun removal-partially-commutative-lookup-pos-cost (asent &optional sense)
  (declare (ignore sense))
  (commutative-lookup-cost asent))
(defun removal-partially-commutative-lookup-neg-cost (asent &optional sense)
  (declare (ignore sense))
  (commutative-lookup-cost asent))
(defun removal-partially-commutative-lookup-neg-completeness (asent)
  (removal-lookup-neg-completeness asent))
(defun removal-partially-commutative-lookup-pos-iterator (asent)
  (commutative-lookup-iterator asent :pos))
(defun removal-partially-commutative-lookup-neg-iterator (asent)
  (commutative-lookup-iterator asent :neg))
(defun removal-partially-commutative-supports (assertion)
  ;; [Clyc] and the facts that say which arguments commute, as the server
  ;; lists them (forms tests sampsup, sampsup2)
  (let ((predicate (gaf-predicate assertion)))
    (append (list assertion (additional-isa-support predicate #$PartiallyCommutativePredicate))
            (let ((*relevant-mt-function* #'relevant-mt-is-everything)
                  (*mt* #$EverythingPSC))
              (append (ignore-errors (gather-gaf-arg-index predicate 1 #$commutativeInArgs))
                      (ignore-errors (gather-gaf-arg-index predicate 1 #$commutativeInArgsAndRest)))))))

;;; A commutative predicate that is not a #$SymmetricBinaryPredicate, used
;;; with two arguments (one of variable arity, say): the commutative modules
;;; above want three arguments and the symmetric ones a symmetric predicate,
;;; so (meet amy ?Y) missed a stored (meet ben amy). The server answers it
;;; (steps-test.sh tripscen). NEW modules.

(defun clyc-commutative-not-symmetric-predicate-p (predicate)
  (and (fort-p predicate)
       (inference-commutative-predicate-p predicate)
       (not (inference-symmetric-predicate? predicate))))

(toplevel
  (inference-removal-module :removal-clyc-commutative-binary-lookup-pos
    (list :sense :pos
          :arity nil
          :required-pattern '((:test clyc-commutative-not-symmetric-predicate-p) :anything :anything)
          :cost 'removal-commutative-lookup-pos-cost
          :input-extract-pattern '(:template (:bind asent) (:value asent))
          :output-generate-pattern '(:call removal-commutative-lookup-pos-iterator :input)
          :output-decode-pattern '(:template ((:bind bindings) (:bind assertion))
                                             ((:value bindings) (:value assertion)))
          :output-construct-pattern '(:call subst-bindings (:value bindings) (:value asent))
          :support-pattern '(:call removal-commutative-supports (:value assertion))
          :documentation "(<commutative predicate> <arg1> <arg2>)
from (<commutative predicate> <arg2> <arg1>) assertion, for a commutative
predicate that is not a #$SymmetricBinaryPredicate"
          :example "(#$meet <some person> ?WHO)"))
  (inference-removal-module :removal-clyc-commutative-binary-lookup-neg
    (list :sense :neg
          :arity nil
          :required-pattern '((:test clyc-commutative-not-symmetric-predicate-p) :anything :anything)
          :cost 'removal-commutative-lookup-neg-cost
          :completeness-pattern '(:call removal-commutative-lookup-neg-completeness :input)
          :input-extract-pattern '(:template (:bind asent) (:value asent))
          :output-generate-pattern '(:call removal-commutative-lookup-neg-iterator :input)
          :output-decode-pattern '(:template ((:bind bindings) (:bind assertion))
                                             ((:value bindings) (:value assertion)))
          :output-construct-pattern '(:call subst-bindings (:value bindings) (:value asent))
          :support-pattern '(:call removal-commutative-supports (:value assertion))
          :documentation "(#$not (<commutative predicate> <arg1> <arg2>))
from (#$not (<commutative predicate> <arg2> <arg1>)) assertion, for a
commutative predicate that is not a #$SymmetricBinaryPredicate"
          :example "(#$not (#$meet <some person> ?WHO))")))

;;; (#$not (S a ?X)) from a stored (#$not (S b a)) for a symmetric S, and
;;; (#$not (A ?X ?Y)) from a stored (A b a) for an asymmetric A.

(defun removal-symmetric-lookup-neg-cost (asent &optional sense)
  (declare (ignore sense))
  (if (fully-bound-p asent)
      *hl-module-check-cost*
      (max 1 (length (gaf-lookup-unify (symmetric-asent asent) :neg)))))
(defun removal-symmetric-lookup-neg-completeness (asent)
  (removal-lookup-neg-completeness asent))
(defun removal-symmetric-lookup-neg-iterator (asent)
  (let ((result (gaf-lookup-unify (symmetric-asent asent) :neg)))
    (when result
      (new-list-iterator result))))

(defun removal-asymmetric-lookup-cost (asent &optional sense)
  (declare (ignore sense))
  (max 1 (length (gaf-lookup-unify (symmetric-asent asent) :pos))))
(defun removal-asymmetric-lookup-completeness (asent)
  (removal-lookup-neg-completeness asent))
(defun removal-asymmetric-lookup-iterator (asent)
  (let ((result (gaf-lookup-unify (symmetric-asent asent) :pos)))
    (when result
      (new-list-iterator result))))
(defun removal-asymmetric-supports (assertion)
  (list assertion (additional-isa-support (gaf-predicate assertion) #$AsymmetricBinaryPredicate)))

;;; (R a ?X) for (#$reflexiveOn R COL) and a in COL: ?X is a.

(defun reflexive-on-cols (pred)
  (remove-if-not #'fort-p (pred-values-in-relevant-mts pred #$reflexiveOn nil 1 2)))

(defun removal-reflexive-on-expand (asent &optional sense)
  (declare (ignore sense))
  (let* ((pred (atomic-sentence-predicate asent))
         (arg1 (atomic-sentence-arg1 asent))
         (arg2 (atomic-sentence-arg2 asent))
         (term (if (fully-bound-p arg1) arg1 arg2)))
    (dolist (col (reflexive-on-cols pred))
      (when (ignore-errors (isa? term col))
        (let ((v-bindings (term-unify asent (list pred term term) t t)))
          (when v-bindings
            (removal-add-node (make-hl-support :opaque (list #$reflexiveOn pred col))
                              v-bindings
                              (list (make-hl-support :isa (list #$isa term col))))
            (return))))))
  nil)

(defun reflexive-on-completness (asent)
  (declare (ignore asent))
  :grossly-incomplete)

;;; (#$genls (#$CollectionSubsetFn C1 S1) (#$CollectionSubsetFn C2 S2)) for
;;; sets written out: C1 a spec of C2 and every element of S1 in S2.

(defun removal-genls-collection-subset-check-pos-expand (asent &optional sense)
  (declare (ignore sense))
  (flet ((formula (term) (if (nart-p term) (nart-el-formula term) term)))
    (let ((spec (formula (atomic-sentence-arg1 asent)))
          (genl (formula (atomic-sentence-arg2 asent))))
      (when (and (consp spec) (consp genl)
                 (= 3 (length spec)) (= 3 (length genl)))
        (let ((spec-set (formula (third spec)))
              (genl-set (formula (third genl))))
          (when (and (consp spec-set) (consp genl-set)
                     (eq (first spec-set) #$TheSet)
                     (eq (first genl-set) #$TheSet)
                     (subsetp (rest spec-set) (rest genl-set) :test #'same-term-modulo-narts?)
                     (ignore-errors (genl? (second spec) (second genl))))
            (removal-add-node (make-hl-support :opaque asent)))))))
  nil)

;;; ---------------------------------------------------------------------
;;; Third batch (steps-test.sh negfam).

;;; (#$not (SPEC a b)) from a stored (#$not (GENL a b)), and from a stored
;;; (#$not (GENL-INVERSE b a)).

(defun genlpreds-neg-lookup (asent)
  (let ((pred (atomic-sentence-predicate asent))
        (args (atomic-sentence-args asent))
        (result nil))
    (when (fort-p pred)
      (dolist (genl (ignore-errors (all-genl-predicates pred)))
        (unless (eq genl pred)
          (dolist (pair (gaf-lookup-unify (cons genl args) :neg))
            (push pair result))))
      (when (= 2 (length args))
        (dolist (genl (ignore-errors (all-genl-inverses pred)))
          (dolist (pair (gaf-lookup-unify (list genl (second args) (first args)) :neg))
            (push pair result)))))
    (nreverse result)))

(defun genlpreds-neg-lookup-iterator (asent)
  (let ((result (genlpreds-neg-lookup asent)))
    (when result
      (new-list-iterator result))))

(defun genlpreds-neg-lookup-cost (asent)
  (if (fully-bound-p asent)
      *typical-hl-module-check-cost*
      (max 1 (length (genlpreds-neg-lookup asent)))))

(defun removal-genlpreds-lookup-neg-completeness (asent)
  (removal-lookup-neg-completeness asent))
(defun removal-genlpreds-lookup-neg-cost (asent &optional sense)
  (declare (ignore sense))
  (genlpreds-neg-lookup-cost asent))
(defun removal-genlpreds-lookup-neg-iterator (asent)
  (genlpreds-neg-lookup-iterator asent))

(defun removal-genlpreds-pred-index-neg-completeness (asent)
  (removal-lookup-neg-completeness asent))
(defun removal-genlpreds-pred-index-neg-cost (asent &optional sense)
  (declare (ignore sense))
  (genlpreds-neg-lookup-cost asent))
(defun removal-genlpreds-pred-index-neg-iterator (asent)
  (genlpreds-neg-lookup-iterator asent))

;; the inverse links are covered by the functions above
(defun removal-genlinverse-lookup-neg-completeness (asent)
  (removal-lookup-neg-completeness asent))
(defun removal-genlinverse-lookup-neg-cost (asent &optional sense)
  (declare (ignore asent sense))
  *typical-hl-module-check-cost*)
(defun removal-genlinverse-lookup-neg-iterator (asent)
  (declare (ignore asent))
  nil)
(defun removal-genlinverse-pred-index-neg-completeness (asent)
  (removal-lookup-neg-completeness asent))
(defun removal-genlinverse-pred-index-neg-cost (asent &optional sense)
  (declare (ignore asent sense))
  *typical-hl-module-check-cost*)
(defun removal-genlinverse-pred-index-neg-iterator (asent)
  (declare (ignore asent))
  nil)

;;; (#$not (P a b)) when an argument cannot be of the type P requires there:
;;; the server says so of a term in a collection disjoint with the
;;; argument type. NEW module.

(defun removal-ill-typed-neg-argument (asent)
  "The first (ARGNUM TERM COL) where TERM is provably not in the COL that
ASENT's predicate requires at ARGNUM, or NIL."
  (let ((pred (atomic-sentence-predicate asent)))
    (when (and (fort-p pred) (not (hl-predicate-p pred))
               ;; not in the proof of a negated literal by a rule, as for
               ;; the not-admitted module below (steps test admneg)
               (let ((problem (ignore-errors (currently-active-problem))))
                 (not (and problem
                           (fboundp 'clyc-problem-under-negative-transformation?)
                           (ignore-errors
                            (funcall 'clyc-problem-under-negative-transformation? problem))))))
      (loop for arg in (atomic-sentence-args asent)
            for argnum from 1
            do (when (fort-p arg)
                 (dolist (col (ignore-errors (argn-isa pred argnum)))
                   (when (and (fort-p col)
                              ;; NOT-ISA? alone is true also of an instance
                              (ignore-errors (and (not (isa? arg col)) (not-isa? arg col))))
                     (return-from removal-ill-typed-neg-argument (list argnum arg col)))))))))

(defun removal-ill-typed-neg-required (asent &optional sense)
  (declare (ignore sense))
  (and (removal-ill-typed-neg-argument asent) t))

(defun removal-ill-typed-neg-expand (asent &optional sense)
  (declare (ignore sense))
  (let ((found (removal-ill-typed-neg-argument asent)))
    (when found
      (destructuring-bind (argnum term col) found
        (removal-add-node (make-hl-support :opaque (make-negation asent))
                          nil
                          (list (make-hl-support :opaque (list #$argIsa (atomic-sentence-predicate asent) argnum col))
                                (make-hl-support :isa (make-negation (list #$isa term col))))))))
  nil)

(toplevel
  (inference-removal-module :removal-ill-typed-neg
    (list :sense :neg
          :required-pattern (cons :fort :fully-bound)
          :required 'removal-ill-typed-neg-required
          :cost-expression '*typical-hl-module-check-cost*
          :completeness :incomplete
          :expand 'removal-ill-typed-neg-expand
          :documentation "(#$not (<predicate> . <fully bound>)) when an argument is in a collection
disjoint with the type the predicate requires at its place"
          :example "(#$not (#$spouse #$PlanetMars #$AbrahamLincoln))")))

;;; ---------------------------------------------------------------------
;;; Two preference functions that modules name and that had no body. Each
;;; call was passed over and counted in *missing-larkc-skipped*
;;; (tools/tests/skipped.sh showed 59,927 such calls over the answer sets).

;; ASSUMPTION, from the one constant the original left behind (:disallowed):
;; a literal whose predicate is a variable waits while another literal can
;; still bind that variable; otherwise the module has no opinion.
;; 2026-12-27: not when one of its arguments is a term. The facts are then
;; read from that term's index, and the server does so: (#$and (#$isa ?P
;; #$BinaryPredicate) (?P A ?X)) has its six answers there, where both
;; literals waited for each other here and there were none (steps test rkq2).
(defun pred-unbound-pos-preference (asent bindable-vars strategic-context)
  (declare (ignore strategic-context))
  (let ((pred (atomic-sentence-predicate asent)))
    (when (and (not (fully-bound-p pred))
               (if (consp pred)
                   (some (lambda (variable) (tree-find variable pred)) bindable-vars)
                   (member pred bindable-vars)))
      ;; 2027-01-01 (steps test clinmeta; tacs-sweep.sh jop): with a term
      ;; among its arguments the server's literal is GROSSLY-DISPREFERRED,
      ;; not without an opinion: of (#$and (#$genlPreds ?PR R) (?PR ?A X))
      ;; it runs the order that starts with #$genlPreds and discards both
      ;; the plain join and the other order, so a fact of a spec predicate
      ;; answers for R too. Here the plain join was run when both literals
      ;; were cheap, and the answer for R was lost.
      (if (notany #'indexed-term-p (atomic-sentence-args asent))
          :disallowed
          :grossly-dispreferred))))

;; ASSUMPTION: as ALL-INSTANCES-POS-PREFERENCE, without the completeness
;; test, which is about #$isa: listing the quoted instances of a collection
;; is the last thing to try.
(defun all-quoted-instances-pos-preference (asent bindable-vars strategic-context)
  (declare (ignore bindable-vars strategic-context))
  (if (collection-p (atomic-sentence-arg2 asent))
      :dispreferred
      :grossly-dispreferred))

;;; (#$not (#$admittedSentence S)) is true exactly when S is not admitted,
;;; as on the server (steps-test.sh typefam). NEW module.

(defun removal-not-admitted-sentence-expand (asent &optional sense)
  (declare (ignore sense))
  (let ((sentence (formula-arg asent 1)))
    (when (not (and (el-formula-p sentence)
                    (ignore-errors (let ((*wff-mode* :strict))
                                     (el-wff? sentence *mt*)))))
      (removal-add-node (make-hl-support :opaque (make-negation asent)))))
  nil)

(toplevel
  (inference-removal-module :removal-not-admitted-sentence
    (list :sense :neg :predicate #$admittedSentence
          :required-pattern (list #$admittedSentence :fully-bound)
          :cost-expression '*typical-hl-module-check-cost*
          :expand 'removal-not-admitted-sentence-expand
          :documentation "(#$not (#$admittedSentence <sentence>)): the sentence is not well formed"
          :example "(#$not (#$admittedSentence (#$isa #$PlanetMars 5)))")))

;;; (#$not (P a b)) when (P a b) could not be asserted. This is the
;;; server's own module: its support for (#$not (#$arity #$isa 3)) is
;;; (:ADMIT (#$not (#$admittedSentence (#$arity #$isa 3)))). It covers a
;;; second value for a single-entry argument place and an argument of the
;;; wrong type. With a variable in the sentence the server says nothing.
;;; NEW module.

;; [Clyc] NEW, from server probes (steps test admneg). The server does not
;; use this module in the proof of a negated literal by a rule: with (#$implies
;; (P ?X) (Q ?X 2)) and a (Q a 2) that is not admitted, (#$not (Q a 2)) is
;; true but (#$not (P a)) is not concluded, while a positive literal is
;; proved through a rule whose antecedent holds such a negation. Without the
;; limit Clyc drew conclusions from sentences that were only ill formed
;; ((#$broaderTerm #$ImamSadiqUniversity #$UnitedStatesOfAmerica), answers
;; test sampd1). ASSUMPTION: the nearest transformation above the problem
;; decides.
(defun clyc-problem-under-negative-transformation? (problem)
  "True when the nearest transformation link above PROBLEM transformed a
negated literal."
  (let ((seen nil)
        (frontier (list problem))
        (steps 0))
    (loop while (and frontier (< steps 200))
          do (let ((current (pop frontier)))
               (incf steps)
               (unless (member current seen)
                 (push current seen)
                 (do-problem-dependent-links (link current)
                   (let ((supported (ignore-errors (problem-link-supported-problem link))))
                     (cond ((null supported))
                           ((transformation-link-p link)
                            (when (and (single-literal-problem-p supported)
                                       (eq :neg (single-literal-problem-sense supported)))
                              (return-from clyc-problem-under-negative-transformation? t)))
                           ((problem-p supported)
                            (push supported frontier))))))))
    nil))

(defun removal-not-admitted-neg-applies? (asent)
  (let ((pred (atomic-sentence-predicate asent)))
    (and (fort-p pred)
         (not *not-admitted-neg-suspended?*)
         (let ((problem (ignore-errors (currently-active-problem))))
           (not (and problem
                     (ignore-errors (clyc-problem-under-negative-transformation? problem)))))
         ;; asked with something that is no microtheory (module-sweep):
         ;; no answer
         (ignore-errors (hlmt-p *mt*))
         (not (member pred (list #$admittedSentence #$admittedArgument)))
         ;; [Clyc] 2027-01-02 (forms test nbfcnt): not for #$negationInverse
         ;; between two terms. The server has no answer for (#$not
         ;; (#$negationInverse #$Dog #$superTaxons)) or with (#$JuvenileFn
         ;; #$Dog) there, and gives the :ADMIT proof for the number 3 and
         ;; for the same questions with #$negationPreds and #$genlInverse.
         (not (and (eq pred #$negationInverse)
                   (every #'fort-p (atomic-sentence-args asent))))
         ;; Judged leniently, as an assert is, not strictly as
         ;; #$admittedSentence is: the server does not deny a stored fact
         ;; whose argument has its type in a microtheory out of view,
         ;; though it does not admit the sentence there either.
         (or (not (ignore-errors (el-wff? asent *mt*)))
             ;; [Clyc] 2026-12-29 (answers test negex): a term that is no
             ;; sentence where the predicate wants a sentence is not
             ;; admitted either: (#$not (#$assertedSentence #$Dog)),
             ;; (#$not (#$kbSentence #$Dog)), (#$not (#$termFormulas
             ;; #$Predicate #$Dog)). The lenient check let a constant pass.
             ;; The type check lets anything pass as an argument of
             ;; #$natFunction and #$natArgument (arg-type.lisp); the server
             ;; affirms (#$not (#$natFunction #$Dog #$JuvenileFn)), (#$not
             ;; (#$natFunction (#$TerritoryFn #$France) 5)) and (#$not
             ;; (#$natArgument 5 1 #$Dog)).
             (and (member pred (list #$natFunction #$natArgument))
                  (let ((arg1 (atomic-sentence-arg1 asent))
                        (arg2 (atomic-sentence-arg2 asent)))
                    (or (not (or (nart-p arg1)
                                 (and (consp arg1) (fort-p (car arg1)))))
                        (and (eq pred #$natFunction)
                             (not (and (fort-p arg2)
                                       (ignore-errors
                                        (fort-has-type-in-any-mt? arg2 #$Function-Denotational))))))))
             (loop for arg in (atomic-sentence-args asent)
                   for argnum from 1
                   thereis (and (fort-p arg)
                                (not (ignore-errors (isa-mt? arg)))
                                (ignore-errors (sentence-arg? pred argnum *mt*))))))))

(defun removal-not-admitted-neg-required (asent &optional sense)
  (declare (ignore sense))
  (removal-not-admitted-neg-applies? asent))

(defun removal-not-admitted-neg-expand (asent &optional sense)
  (declare (ignore sense))
  (when (removal-not-admitted-neg-applies? asent)
    (removal-add-node (make-hl-support :opaque (make-negation asent))
                      nil
                      (list (make-hl-support :opaque
                                             (make-negation (list #$admittedSentence asent))))))
  nil)

(toplevel
  (inference-removal-module :removal-not-admitted-neg
    (list :sense :neg
          :required-pattern (cons :fort :fully-bound)
          :required 'removal-not-admitted-neg-required
          :cost-expression '*typical-hl-module-check-cost*
          :completeness :incomplete
          :expand 'removal-not-admitted-neg-expand
          :documentation "(#$not (<predicate> . <fully bound>)) when the sentence is not admitted"
          :example "(#$not (#$arity #$isa 3))")))

;; [Clyc] The module above is generic and so does not reach a predicate that
;; is declared solely specific. The server uses it for #$natFunction and
;; #$natArgument: (#$not (#$natFunction #$Dog #$JuvenileFn)) is true, #$Dog
;; being no function term, while (#$not (#$natFunction (#$JuvenileFn #$Dog)
;; #$AdultFn)) is not answered (probed 2026-12-25; answers test modnegjoin).
;; Registered for those two only; what the server does for the other solely
;; specific predicates is not probed.
(toplevel
  (dolist (pred (list #$natFunction #$natArgument))
    (inference-removal-module
        (intern (format nil "REMOVAL-NOT-ADMITTED-NEG-~a" (string-upcase (constant-name pred))) :keyword)
      (list :sense :neg :predicate pred
            :required-pattern (cons pred :fully-bound)
            :required 'removal-not-admitted-neg-required
            :cost-expression '*typical-hl-module-check-cost*
            :completeness :incomplete
            :expand 'removal-not-admitted-neg-expand
            :documentation "(#$not (<predicate> . <fully bound>)) when the sentence is not admitted"
            :example "(#$not (#$natFunction #$Dog #$JuvenileFn))"))))

;; [Clyc] The predicates that take only their own modules do not get the
;; generic module above, and the server affirms the negation of a sentence
;; that is not admitted for them too: (#$not (#$genls #$PlanetMars #$Dog)),
;; (#$not (#$isa #$Dog #$PlanetMars)), (#$not (#$genlMt #$Dog #$BaseKB)),
;; (#$not (#$genlPreds #$isa #$between)).  One module each, for the seven asked.
(toplevel
  (dolist (pred (list #$isa #$genls #$genlMt #$genlPreds #$elementOf #$termOfUnit #$subsetOf))
    (inference-removal-module
     (intern (format nil "REMOVAL-NOT-ADMITTED-NEG-~:@(~a~)" (constant-name pred)) :keyword)
     (list :sense :neg
           :predicate pred
           :required-pattern (cons pred :fully-bound)
           :required 'removal-not-admitted-neg-required
           :cost-expression '*typical-hl-module-check-cost*
           :completeness :incomplete
           :expand 'removal-not-admitted-neg-expand
           :documentation "(#$not (<predicate> . <fully bound>)) when the sentence is not admitted"
           :example "(#$not (#$genls #$PlanetMars #$Dog))"))))

;; [Clyc] 2026-12-29: the other predicates with modules of their own, probed
;; now (answers tests negex and posex: the negation of every module's example
;; sentence, and of the sentence with a number, a string and #$Dog put in).
;; The server affirms the negation of a sentence that is not admitted for
;; these as well: (#$not (#$assertedSentence 5)), (#$not (#$quotedIsa #$Dog
;; "zz")), (#$not (#$integerBetween 1 #$Dog 3)), (#$not (#$yearOfDate 5
;; (#$MonthFn #$March (#$YearFn 2012)))).
(toplevel
  (dolist (pred (list #$quotedIsa #$argN #$assertedMoreSpecifically #$assertedPredicateArg
                      #$assertedSentence #$assertedTermSentences #$assertedTermSetSentences
                      #$assertionSentence #$sentenceImplies #$dayNumberOfDate
                      #$equalStrings-CaseInsensitive #$commonResidue #$exactlyAssertedSentence
                      #$means #$formulaArity #$genlsDown #$hourNumberOfDate #$integerBetween
                      #$kbSentence #$regexStringMatch #$strongestAssertedSentence
                      #$termExternalIDString #$termFormulas #$unknownSentence #$yearOfDate
                      #$natArgumentsEqual))
    (inference-removal-module
     (intern (format nil "REMOVAL-NOT-ADMITTED-NEG-~:@(~a~)" (constant-name pred)) :keyword)
     (list :sense :neg
           :predicate pred
           :required-pattern (cons pred :fully-bound)
           :required 'removal-not-admitted-neg-required
           :cost-expression '*typical-hl-module-check-cost*
           :completeness :incomplete
           :expand 'removal-not-admitted-neg-expand
           :documentation "(#$not (<predicate> . <fully bound>)) when the sentence is not admitted"
           :example "(#$not (#$assertedSentence 5))"))))

;; [Clyc] NEW 2026-12-29 (answers tests negex and posex). Predicates whose
;; last place holds a value that is worked out from the others: the server
;; affirms the negation of a well-formed closed sentence with another value:
;; (#$not (#$yearOfDate 5 (#$MonthFn #$March (#$YearFn 2012)))), (#$not
;; (#$formulaArity (#$isa #$Dog #$Collection) 5)), (#$not (#$regexStringMatch
;; "a.c" "zz")), (#$not (#$argN #$Dog 2 (#$isa #$Dog #$Collection))). Only for
;; the predicates asked; #$natFunction and #$natArgument are not among them
;; (the server leaves (#$not (#$natArgument (#$JuvenileFn #$Dog) 1 5)) open).
(defun removal-not-worked-out-expand (asent &optional sense)
  (declare (ignore sense))
  (when (and (ignore-errors (hlmt-p *mt*))
             (ignore-errors (el-wff? asent *mt*))
             (multiple-value-bind (answers error)
                 (ignore-errors (removal-recursive-ask asent *mt*))
               (and (null answers) (not (typep error 'condition)))))
    (removal-add-node (make-hl-support :opaque (make-negation asent))))
  nil)

(toplevel
  (dolist (pred (list #$argN #$formulaArity #$regexStringMatch #$termExternalIDString #$means
                      #$commonResidue #$dayNumberOfDate #$hourNumberOfDate #$yearOfDate
                      #$startOffset
                      ;; [Clyc] 2026-12-29 (sweep binneg, answers test
                      ;; asrtneg): the attributes of an assertion named by
                      ;; its sentence, and more values that are worked out.
                      ;; The server affirms (#$not (#$assertionMt (#$isa
                      ;; #$Dog #$BiologicalSpecies) #$BaseKB)), (#$not
                      ;; (#$lengthOfList (#$TheList 1 2 3) 5)), (#$not
                      ;; (#$ist-Asserted #$BaseKB (#$isa #$Dog #$Planet))).
                      #$assertionMt #$assertionID #$assertionTruth #$assertionDirection
                      #$assertionStrength #$assertionHLAssertedArgumentKeyword
                      #$assertionJustificationAttribute #$salientAssertions
                      #$lengthOfList #$monthOfDate #$ist-Asserted
                      #$assertedArg1BinaryPreds #$siblingDisjointWith
                      #$assertionAssertDate #$assertionArguments #$assertionSentence
                      ;; (answers test exactfam; #$checkSentence has no
                      ;; answer on either system, and the server denies it)
                      #$assertedArg1BinaryPreds-Count #$assertedArg1BinaryPreds-CountMin
                      #$checkSentence))
    (inference-removal-module
     (intern (format nil "REMOVAL-NOT-WORKED-OUT-~:@(~a~)" (constant-name pred)) :keyword)
     (list :sense :neg
           :predicate pred
           :required-pattern (cons pred :fully-bound)
           :cost-expression '*typical-hl-module-check-cost*
           :completeness :incomplete
           :expand 'removal-not-worked-out-expand
           :documentation "(#$not (<predicate> . <fully bound>)) when the value worked out is another"
           :example "(#$not (#$formulaArity (#$isa #$Dog #$Collection) 5))"))))

;;; [Clyc] NEW: a closed question about a term that an #$equals fact in view
;;; makes equal to another is answered from what is known of the other. On
;;; the 4.0 server, after (P a b) and (#$equals d b), (P a d) is true, and so
;;; is (P a (F c)) after (#$equals (F c) b); an open (P a ?X) still gives b
;;; alone (probe of 2026-12-25, funscen). The server's own module for this is
;;; not in LarKC.

(defparameter *clyc-within-equality-check?* nil
  "Bound while a sentence with an equal term put in is asked, so that the
asking does not start the same search again.")

(defun clyc-equality-check-variants (asent)
  "ASENT with one or more arguments replaced by terms asserted equal to them
(at most 64 sentences, ASENT itself not among them)."
  ;; [Clyc] 2026-12-28: not the first argument. The server answers (r a j) and
  ;; (r3 a j g) from (r a h), (r3 a h g) and (#$equals j h), but not (r j g)
  ;; from (r h g) nor (u j) from (u h), and the same with #$rewriteOf in
  ;; place of #$equals (steps test rwscen; its support is the stored fact
  ;; and an :equality support). With the first argument replaced as well, as
  ;; it was here, a term that a #$rewriteOf fact of the KB makes equal to
  ;; another took on everything known of the other, and answers under
  ;; #$unknownSentence were lost (negjoins).
  (let* ((args (formula-args asent :ignore))
         (choices (cons (list (first args))
                        (mapcar (lambda (arg)
                                  (cons arg (and (or (fort-p arg) (consp arg))
                                                 (ignore-errors (all-equal-terms arg)))))
                                (rest args)))))
    (when (some #'cdr choices)
      (let ((variants (list nil)))
        (dolist (choice (reverse choices))
          (setf variants (loop for tail in variants
                               append (loop for term in choice collect (cons term tail))))
          (when (> (length variants) 64)
            (setf variants (subseq variants 0 64))))
        (remove asent (mapcar (lambda (args) (cons (formula-arg0 asent) args)) variants)
                :test #'equal)))))

(defun removal-clyc-equality-check-required (asent &optional sense)
  (declare (ignore sense))
  (and (not *clyc-within-equality-check?*)
       (fully-bound-p asent)
       (let ((predicate (atomic-sentence-predicate asent)))
         (and (fort-p predicate)
              (not (member predicate (list #$equals #$different #$isa #$genls #$termOfUnit
                                           #$rewriteOf #$comment #$quotedIsa
                                           #$unknownSentence #$knownSentence)))))
       (some (lambda (arg)
               (and (or (fort-p arg) (consp arg))
                    (or (ignore-errors (asserted-equal-terms-direct arg))
                        ;; [Clyc] 2026-12-28: or a #$rewriteOf fact (rwscen)
                        (and (fort-p arg)
                             (or (some-source-rewrite-of-assertions-somewhere? arg)
                                 (ignore-errors (rewrite-equal-terms arg)))))))
             (rest (formula-args asent :ignore)))
       t))

(defun removal-clyc-equality-check-expand (asent &optional sense)
  (declare (ignore sense))
  (let ((*clyc-within-equality-check?* t))
    (dolist (variant (clyc-equality-check-variants asent))
      (when (ignore-errors (removal-recursive-ask variant *mt*))
        (removal-add-node (make-hl-support :opaque asent))
        (return))))
  nil)

(toplevel
  (inference-removal-module :removal-clyc-equality-check-pos
    (list :sense :pos
          :arity nil
          :required-pattern (cons :fort :fully-bound)
          :required 'removal-clyc-equality-check-required
          :cost-expression '*clyc-core-module-cost*
          :expand 'removal-clyc-equality-check-expand
          :documentation "(<predicate> . <closed arguments>) where an argument is asserted #$equals
to another term: true when the sentence with the other term is"
          :example "(#$bordersOn <a term asserted equal to #$France> #$Germany)")))

;;; [Clyc] NEW: #$sentenceImplies and #$sentenceEquiv for two closed
;;; sentences. The server has modules of its own for them (the KB marks both
;;; predicates as supported by a specific removal module) and LarKC has
;;; none. From its answers (metascen): entailment is logical only, no rule of
;;; the KB is used; (#$and A B) implies A; the order of conjuncts, a double
;;; negation and the rewriting of #$implies as a disjunction make no
;;; difference. What is done here gives those answers: both sentences are
;;; put in clause form, and the first implies the second when each clause of
;;; the second holds every literal of some clause of the first. That is
;;; sound and not complete (no resolution between clauses).
(defun clyc-sentence-clauses (sentence)
  (let ((canon (ignore-errors (canonicalize-cycl-sentence sentence *mt*))))
    (and (consp canon)
         (mapcar #'first canon))))

(defun clyc-clause-subsumes? (clause1 clause2)
  (and (subsetp (first clause1) (first clause2) :test #'equal)
       (subsetp (second clause1) (second clause2) :test #'equal)))

(defun clyc-sentence-implies? (antecedent consequent)
  (or (equal antecedent consequent)
      (let ((clauses1 (clyc-sentence-clauses antecedent))
            (clauses2 (clyc-sentence-clauses consequent)))
        (and clauses1 clauses2
             (every (lambda (clause2)
                      (some (lambda (clause1) (clyc-clause-subsumes? clause1 clause2))
                            clauses1))
                    clauses2)))))

(defun removal-clyc-sentence-implies-expand (asent &optional sense)
  (declare (ignore sense))
  (let ((arg1 (atomic-sentence-arg1 asent))
        (arg2 (atomic-sentence-arg2 asent)))
    (when (and (consp arg1) (consp arg2)
               (clyc-sentence-implies? arg1 arg2)
               (or (not (eq (atomic-sentence-predicate asent) #$sentenceEquiv))
                   (clyc-sentence-implies? arg2 arg1)))
      (removal-add-node (make-hl-support :opaque asent))))
  nil)

(toplevel
  (dolist (pred (list #$sentenceImplies #$sentenceEquiv))
    (inference-removal-module
     (intern (format nil "REMOVAL-CLYC-~:@(~a~)-CHECK" (constant-name pred)) :keyword)
     (list :sense :pos
           :predicate pred
           :required-pattern (list pred :fully-bound :fully-bound)
           :cost-expression '*typical-hl-module-check-cost*
           :completeness :incomplete
           :expand 'removal-clyc-sentence-implies-expand
           :documentation "(<predicate> <sentence> <sentence>): logical entailment between two closed sentences, by their clause forms"
           :example "(#$sentenceImplies (#$and (#$isa #$Dog #$Collection) (#$isa #$Cat #$Collection)) (#$isa #$Dog #$Collection))"))))

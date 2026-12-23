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
          (removal-add-node assertion nil
                            (list (make-hl-support :isa (list #$isa term col))))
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

(defun removal-not-elementof-collection-check-expand (asent &optional sense)
  "(#$not (#$elementOf TERM COL)) when (#$isa TERM COL) has no answer: the
server says this of #$PlanetMars and #$GasGiant, which are not disjoint."
  (declare (ignore sense))
  (let ((sentence (list #$isa (atomic-sentence-arg1 asent) (atomic-sentence-arg2 asent))))
    (when (and (fully-bound-p sentence)
               (null (removal-recursive-ask sentence *mt*)))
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
  (unless (quoted-collection-without-defn? (atomic-sentence-arg2 asent))
    (removal-add-node-when-unanswered asent)))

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

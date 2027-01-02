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

(defparameter *default-superset-cost* *hl-module-check-cost*)

(defparameter *default-nat-all-genls-cost* *average-all-genls-count*)

(defparameter *all-specs-lazy-iteration-threshold* 550)

(defparameter *default-not-superset-cost* 1)

;; Functions in declareFunction order:

(defun inference-genl? (spec genl &optional mt tv)
  (and (inference-collection? spec mt)
       (or (equal spec genl)
           (and (inference-collection? genl mt)
                (genl? spec genl mt tv)))))

;; (defun inference-not-genl? (spec genl &optional mt tv) ...) -- active declareFunction, no body

(defun inference-all-genls (spec &optional mt tv)
  (when (inference-collection? spec mt)
    (all-genls spec mt tv)))

(defun inference-all-specs (genl &optional mt tv)
  (when (inference-collection? genl mt)
    (all-specs genl mt tv)))

;; (defun inference-genls-between (arg1 arg2 &optional arg3) ...) -- active declareFunction, no body

(defun removal-superset-expand (asent &optional sense)
  (declare (ignore sense))
  (let ((spec (atomic-sentence-arg1 asent))
        (genl (atomic-sentence-arg2 asent)))
    ;; [Clyc] 2027-01-02: or the two are made equal by a #$rewriteOf fact.
    ;; The server answers (#$genls #$ElectricalConductor
    ;; (#$StuffTypeByResistanceFn #$ConductorResistance)) and its converse,
    ;; as it takes a collection to be a genl of itself; a kind of the one is
    ;; not thereby a kind of the other ((#$genls #$Meitnerium <the term>)
    ;; has no answer).
    (when (or (inference-genl? spec genl)
              (and (or (fort-p spec) (consp spec))
                   (or (fort-p genl) (consp genl))
                   (ignore-errors (rewrite-equal? spec genl))
                   (ignore-errors (inference-collection? spec nil))))
      (removal-add-node (make-hl-support :genls asent))))
  nil)

;; [Clyc] The two expand functions for a function term that has no NART were
;; stripped. RECONSTRUCTED from the modules' documentation ("via #$resultGenl
;; and #$resultGenlArg") and the server's answers, which count the term among
;; its own genls.
(defun naut-direct-genls (naut)
  "[Clyc] The collections (#$resultGenl F C) and (#$resultGenlArg F N) give NAUT."
  (let ((functor (nat-functor naut))
        (result nil))
    (when (and (fort-p functor)
               (naut-args-well-typed-anywhere? naut))
      (dolist (assertion (gather-gaf-arg-index functor 1 #$resultGenl))
        (when (and (valid-assertion assertion)
                   (eq :true (assertion-truth assertion)))
          (pushnew (gaf-arg2 assertion) result :test #'equal)))
      (dolist (assertion (gather-gaf-arg-index functor 1 #$resultGenlArg))
        (when (and (valid-assertion assertion)
                   (eq :true (assertion-truth assertion)))
          (let ((argnum (gaf-arg2 assertion)))
            (when (and (integerp argnum) (< 0 argnum (length naut)))
              (pushnew (nth argnum naut) result :test #'equal))))))
    (nreverse result)))

(defun naut-all-genls (naut)
  "[Clyc] NAUT and every genl of its result collections."
  (let ((result (list naut)))
    (dolist (col (naut-direct-genls naut))
      (dolist (genl (cond ((fort-p col) (inference-all-genls col))
                          ((consp col) (naut-all-genls col))
                          (t nil)))
        (pushnew genl result :test #'equal)))
    (nreverse result)))

(defun removal-nat-genls-expand (asent &optional sense)
  (declare (ignore sense))
  (let ((spec (atomic-sentence-arg1 asent))
        (genl (atomic-sentence-arg2 asent)))
    (when (member genl (naut-all-genls spec) :test #'equal)
      (removal-add-node (make-hl-support :genls asent))))
  nil)

(defun removal-all-genls-cost (asent &optional sense)
  (declare (ignore sense))
  (genl-cardinality (atomic-sentence-arg1 asent)))

(defun removal-all-genls-expand (asent &optional sense)
  (declare (ignore sense))
  (let* ((subset (atomic-sentence-arg1 asent))
         (arg2 (atomic-sentence-arg2 asent))
         (collections (inference-all-genls subset)))
    (dolist (collection collections)
      (multiple-value-bind (v-bindings unify-justification)
          (term-unify arg2 collection t t)
        (when v-bindings
          (let* ((unify-arg2 (subst-bindings v-bindings arg2))
                 (formula (list #$genls subset unify-arg2)))
            (removal-add-node (make-hl-support :genls formula)
                              v-bindings
                              unify-justification))))))
  nil)

(defun removal-nat-all-genls-expand (asent &optional sense)
  (declare (ignore sense))
  (let ((subset (atomic-sentence-arg1 asent))
        (arg2 (atomic-sentence-arg2 asent)))
    ;; [Clyc] 2026-12-28 (colfnscen): a function term that is not known to
    ;; be a collection has no genls on the server, not even itself
    (dolist (collection (and (ignore-errors (isa? subset #$Collection))
                             (naut-all-genls subset)))
      (multiple-value-bind (v-bindings unify-justification)
          (term-unify arg2 collection t t)
        (when v-bindings
          (removal-add-node (make-hl-support :genls (list #$genls subset (subst-bindings v-bindings arg2)))
                            v-bindings
                            unify-justification)))))
  nil)

(defun removal-all-specs-cost (asent &optional sense)
  (declare (ignore sense))
  (let ((collection (atomic-sentence-arg2 asent)))
    (max (spec-cardinality collection)
         (relevant-num-gaf-arg-index collection 2 #$genls))))

(defun removal-all-specs-iterator (collection)
  ;; [Clyc] Above *ALL-SPECS-LAZY-ITERATION-THRESHOLD* the original made a
  ;; lazy iterator, which was stripped (287), so a collection with many
  ;; specs had none. The list is made at once for any size.
  (new-list-iterator (inference-all-specs collection)))

;; [Clyc] RECONSTRUCTED; the body was stripped. Fitted to the server:
;; (#$not (#$genls A B)) is true when the two are disjoint
;; ((#$genls #$Dog #$Planet)) and when B is a proper spec of A
;; ((#$genls #$Animal #$Dog)); it is not true merely because no path is
;; known ((#$genls #$Dog #$BrownColor)). The server also says it of
;; (#$genls #$Dog #$Dog), which is true; that is not copied.
;; [Clyc] NEW. A question such as (#$and (P ?X) (#$not (#$genls ?X C))) tests
;; thousands of collections against one C. ALL-DISJOINT-COLLECTIONS of C (the
;; topmost collections disjoint with it) takes from half a second to several,
;; so it is kept for the last few C, with a table of everything below those
;; collections, while the KB does not change and the microtheories in view
;; are the same. The test on a collection is then a walk over its specs.
(defglobal *clyc-disjoint-cache* nil
  "A list of (KEY ROOTS-TABLE BELOW-TABLE), newest first.")

(defun clyc-disjoint-tables (genl)
  "Two tables for GENL: the topmost collections disjoint with it, and those
and everything below them."
  (let* ((key (list genl *mt* *relevant-mt-function* *relevant-mts*
                    (assertion-count) (id-index-next-id *assertion-from-id*)))
         (entry (assoc key *clyc-disjoint-cache* :test #'equal)))
    (unless entry
      (let ((roots (make-hash-table :test #'eq))
            (below (make-hash-table :test #'eq)))
        (dolist (root (ignore-errors (all-disjoint-collections genl)))
          (when (fort-p root)
            (setf (gethash root roots) t)
            (unless (gethash root below)
              (setf (gethash root below) t)
              (dolist (spec (ignore-errors (all-specs root)))
                (setf (gethash spec below) t)))))
        (setf entry (list key roots below))
        (push entry *clyc-disjoint-cache*)
        (when (> (length *clyc-disjoint-cache*) 8)
          (setf *clyc-disjoint-cache* (subseq *clyc-disjoint-cache* 0 8)))))
    (values (second entry) (third entry))))

(defun clyc-some-spec-outside? (spec genl)
  "Whether something below SPEC is known to be outside GENL: a topmost
collection disjoint with GENL lies below SPEC, or, when SPEC has at most
20,000 specs by the KB's estimate, any spec of SPEC is disjoint with GENL."
  (multiple-value-bind (roots below) (clyc-disjoint-tables genl)
    (and (plusp (hash-table-count roots))
         (let ((table (if (<= (or (ignore-errors (spec-cardinality spec)) 0) 20000) below roots)))
           ;; a hit in the table is confirmed by DISJOINT-WITH?, which
           ;; is stricter (three of the sixty pairs of answers test
           ;; notgenls have a spec in the table that it rejects)
           (some (lambda (lower) (and (not (eq lower genl)) (not (eq lower spec)) (gethash lower table)
                                      (ignore-errors (disjoint-with? lower genl))))
                 (ignore-errors (all-specs spec)))))))

(defun removal-not-superset-expand (asent &optional sense)
  (declare (ignore sense))
  (let ((spec (atomic-sentence-arg1 asent))
        (genl (atomic-sentence-arg2 asent)))
    (when (and (fort-p spec) (fort-p genl)
               (collection? spec) (collection? genl)
               (not (equal spec genl))
               (not (genl? spec genl)))
      (cond ((and ;; (GENL need not lie below SPEC: fitted on the 7,132
                  ;; terms of a sampled question against
                  ;; #$SuturingProcedure, answers test sampandn)
                  ;; [Clyc] and something below SPEC is known to be outside
                  ;; GENL: with only (#$genls B A) for two new collections
                  ;; the server does not say (#$not (#$genls A B)); it does
                  ;; once A has another spec that is disjoint with B
                  ;; (steps-test.sh negfam)
                  (clyc-some-spec-outside? spec genl))
             (removal-add-node (if (genl? genl spec)
                                   (make-hl-support :genls (list #$genls genl spec))
                                   (make-hl-support :genls (make-negation asent)))))
            ((ignore-errors (disjoint-with? spec genl))
             (removal-add-node (make-hl-support :disjointwith (list #$disjointWith spec genl))))
            ;; [Clyc] or it is asserted so (steps-test.sh commkinds)
            (t
             (let ((stored (first (gaf-lookup-unify asent :neg))))
               (when stored
                 (removal-add-node (second stored))))))))
  nil)

(defun removal-genls-between-applicability (contextualized-dnf-clause)
  (removal-sbhl-between-applicability contextualized-dnf-clause #$genls))

;; [Clyc] RECONSTRUCTED 2026-12-28; the three were declared without a body.
;; The server makes this tactic for (and (genls A ?X) (genls ?X B)), complete,
;; in place of a join (tacs-sweep.sh tqc). Its cost there is 20 for #$Dog and
;; #$Animal in one store and 36 in another of the same session; 36 is the
;; difference of the two collections' numbers of genls plus one, which is
;; what is given here.
(defun clyc-sbhl-between-parts (contextualized-dnf-clause predicate)
  "[Clyc] Of a clause of two literals (PREDICATE A ?X) and (PREDICATE ?X B):
A, B, the variable, and the two literals in the clause's order with their
microtheories."
  (let ((lower nil) (upper nil) (variable nil))
    (dolist (contextualized-asent (pos-lits contextualized-dnf-clause))
      (destructuring-bind (mt asent) contextualized-asent
        (declare (ignore mt))
        (when (atomic-sentence-with-pred-p asent predicate)
          (let ((arg1 (atomic-sentence-arg1 asent))
                (arg2 (atomic-sentence-arg2 asent)))
            (cond ((and (fort-p arg1) (variable-p arg2))
                   (setf lower arg1 variable arg2))
                  ((and (variable-p arg1) (fort-p arg2))
                   (setf upper arg2)))))))
    (values lower upper variable)))

(defun removal-genls-between-cost (contextualized-dnf-clause)
  (multiple-value-bind (lower upper) (clyc-sbhl-between-parts contextualized-dnf-clause #$genls)
    (if (and lower upper)
        (max 1 (1+ (- (genl-cardinality lower) (genl-cardinality upper))))
        1)))

(defun removal-genls-between-completeness ()
  :complete)

(defun clyc-sbhl-between-expand (contextualized-dnf-clause predicate candidates-fn test-fn support-module)
  (multiple-value-bind (lower upper variable)
      (clyc-sbhl-between-parts contextualized-dnf-clause predicate)
    (when (and lower upper variable)
      (dolist (candidate (funcall candidates-fn lower))
        (when (funcall test-fn candidate upper)
          (conjunctive-removal-callback
           (list (cons variable candidate))
           (mapcar (lambda (contextualized-asent)
                     (destructuring-bind (mt asent) contextualized-asent
                       (list (make-hl-support support-module
                                              (subst candidate variable asent)
                                              mt))))
                   (pos-lits contextualized-dnf-clause)))))))
  nil)

(defun removal-genls-between-expand (contextualized-dnf-clause)
  (clyc-sbhl-between-expand contextualized-dnf-clause #$genls #'all-genls #'genl? :genls))

(defun removal-sbhl-between-applicability (contextualized-dnf-clause predicate)
  (let ((subclause-specs nil))
    (multiple-value-bind (pos-pred-indices-var-arg1 pos-pred-indices-var-arg2)
        (find-pos-pred-indices-for-pred-between contextualized-dnf-clause predicate)
      (when (and pos-pred-indices-var-arg1
                 pos-pred-indices-var-arg2)
        (let ((var2-index (new-dictionary #'eq)))
          (dolist (pair pos-pred-indices-var-arg2)
            (destructuring-bind (index variable) pair
              (dictionary-push var2-index variable index)))
          (dolist (pair pos-pred-indices-var-arg1)
            (destructuring-bind (index variable) pair
              (let ((paired-indices (gethash variable var2-index)))
                (dolist (paired-index paired-indices)
                  (let ((subclause-spec (new-subclause-spec nil (list index paired-index))))
                    (push subclause-spec subclause-specs)))))))))
    (nreverse subclause-specs)))

(defun find-pos-pred-indices-for-pred-between (contextualized-dnf-clause predicate)
  (let ((pos-pred-indices-var-arg1 nil)
        (pos-pred-indices-var-arg2 nil)
        (index 0))
    (dolist (contextualized-asent (pos-lits contextualized-dnf-clause))
      (destructuring-bind (mt asent) contextualized-asent
        (declare (ignore mt))
        (when (atomic-sentence-with-pred-p asent predicate)
          (let ((arg1 (atomic-sentence-arg1 asent))
                (arg2 (atomic-sentence-arg2 asent)))
            (cond ((and (variable-p arg1)
                        (fort-p arg2))
                   (push (list index arg1) pos-pred-indices-var-arg1))
                  ((and (fort-p arg1)
                        (variable-p arg2))
                   (push (list index arg2) pos-pred-indices-var-arg2))))))
      (incf index))
    (setf pos-pred-indices-var-arg1 (nreverse pos-pred-indices-var-arg1))
    (setf pos-pred-indices-var-arg2 (nreverse pos-pred-indices-var-arg2))
    (values pos-pred-indices-var-arg1 pos-pred-indices-var-arg2)))

;; (defun removal-genls-between-categorize-asents (arg1 arg2) ...) -- active declareFunction, no body
;; (defun removal-genls-collection-subset-check-pos-expand (asent &optional sense) ...) -- active declareFunction, no body
;; (defun removal-genls-collection-subset-check-neg-expand (asent &optional sense) ...) -- active declareFunction, no body
;; (defun removal-genls-collection-subset-construct-query (asent) ...) -- active declareFunction, no body
;; (defun removal-genls-down-arg2-bound-cost (asent &optional sense) ...) -- active declareFunction, no body
;; (defun removal-genls-down-arg2-bound-completeness (asent) ...) -- active declareFunction, no body
;; (defun removal-genls-down-arg2-bound-expand (asent &optional sense) ...) -- active declareFunction, no body
;; (defun destructure-genls-down-asent (asent) ...) -- active declareFunction, no body

;; Setup phase (toplevel forms)

(toplevel
  (register-solely-specific-removal-module-predicate #$genls))

(toplevel
  (inference-removal-module-use-generic #$genls :removal-backchain-required-prune))

(toplevel
  (inference-preference-module :genls-x-y-pos
    (list :sense :pos
          :predicate #$genls
          :required-pattern (list #$genls :not-fully-bound :not-fully-bound)
          :preference-level :disallowed)))

(toplevel
  (inference-preference-module :all-specs-of-fort-pos
    (list :sense :pos
          :predicate #$genls
          :required-pattern (list #$genls :not-fully-bound :fort)
          :preference-level :dispreferred)))

(toplevel
  (inference-preference-module :all-specs-of-non-fort-pos
    (list :sense :pos
          :predicate #$genls
          :required-pattern (list #$genls :not-fully-bound
                                  (list :and :fully-bound (list :not :fort)))
          :preference-level :grossly-dispreferred)))

(toplevel
  (inference-preference-module :all-genls-pos
    (list :sense :pos
          :predicate #$genls
          :required-pattern (list #$genls :fully-bound :not-fully-bound)
          :preference-level :dispreferred)))

(toplevel
  (inference-removal-module :removal-superset
    (list :sense :pos
          :predicate #$genls
          :required-pattern (list #$genls :fort :fully-bound)
          :cost-expression '*default-superset-cost*
          :expand 'removal-superset-expand
          :documentation "(#$genls <fort> <fully-bound>)"
          :example "(#$genls #$Dog #$Animal)")))

(toplevel
  (inference-removal-module :removal-nat-genls
    (list :sense :pos
          :predicate #$genls
          :required-pattern (list #$genls (cons :fully-bound :fully-bound) :fully-bound)
          :cost-expression '*default-superset-cost*
          :expand 'removal-nat-genls-expand
          :documentation "(#$genls (<fully-bound> . <fully-bound>) <fully-bound>)
    via #$resultGenl and #$resultGenlArg"
          :example "(#$genls (#$JuvenileFn #$Cougar) #$Animal)")))

(toplevel
  (inference-removal-module :removal-all-genls
    (list :sense :pos
          :predicate #$genls
          :required-pattern (list #$genls :fort :not-fully-bound)
          :cost 'removal-all-genls-cost
          :expand 'removal-all-genls-expand
          :documentation "(#$genls <fort> <not fully-bound>)"
          :example "(#$genls #$Dog ?WHAT)")))

(toplevel
  (inference-removal-module :removal-nat-all-genls
    (list :sense :pos
          :predicate #$genls
          :required-pattern (list #$genls (cons :fully-bound :fully-bound) :not-fully-bound)
          :cost-expression '*default-nat-all-genls-cost*
          :expand 'removal-nat-all-genls-expand
          :documentation "(#$genls (<fully-bound> . <fully-bound>) <not fully-bound>)
    via #$resultGenl and #$resultGenlArg"
          :example "(#$genls (#$JuvenileFn #$Cougar) ?WHAT)")))

(toplevel
  (inference-removal-module :removal-all-specs
    (list :sense :pos
          :predicate #$genls
          :required-pattern (list #$genls :not-fully-bound :fort)
          :cost 'removal-all-specs-cost
          :completeness :grossly-incomplete
          :input-extract-pattern '(:template (#$genls :anything (:bind collection))
                                             (:value collection))
          :output-generate-pattern '(:call removal-all-specs-iterator :input)
          :output-construct-pattern (list #$genls :input '(:value collection))
          :support-module :genls
          :support-strength :default
          :documentation "(#$genls <not fully-bound> <fort>)"
          :example "(#$genls ?WHAT #$Animal)")))

(toplevel
  (inference-removal-module :removal-not-superset
    (list :sense :neg
          :predicate #$genls
          :required-pattern (list #$genls (list :or :fort (cons :fully-bound :fully-bound)) :fully-bound)
          :cost-expression '(fif *negation-by-failure* *default-superset-cost* *default-not-superset-cost*)
          :expand 'removal-not-superset-expand
          :documentation "(#$not (#$genls <fort> <fully-bound>))
    (#$not (#$genls (<fully-bound> . <fully-bound>) <fully-bound>))"
          :example "(#$not (#$genls #$Collection #$Individual))
    (#$not (#$genls (#$JuvenileFn #$Cougar) #$Individual))")))

(toplevel
  (inference-conjunctive-removal-module :removal-genls-between
    (list :every-predicates (list #$genls)
          :applicability 'removal-genls-between-applicability
          :cost 'removal-genls-between-cost
          :completeness-pattern '(:call removal-genls-between-completeness)
          :expand 'removal-genls-between-expand
          :documentation "(#$and (#$genls <fort1> <varN>)
           (#$genls <varN> <fort2>))"
          :example "(#$and (#$genls #$Dog ?COL)
           (#$genls ?COL #$Animal))")))

(toplevel
  (note-funcall-helper-function 'removal-genls-between-completeness))

(toplevel
  (inference-removal-module :removal-genls-collection-subset-fn-pos-check
    (list :sense :pos
          :predicate #$genls
          :required-pattern (list #$genls
                                  (list :nat (cons #$CollectionSubsetFn :fully-bound))
                                  (list :nat (cons #$CollectionSubsetFn :fully-bound)))
          :cost-expression '*expensive-hl-module-check-cost*
          :completeness :grossly-incomplete
          :expand 'removal-genls-collection-subset-check-pos-expand
          :documentation "(#$genls (#$CollectionSubsetFn . <fully-bound>) (#$CollectionSubsetFn . <fully-bound>))")))

(toplevel
  (inference-removal-module :removal-genls-collection-subset-fn-neg-check
    (list :sense :neg
          :predicate #$genls
          :required-pattern (list #$genls
                                  (list :nat (cons #$CollectionSubsetFn :fully-bound))
                                  (list :nat (cons #$CollectionSubsetFn :fully-bound)))
          :cost-expression '*expensive-hl-module-check-cost*
          :completeness :grossly-incomplete
          :expand 'removal-genls-collection-subset-check-neg-expand
          :documentation "(#$not (#$genls (#$CollectionSubsetFn . <fully-bound>) (#$CollectionSubsetFn . <fully-bound>)))")))

(toplevel
  (register-solely-specific-removal-module-predicate #$genlsDown))

(toplevel
  (inference-removal-module :removal-genls-down-arg2-bound
    (list :sense :pos
          :predicate #$genlsDown
          :required-pattern (list #$genlsDown :anything :fully-bound)
          :cost 'removal-genls-down-arg2-bound-cost
          :completeness-pattern '(:call removal-genls-down-arg2-bound-completeness :input)
          :expand 'removal-genls-down-arg2-bound-expand
          :documentation "(#$genlsDown <fully-bound> <fully-bound>)
(#$genlsDown <not-fully-bound> <fully-bound>)"
          :example "(#$genlsDown #$Dog #$Animal)
(#$genlsDown ?WHAT #$Dog)")))

(toplevel
  (note-funcall-helper-function 'removal-genls-down-arg2-bound-cost))
(toplevel
  (note-funcall-helper-function 'removal-genls-down-arg2-bound-completeness))
(toplevel
  (note-funcall-helper-function 'removal-genls-down-arg2-bound-expand))

(toplevel
  (inference-removal-module :removal-genls-down-arg2-unify
    (list :sense :pos
          :predicate #$genlsDown
          :required-pattern (list #$genlsDown :fully-bound :not-fully-bound)
          :cost-expression 1
          :completeness :complete
          :input-extract-pattern '(:template (#$genlsDown (:bind term) :anything)
                                             (:value term))
          :output-generate-pattern (list (list #$genlsDown :input :input))
          :support-module :reflexive
          :documentation "(#$genlsDown <fully-bound> <not-fully-bound>)"
          :example "(#$genlsDown #$Dog ?WHAT)")))

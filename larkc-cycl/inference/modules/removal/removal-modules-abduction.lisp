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

;; [Clyc] 2026-12-30: *removal-recursive-ask-depth* is defined in a file (or at a place) that loads
;; later; without this the LET below bound it as a lexical variable, so the
;; binding reached nothing outside its own form (notes/port-bugs.md).
(declaim (special *removal-recursive-ask-depth*))

(deflexical *abductive-removal-modules* '(:removal-abduction-pos-unify
                                          :removal-abduction-pos-check
                                          :removal-exclusive-abduction-pos)
  "[Cyc] The exhaustive list all abductive removal modules.")

(defglobal *abduction-term-isg* (new-integer-sequence-generator)
  "[Cyc] The id uniqueifer for abduced terms.")

(defparameter *abduce-subcollection-denoting-terms?* nil)

;; (defun abductive-removal-modules () ...) -- active declareFunction, no body
;; (defun abductive-removal-module? (module) ...) -- active declareFunction, no body
;; (defun abductive-modules-not-allowed-spec () ...) -- active declareFunction, no body
;; (defun abducing-completely-enumerable-instances? (asent mt) ...) -- active declareFunction, no body
;; (defun candidate-abductive-binding-sets (asent sense mt) ...) -- active declareFunction, no body
;; (defun abduced-collection-for-constraints (constraints problem-store mt) ...) -- active declareFunction, no body
;; (defun abduced-individual-for-constraints (constraints problem-store) ...) -- active declareFunction, no body
;; (defun abduced-term-for-constraints (constraints type problem-store mt) ...) -- active declareFunction, no body
;; (defun abduced-type-from-constraints (constraints) ...) -- active declareFunction, no body
;; (defun abductive-asent-var-arg-constraints (asent var) ...) -- active declareFunction, no body

(defun removal-abduction-required (asent sense)
  (removal-abduction-allowed? asent sense))

(defun removal-abduction-allowed? (asent &optional (sense :pos))
  (let ((problem-store (currently-active-problem-store))
        (mt *mt*))
    (declare (ignore mt))
    (and problem-store
         (problem-store-abduction-allowed? problem-store)
         ;; [Clyc] was (missing-larkc 33026). RECONSTRUCTED from the name
         ;; abduction-allowed-on-asent? declared in
         ;; inference-abduction-utilities.lisp.
         (abduction-allowed-on-asent? asent sense *mt*))))

(deflexical *default-abduction-cost* 0)

;; (defun removal-abduction-check-sentence (asent sense mt) ...) -- active declareFunction, no body

(defun removal-abduction-pos-required (asent &optional sense)
  (removal-abduction-required asent sense))

;;; [Clyc] NEW from here to the module declarations: the bodies were stripped.
;;; Written from the server's answers (steps-test.sh abdscen). With
;;; :abduction-allowed? t a literal that is not known may be assumed: a
;;; closed one is supported by (:abduction SENTENCE MT :TRUE-DEF), and an
;;; open one gets, for each variable,
;;; (#$AbducedTermFn (#$CycProblemStoreFn ID) TYPE N), TYPE being the
;;; argument's constraint. Not assumed: a literal of a
;;; #$NonAbduciblePredicate or an evaluatable predicate, one known false
;;; (true, for a negated one), one whose argument is of a collection disjoint
;;; with the argument's constraint; a variable in an argument with
;;; #$notAbducibleForArg, or whose type is a #$NonAbducibleCollection or a
;;; collection of collections.

(defun abduction-arg-types (predicate argnum asent mt)
  "The collections an abduced term in argument ARGNUM of ASENT belongs to."
  (if (and (eq predicate #$isa) (= argnum 1))
      (let ((collection (formula-arg asent 2)))
        (and (fort-p collection) (list collection)))
      (or (ignore-errors (min-argn-isa predicate argnum mt))
          (list #$Thing))))

(defun abduction-term-fits-arg? (v-term predicate argnum asent mt)
  "NIL when V-TERM is known not to belong in argument ARGNUM of ASENT."
  (let ((types (if (and (eq predicate #$isa) (= argnum 1))
                   (let ((collection (formula-arg asent 2)))
                     (and (fort-p collection) (list collection)))
                   (ignore-errors (min-argn-isa predicate argnum mt)))))
    (cond ((null types) t)
          ((fort-p v-term)
           (let ((isas (ignore-errors (min-isa v-term mt))))
             (notany (lambda (type)
                       (some (lambda (isa) (ignore-errors (collections-disjoint? isa type mt)))
                             isas))
                     types)))
          ((atom v-term)
           (every (lambda (type) (ignore-errors (quiet-has-type? v-term type mt))) types))
          (t t))))

(defun abduction-variable-type (variable asent mt)
  "The type of the term to abduce for VARIABLE in ASENT, or NIL when none may be."
  (let ((predicate (atomic-sentence-predicate asent))
        (result nil))
    (loop for arg in (formula-args asent)
          for argnum from 1
          when (eq arg variable)
            do (when (or (and (eq predicate #$isa) (= argnum 2))
                         ;; asked as a question of its own: one asked
                         ;; inside this inference would itself be abduced
                         (ignore-errors
                          (new-cyc-query (list #$notAbducibleForArg predicate argnum)
                                         mt '(:max-transformation-depth 0))))
                 (return-from abduction-variable-type nil))
               (let ((type (first (abduction-arg-types predicate argnum asent mt))))
                 (when (or (null type)
                           (ignore-errors (isa? type #$NonAbducibleCollection mt))
                           (ignore-errors (genl? type #$SetOrCollection mt)))
                   (return-from abduction-variable-type nil))
                 ;; [Clyc] 2026-12-30 (forms test qprops3): where the place
                 ;; takes anything the server abduces an individual
                 (when (eq type #$Thing) (setf type #$Individual))
                 (unless result (setf result type))))
    result))

(defun abduction-allowed-on-asent? (asent &optional (sense :pos) (mt *mt*))
  (let ((predicate (atomic-sentence-predicate asent)))
    (and (fort-p predicate)
         (not (ignore-errors (isa? predicate #$NonAbduciblePredicate mt)))
         (not (ignore-errors (inference-evaluatable-predicate? predicate)))
         (loop for arg in (formula-args asent)
               for argnum from 1
               always (or (variable-p arg)
                          (abduction-term-fits-arg? arg predicate argnum asent mt)))
         (or (not (fully-bound-p asent))
             (tree-find #$AbducedTermFn asent)
             (let ((*removal-recursive-ask-depth* (1+ *removal-recursive-ask-depth*)))
               (and (< *removal-recursive-ask-depth* 4)
                    (null (ignore-errors
                           (new-cyc-query (if (eq sense :pos) (list #$not asent) asent)
                                          mt '(:max-transformation-depth 0))))))))))

(defun make-abduction-support (sentence &optional (mt *mt*) (tv :true-def))
  (make-hl-support :abduction sentence mt tv))

(defun problem-store-next-abduced-term-id (problem-store)
  (declare (ignore problem-store))
  ;; [Clyc] the stepping function of the generator was stripped; the
  ;; server's ids start at 1 and run on from one problem store to the next
  (let ((isg *abduction-term-isg*))
    (bt:with-recursive-lock-held ((isg-lock isg))
      (incf (isg-current isg) (isg-delta isg)))))

(defun removal-abduction-pos-check-expand (asent &optional sense)
  (declare (ignore sense))
  (removal-add-node (make-abduction-support asent))
  nil)

;; [Clyc] 2026-12-28. On the server a literal with one variable is assumed
;; for the terms its sibling literals have found so far, as well as for one
;; new term, whether or not the siblings share its variable:
;; (#$and (u ?Z) (p ?X)), u with one fact (u b) and p with two, has for ?Z b
;; and a new term T, and for ?X b, T, a second new term and p's two facts.
;; So (#$and (p ?X) (u ?X)) is answered by T and by b. The literal worked
;; first has only its own; a term assumed for the question above a rule is
;; not taken by the rule's literals. Before, every literal got a new term
;; only, and a join of two assumed literals never met (steps-test.sh
;; abdscen). The siblings are read from the problem's split and join links.
(defparameter *clyc-abduction-reuses-terms?* t)

(defun clyc-abduction-sibling-terms (problem)
  "The closed terms bound by the proofs of the other literals of the conjunctions PROBLEM is a literal of, oldest first."
  (let ((result nil))
    (do-set (link (problem-dependent-links problem))
      (when (member (problem-link-type link) '(:split :join))
        (dolist (mapped (problem-link-supporting-mapped-problems link))
          (let ((sibling (mapped-problem-problem mapped)))
            (unless (eq sibling problem)
              (dolist (proof (problem-proofs-snapshot sibling))
                (dolist (binding (proof-bindings proof))
                  (let ((value (cdr binding)))
                    (when (and (or (fort-p value)
                                   (and (consp value) (eq (car value) #$AbducedTermFn)))
                               (not (member value result :test #'equal)))
                      (push value result))))))))))
    (sort result #'<
          :key (lambda (value)
                 ;; the assumed terms in the order they were made, after the others
                 (if (consp value) (or (ignore-errors (fourth value)) 0) -1)))))

(defun clyc-abduction-candidate-fits? (candidate type predicate argnum asent mt)
  (if (consp candidate)
      (equal (third candidate) type)
      (abduction-term-fits-arg? candidate predicate argnum asent mt)))

(defun removal-abduction-pos-unify-expand (asent &optional sense)
  (declare (ignore sense))
  (let* ((store (currently-active-problem-store))
         (variables (remove-duplicates (tree-gather asent #'variable-p)))
         (types (mapcar (lambda (variable) (abduction-variable-type variable asent *mt*))
                        variables)))
    (when (and variables (every #'identity types))
      ;; the terms the sibling literals have, for a literal with one variable
      (let ((tactic (currently-executing-tactic)))
        (when (and *clyc-abduction-reuses-terms?* tactic (null (cdr variables)))
          (let ((predicate (atomic-sentence-predicate asent))
                (argnum (position (first variables) (formula-args asent))))
            (dolist (candidate (ignore-errors (clyc-abduction-sibling-terms (tactic-problem tactic))))
              (when (and argnum
                         (clyc-abduction-candidate-fits? candidate (first types) predicate
                                                         (1+ argnum) asent *mt*))
                (let ((v-bindings (list (cons (first variables) candidate))))
                  (removal-add-node (make-abduction-support (subst-bindings v-bindings asent))
                                    v-bindings)))))))
      (let ((v-bindings
              (loop for variable in variables
                    for type in types
                    collect (cons variable
                                  (list #$AbducedTermFn
                                        (list #$CycProblemStoreFn (problem-store-suid store))
                                        type
                                        (problem-store-next-abduced-term-id store))))))
        (removal-add-node (make-abduction-support (subst-bindings v-bindings asent))
                          v-bindings))))
  nil)

(defun removal-abduction-exclusive? (asent &optional sense)
  (removal-abduction-allowed? asent (or sense :pos)))

(defun removal-exclusive-abduction-pos-expand (asent &optional sense)
  (if (fully-bound-p asent)
      (removal-abduction-pos-check-expand asent sense)
      (removal-abduction-pos-unify-expand asent sense)))

(defun removal-abduction-neg-required (asent &optional sense)
  (declare (ignore sense))
  (removal-abduction-allowed? asent :neg))

(defun removal-abduction-neg-check-expand (asent &optional sense)
  (declare (ignore sense))
  (removal-add-node (make-abduction-support (list #$not asent)))
  nil)

;; (defun removal-abduction-unify-sentence (asent sense bindings mt) ...) -- active declareFunction, no body

(toplevel
  (declare-defglobal '*abduction-term-isg*))

(toplevel
  (inference-removal-module :removal-abduction-pos-check
    (list :module-subtype :abduction
          :sense :pos
          :required-pattern '(:fort . :fully-bound)
          :required 'removal-abduction-pos-required
          :cost-expression '*default-abduction-cost*
          :completeness :grossly-incomplete
          :expand 'removal-abduction-pos-check-expand
          :documentation "(<fort> . <whatever>) where the asent is deemed abducible,
    and the problem store allows abduction"
          :example "(#$competitors #$GeorgeWBush #$BillClinton)")))

(toplevel
  (inference-removal-module :removal-abduction-pos-unify
    (list :module-subtype :abduction
          :sense :pos
          :required-pattern '(:and (:fort . :anything)
                                   (:not (:fort . :fully-bound)))
          :required 'removal-abduction-pos-required
          :cost-expression '*default-abduction-cost*
          :completeness :grossly-incomplete
          :expand 'removal-abduction-pos-unify-expand
          :documentation "(<fort> . <whatever>) where the asent is deemed abducible,
    and the problem store allows abduction"
          :example "(#$brothers #$GeorgeWBush ?BROTHER)")))

(toplevel
  (inference-removal-module :removal-exclusive-abduction-pos
    (list :module-subtype :abduction
          :sense :pos
          :required-pattern `(:and (:fort . :anything)
                                   (:tree-find ,#$AbducedTermFn))
          :exclusive 'removal-abduction-exclusive?
          :required 'removal-abduction-pos-required
          :cost-expression '*default-abduction-cost*
          :completeness :complete
          :expand 'removal-exclusive-abduction-pos-expand
          :documentation "apply only abduction on (<fort> . <whatever>) where the asent has an abduced term"
          :example "(#$brothers #$GeorgeWBush (#$AbducedTermFn (#$CycProblemStoreFn 1388) #$MaleAnimal 2))")))

(toplevel
  (inference-removal-module :removal-abduction-neg-check
    (list :module-subtype :abduction
          :sense :neg
          :required-pattern '(:fort . :fully-bound)
          :required 'removal-abduction-neg-required
          :cost-expression '*default-abduction-cost*
          :completeness :grossly-incomplete
          :expand 'removal-abduction-neg-check-expand
          :documentation "(#$not (<fort> . <fully-bound>)) where the asent is deemed abducible,
    and the problem store allows abduction"
          :example "(#$not (#$competitors #$GeorgeWBush #$BillClinton))")))

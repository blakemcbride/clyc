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

(defparameter *default-reflexive-both-cost* *hl-module-check-cost*)

(defparameter *default-reflexive-one-arg-cost* 1)

;; [Clyc] The body was stripped. RECONSTRUCTED from the module's documentation
;; ("by unification of <arg1> and <arg2>") and the one-argument function below.
;; [Clyc] NEW 2027-01-02 (forms test rule2cnt, reflq). The server gives no
;; reflexive answer for a constant or NART with #$minQuantValue,
;; #$maxQuantValue or #$sentenceImplies: (#$minQuantValue #$Zero #$Zero) is
;; not proved and (#$minQuantValue #$WesternEurope ?X) has no answer, while
;; (#$minQuantValue 3 ?X) gives 3. (All three are reflexive predicates with
;; a module of their own on the server.) Clyc's answer fed the quantity
;; rules with places and collections: (#$broaderTerm ?X #$WesternEurope)
;; with two rule steps made 103,236 problems where the server makes 13,729.
(defun clyc-reflexive-refused-predicate? (pred)
  (and (member pred (list #$minQuantValue #$maxQuantValue #$sentenceImplies)) t))

(defun clyc-reflexive-refused? (asent)
  (and (clyc-reflexive-refused-predicate? (atomic-sentence-predicate asent))
       (or (fort-p (atomic-sentence-arg1 asent))
           (fort-p (atomic-sentence-arg2 asent)))))

(defun removal-reflexive-both-expand (asent &optional sense)
  (declare (ignore sense))
  (let ((arg1 (atomic-sentence-arg1 asent))
        (arg2 (atomic-sentence-arg2 asent)))
    (cond ((clyc-reflexive-refused? asent) nil)
          ((equal arg1 arg2)
           (removal-add-node (make-hl-support :reflexive asent)))
          ;; [Clyc] or the two are the same thing by a #$rewriteOf fact: the
          ;; server gives (#$coExtensional #$List (#$ListOfTypeFn #$Thing)),
          ;; after that fact is removed, with a :reflexive and an :equality
          ;; support (steps test sampedit).
          ((ignore-errors (rewrite-equal? arg1 arg2))
           (removal-add-node (make-hl-support :reflexive asent)
                             nil
                             (list (make-hl-support :equality
                                                    (list #$equals arg1 arg2))))))))

(defun removal-reflexive-one-arg-expand (asent &optional sense)
  (declare (ignore sense))
  (let ((*at-admit-consistent-nauts?* nil))
    (let ((arg1 (atomic-sentence-arg1 asent))
          (arg2 (atomic-sentence-arg2 asent)))
      (multiple-value-bind (v-bindings justification)
          ;; [Clyc] Only when the given argument is a constant or NART: the
          ;; server answers (#$ableToAffect #$PlanetMars ?X) with
          ;; #$PlanetMars and gives nothing for (#$temporallySubsumes
          ;; (#$YearFn 2004) ?X) or (#$greaterThanOrEqualTo 3 ?X). Without
          ;; this the planner took the one answer for a join and stopped.
          ;; [Clyc] 2026-12-25: a new reflexive predicate does answer
          ;; (P 5 ?X) with 5 on the server (steps test refltype), so the
          ;; limit is kept only for predicates the server evaluates or has a
          ;; module of its own for, which the two examples above are.
          ;; [Clyc] 2027-01-01 (random date scenarios, probe of forty
          ;; questions): that limit is the server's at
          ;; :max-transformation-depth 0 only. At depth 1 it answers
          ;; (#$temporallySubsumes (#$YearFn 2004) ?X), and the same for
          ;; #$temporallyIntersects, #$cotemporal and
          ;; #$temporallyCooriginating in either place, with the date itself
          ;; and a :REFLEXIVE support; an evaluated predicate
          ;; ((#$greaterThanOrEqualTo 3 ?X)) gets nothing at any depth.
          (and (not (clyc-reflexive-refused? asent))
               (or (fort-p arg1) (fort-p arg2)
                   (let* ((pred (atomic-sentence-predicate asent))
                          (evaluated? (ignore-errors (inference-evaluatable-predicate? pred))))
                     (or (not (or evaluated?
                                  (member #$RemovalModuleSupportedPredicate-Specific
                                          (ignore-errors (pred-values-in-any-mt pred #$quotedIsa)))))
                         (and (not evaluated?)
                              (let* ((inference (ignore-errors (current-controlling-inference)))
                                     (depth (and inference
                                                 (ignore-errors (inference-max-transformation-depth inference)))))
                                (and inference
                                     (or (null depth) (and (integerp depth) (> depth 0)))))))))
               (term-unify arg1 arg2 t t))
        (when v-bindings
          (let ((formula (subst-bindings v-bindings asent)))
            (removal-add-node (make-hl-support :reflexive formula)
                              v-bindings
                              justification)))))))

;; [Clyc] The three functions below had no bodies. RECONSTRUCTED from the
;; module's documentation ("by iterating over the instances of the arg-types
;; of <reflexive predicate>") and the server's answers: (#$genlFunctions ?X ?Y)
;; gives each function paired with itself, and (#$ableToAffect ?X ?Y), whose
;; argument types have too many instances, gives nothing.
(defun best-reflexive-pred-arg-type (pred)
  "The argument type of PRED with the fewest instances, or NIL when it has none."
  (let ((best nil)
        (best-count nil))
    (dolist (type (append (ignore-errors (argn-isa pred 1))
                          (ignore-errors (argn-isa pred 2))))
      (when (fort-p type)
        (let ((count (instance-cardinality type)))
          (when (or (null best-count) (< count best-count))
            (setf best type
                  best-count count)))))
    best))

(defun removal-reflexive-map-cost (asent &optional sense)
  (declare (ignore sense))
  (let ((type (best-reflexive-pred-arg-type (atomic-sentence-predicate asent))))
    (if type
        (instance-cardinality type)
        most-positive-fixnum)))

(defun removal-reflexive-map-iterator (pred)
  "The terms PRED holds of reflexively: the instances of its smallest argument type."
  (let ((type (and (not (clyc-reflexive-refused-predicate? pred))
                   (best-reflexive-pred-arg-type pred))))
    (when type
      ;; constants and NARTs only, as on the server
      (remove-if-not #'fort-p (all-instances type)))))

(defun removal-reflexive-map-expand (asent &optional sense)
  (declare (ignore sense))
  (let ((pred (atomic-sentence-predicate asent))
        (args (list (atomic-sentence-arg1 asent) (atomic-sentence-arg2 asent))))
    (dolist (instance (removal-reflexive-map-iterator pred))
      (let ((v-bindings (term-unify args (list instance instance) t t)))
        (when v-bindings
          (removal-add-node (make-hl-support :reflexive (list pred instance instance))
                            v-bindings))))
    nil))

(defparameter *default-irreflexive-both-cost* *hl-module-check-cost*)

(defparameter *default-irreflexive-one-arg-cost* 1)

;; (defun removal-irreflexive-both-expand (asent &optional sense) ...) -- active declareFunction, no body

;; [Clyc] RECONSTRUCTED from the modules' documentation and the server:
;; (#$not (P A A)) is true for an irreflexive P, and (#$not (P A ?X)) has the
;; answer A (besides what rules give). The mapping module for two open
;; arguments is not written.
(defun removal-irreflexive-both-expand (asent &optional sense)
  (declare (ignore sense))
  (let ((arg1 (atomic-sentence-arg1 asent))
        (arg2 (atomic-sentence-arg2 asent)))
    ;; [Clyc] 2027-01-01 (random support scenarios): the support is
    ;; (:REFLEXIVE (#$not (P A A))) on the server; an :ISA support naming
    ;; #$IrreflexiveBinaryPredicate was written here, in all three modules.
    (when (equal arg1 arg2)
      (removal-add-node
       (make-hl-support :reflexive (list #$not asent)))))
  nil)

(defun removal-irreflexive-one-arg-completeness (asent)
  (declare (ignore asent))
  :incomplete)

(defun removal-irreflexive-one-arg-expand (asent &optional sense)
  (declare (ignore sense))
  (let ((arg1 (atomic-sentence-arg1 asent))
        (arg2 (atomic-sentence-arg2 asent)))
    (multiple-value-bind (v-bindings justification)
        (and (or (fort-p arg1) (fort-p arg2))
             (term-unify arg1 arg2 t t))
      (when v-bindings
        (removal-add-node
         (make-hl-support :reflexive (list #$not (subst-bindings v-bindings asent)))
         v-bindings
         justification))))
  nil)

;; [Clyc] RECONSTRUCTED 2027-01-01 (random type-checker scenarios lz23, lz26,
;; lz40) from the module's documentation ("by iterating over the instances of
;; the arg-types of <irreflexive predicate>") and the server:
;; (#$not (P ?X ?Y)) for an irreflexive or asymmetric P with an argument
;; type gives each instance of the type paired with itself. The module had
;; no functions and was passed over.
(defun removal-irreflexive-map-cost (asent &optional sense)
  (removal-reflexive-map-cost asent sense))

(defun removal-irreflexive-map-expand (asent &optional sense)
  (declare (ignore sense))
  (let ((pred (atomic-sentence-predicate asent))
        (args (list (atomic-sentence-arg1 asent) (atomic-sentence-arg2 asent))))
    (dolist (instance (removal-reflexive-map-iterator pred))
      (let ((v-bindings (term-unify args (list instance instance) t t)))
        (when v-bindings
          (removal-add-node (make-hl-support :reflexive (list #$not (list pred instance instance)))
                            v-bindings))))
    nil))

;; A reflexive use of an irreflexive predicate has no answers: the module
;; supplants the others and adds nothing.
(defun prune-reflexive-use-of-irreflexive-predicate-expand (asent &optional sense)
  (declare (ignore asent sense))
  nil)
;; (defun removal-irreflexive-one-arg-completeness (asent) ...) -- active declareFunction, no body
;; (defun removal-irreflexive-one-arg-expand (asent &optional sense) ...) -- active declareFunction, no body
;; (defun removal-irreflexive-map-cost (asent &optional sense) ...) -- active declareFunction, no body
;; (defun removal-irreflexive-map-completeness (asent) ...) -- active declareFunction, no body
;; (defun removal-irreflexive-map-iterator (asent) ...) -- active declareFunction, no body
;; (defun removal-irreflexive-map-support (asent result) ...) -- active declareFunction, no body

(defun prune-reflexive-use-of-irreflexive-predicate-required (asent &optional sense)
  (declare (ignore sense))
  (and (eq (atomic-sentence-arg1 asent)
           (atomic-sentence-arg2 asent))
       (irreflexive-predicate? (atomic-sentence-predicate asent))))

;; (defun prune-reflexive-use-of-irreflexive-predicate-expand (asent &optional sense) ...) -- active declareFunction, no body

(toplevel
  (inference-removal-module :removal-reflexive-both
    (list :sense :pos
          :arity 2
          :required-pattern '(:and ((:test non-hl-predicate-p) :fully-bound :fully-bound)
                                   ((:test inference-reflexive-predicate?) . :anything))
          :cost-expression '*default-reflexive-both-cost*
          :completeness :incomplete
          :expand 'removal-reflexive-both-expand
          :documentation "(<reflexive predicate> <fully-bound> <fully-bound>)
    by unification of <arg1> and <arg2>"
          :example "(#$notFarFrom #$Italy #$Italy)
in
 #$WorldGeographyMt
via
 (#$isa #$notFarFrom #$ReflexiveBinaryPredicate)

(#$geographicalSubRegions (#$SchemaObjectFn #$Nima-Gns-LS -4463449) (#$SchemaObjectFn #$Nima-Gns-LS -4463449))
in
 (#$ContentMtFn #$Nima-KS)
via
 (#$isa (#$geographicalSubRegions #$ReflexiveBinaryPredicate))
")))

(toplevel
  (inference-removal-module :removal-reflexive-one-arg
    (list :sense :pos
          :arity 2
          :required-pattern '(:and ((:test non-hl-predicate-p) :anything :anything)
                                   (:or (:anything :fully-bound :not-fully-bound)
                                        (:anything :not-fully-bound :fully-bound))
                                   ((:test inference-reflexive-predicate?) . :anything))
          :cost-expression '*default-reflexive-one-arg-cost*
          :completeness :grossly-incomplete
          :expand 'removal-reflexive-one-arg-expand
          :documentation "(<reflexive predicate> <fully-bound> <not-fully-bound>) and
    (<reflexive predicate> <not-fully-bound> <fully-bound>)
by unification of <not-fully-bound> and <fully-bound>
"
          :example "(#$notFarFrom #$Italy ?WHERE)
in
 #$WorldGeographyMt
via
 (#$isa #$notFarFrom #$ReflexiveBinaryPredicate)

(#$geographicalSubRegions (#$SchemaObjectFn #$Nima-Gns-LS -4463449) ?WHERE)
in
 (#$ContentMtFn #$Nima-KS)
via
 (#$isa #$geographicalSubRegions #$ReflexiveBinaryPredicate)")))

(toplevel
  (inference-removal-module :removal-reflexive-map
    (list :sense :pos
          :arity 2
          :required-pattern '(:and ((:test non-hl-predicate-p) :not-fully-bound :not-fully-bound)
                                   ((:test inference-reflexive-predicate?) . :anything))
          :cost 'removal-reflexive-map-cost
          :completeness :grossly-incomplete
          ;; [Clyc] The original gave input, output-generate and
          ;; output-decode patterns around REMOVAL-REFLEXIVE-MAP-ITERATOR; a
          ;; plain expand function does the same.
          :expand 'removal-reflexive-map-expand
          :documentation "(<reflexive predicate> <not-fully-bound> <not-fully-bound>)
by iterating over the instances of the arg-types of <reflexive predicate>"
          :example "(#$subCultures ?X ?Y)")))

(toplevel
  (inference-removal-module :removal-irreflexive-both
    (list :sense :neg
          :arity 2
          ;; [Clyc] was (:test non-hl-predicate-p) for the predicate. The
          ;; server answers (#$not (#$conceptuallyRelated X X)) and the like
          ;; for the HL predicates too.
          :required-pattern '(:and (:fort :fully-bound :fully-bound)
                                   ((:test inference-irreflexive-predicate?) . :anything))
          :cost-expression '*default-irreflexive-both-cost*
          :completeness :incomplete
          :expand 'removal-irreflexive-both-expand
          :documentation "(#$not (<irreflexive predicate> <fully-bound> <fully-bound>))
by unification of <arg1> and <arg2>"
          :example "(#$not (#$farFrom #$Italy #$Italy))
in
 #$WorldGeographyMt
via
 (#$isa #$farFrom #$IrreflexiveBinaryPredicate)

(#$not (#$farFrom (#$SchemaObjectFn #$Nima-Gns-LS -4463449) (#$SchemaObjectFn #$Nima-Gns-LS -4463449)))
in
 (#$ContentMtFn #$Nima-KS)
via
 (#$isa #$farFrom #$IrreflexiveBinaryPredicate)")))

(toplevel
  (inference-removal-module :removal-irreflexive-one-arg
    (list :sense :neg
          :arity 2
          :required-pattern '(:and ((:test non-hl-predicate-p) :anything :anything)
                                   (:or (:anything :fully-bound :not-fully-bound)
                                        (:anything :not-fully-bound :fully-bound))
                                   ((:test inference-irreflexive-predicate?) . :anything))
          :cost-expression '*default-irreflexive-one-arg-cost*
          :completeness-pattern '(:call removal-irreflexive-one-arg-completeness :input)
          :expand 'removal-irreflexive-one-arg-expand
          :documentation "(#$not (<irreflexive predicate> <fully-bound> <not-fully-bound>)) and
    (#$not (<irreflexive predicate> <not-fully-bound> <fully-bound>))
by unification of <not-fully-bound> and <fully-bound>
"
          :example "(#$not (#$farFrom ?WHERE #$Italy))
in
 #$WorldGeographyMt
via
 (#$isa #$farFrom #$IrreflexiveBinaryPredicate)

(#$not (#$farFrom ?WHERE (#$SchemaObjectFn #$Nima-Gns-LS -4463449)))
in
 (#$ContentMtFn #$Nima-KS)
via
 (#$isa #$farFrom #$IrreflexiveBinaryPredicate)")))

(toplevel
  (inference-removal-module :removal-irreflexive-map
    (list :sense :neg
          :arity 2
          :required-pattern '(:and ((:test non-hl-predicate-p) :not-fully-bound :not-fully-bound)
                                   ((:test inference-irreflexive-predicate?) . :anything))
          :cost 'removal-irreflexive-map-cost
          :completeness :grossly-incomplete
          ;; [Clyc] The original gave input, output-generate and
          ;; output-decode patterns around REMOVAL-IRREFLEXIVE-MAP-ITERATOR
          ;; and a support function, none with a body; a plain expand
          ;; function does the same, as for :removal-reflexive-map.
          :expand 'removal-irreflexive-map-expand
          :documentation "(#$not (<irreflexive predicate> <not-fully-bound> <not-fully-bound>))
by iterating over the instances of the arg-types of <irreflexive predicate>")))

(toplevel
  (inference-removal-module :prune-reflexive-use-of-irreflexive-predicate
    (list :sense :pos
          :arity 2
          :required-pattern '(:and ((:test non-hl-predicate-p) . :anything)
                                   ((:test inference-irreflexive-predicate?) . :anything))
          :required 'prune-reflexive-use-of-irreflexive-predicate-required
          :completeness :complete
          :cost-expression 0
          :expand 'prune-reflexive-use-of-irreflexive-predicate-expand
          :documentation "(<irreflexive-predicate> <anything> <anything>) pruned when <arg1> and <arg2> are equal."
          :example "(#$sisters ?var0 ?var0)")))

(toplevel
  (note-funcall-helper-function 'prune-reflexive-use-of-irreflexive-predicate-required))

(toplevel
  (note-funcall-helper-function 'prune-reflexive-use-of-irreflexive-predicate-expand))

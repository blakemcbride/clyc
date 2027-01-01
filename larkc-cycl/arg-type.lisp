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

;; Init phase — variables that are referenced by function bodies must be declared first

(defparameter *relation-arg-ok-argnum* nil
  "[Cyc] Dynamic variable to work around the lack of 'ignore-this' arguments to cached functions.")
(deflexical *cached-relation-arg-ok?-caching-state* nil)
(deflexical *cached-format-ok?-caching-state* nil)
(defconstant *dtp-arg-constraint* 'arg-constraint)
(defparameter *arg-constraint-struct-printing-verbose?* nil)
(deflexical *sorted-arg-constraint-predicates-caching-state* nil)

;; Declare phase — ordered per declare_arg_type_file()

(defun formula-args-ok-wrt-type? (formula &optional mt)
  ;; [Clyc] The branch for a literal that names a microtheory was stripped
  ;; (23217), so no rule with (#$ist MT <sentence>) in it could be asserted.
  ;; RECONSTRUCTED: the inner sentence of an #$ist with a closed microtheory
  ;; is checked there; any other such literal is checked as it stands.
  (if (and (mt-designating-literal? formula)
           (eq (formula-arg0 formula) #$ist)
           (= 2 (length (formula-args formula)))
           (hlmt-p (formula-arg1 formula))
           (fully-bound-p (formula-arg1 formula))
           (el-formula-p (formula-arg2 formula)))
      (formula-args-ok-wrt-type? (formula-arg2 formula) (formula-arg1 formula))
      (formula-args-ok-wrt-type-int? formula mt)))

;; (defun why-not-formula-args-ok-wrt-type? (formula &optional mt) ...) -- no body, active declareFunction
;; (defun mt-literal-args-ok-wrt-type? (formula mt) ...) -- no body, active declareFunction

(defun seqvars-inhibited-by-relation-expression (relation)
  "[Cyc] Returns the variables that are not allowed to occur as sequence variables within RELATION."
  (if (and (scoping-relation-expression? relation)
           (not (eq #$forAll (formula-operator relation)))
           (not (eq #$thereExists (formula-operator relation))))
      (scoped-vars relation)
      nil))

(defun new-inhibited-seqvars (relation)
  "[Cyc] Updates the dynamic variable stack of variables that are currently not allowed to appear as sequence variables."
  (append *variables-that-cannot-be-sequence-variables*
          (seqvars-inhibited-by-relation-expression relation)))

;; (defun at-considering-atomic-sentence-p () ...) -- no body, active declareFunction

(defun formula-args-ok-wrt-type-int? (formula &optional mt)
  (let ((args (formula-args formula))
        (seqvar (sequence-var formula))
        (ok? t)
        (done? nil))
    (let ((*fag-search-limit* *at-gaf-search-limit*)
          (*at-argnum* 0))
      (let ((ground? (null (sentence-free-variables formula))))
        (let* ((*at-check-arg-format?* (and *at-check-arg-format?*
                                            (not (or *appraising-disjunct?*
                                                     *within-function?*
                                                     *within-predicate?*
                                                     (within-negation?)))
                                            ground?))
               (*at-check-relator-constraints?* (and *at-check-relator-constraints?*
                                                     (not (or *appraising-disjunct?*
                                                              *within-function?*
                                                              *within-predicate?*
                                                              (within-negation?)))
                                                     ground?))
               (*at-formula* formula)
               (*at-reln* (reify-when-closed-naut (formula-arg0 formula)))
               (*variables-that-cannot-be-sequence-variables* (new-inhibited-seqvars formula)))
          (when (member? seqvar *variables-that-cannot-be-sequence-variables*)
            (missing-larkc 8022) ;; likely reports inhibited-sequence-variable violation
            (setf ok? nil))
          (when (fort-p *at-reln*)
            (setf ok? (and (defining-mts-ok? *at-reln* mt)
                           (relator-constraints-ok? formula)
                           ok?))
            (setf done? (at-finished? (not ok?)))
            (let ((*distributing-meta-knowledge?* (distributing-meta-pred? *at-reln*)))
              (when (not done?)
                (dolist (arg args)
                  (when done? (return))
                  (incf *at-argnum*)
                  (let* ((*within-negation?* (at-within-negation? *at-reln* *at-argnum*))
                         (*within-function?* (at-within-function? *at-reln*))
                         (*within-predicate?* (at-within-predicate? *at-reln*))
                         (*within-disjunction?* (at-within-disjunct? formula *at-argnum*))
                         (*check-arity?* (check-arity? *at-reln* *at-argnum*))
                         (*at-check-arg-types?* (at-check-arg-types? *at-reln* *at-argnum* mt))
                         (*at-check-defining-mts?* (at-check-defining-mts? formula *at-argnum*))
                         (*appraising-disjunct?* (appraising-disjunct? formula mt))
                         (*within-decontextualized?* (at-within-decontextualized? formula)))
                    (setf ok? (and (relation-arg-ok? *at-reln* arg *at-argnum*
                                                     (arg-type-mt *at-reln* args *at-argnum* mt))
                                   ok?)))
                  (setf done? (at-finished? (not ok?)))))))
          ok?)))))

(defun relation-arg-ok? (relation arg argnum &optional mt)
  (if (and (within-wff?)
           (logical-connective-p relation))
      t
      (let ((ok? nil))
        (let* ((*permit-keyword-variables?* (or *permit-keyword-variables?*
                                                (arg-permits-keyword-variables? relation argnum mt)))
               (*permit-generic-arg-variables?* (or *permit-generic-arg-variables?*
                                                    (arg-permits-generic-arg-variables? relation argnum mt))))
          (when (variable-wrt-arg-type? arg)
            (setf ok? (variable-arg-ok? relation arg argnum mt)))
          (when (not ok?)
            (setf ok? (relation-arg-ok-int? relation arg argnum mt))))
        ok?)))

;; (defun clear-cached-relation-arg-ok? () ...) -- no body, active declareFunction
;; (defun remove-cached-relation-arg-ok? (v1 v2 v3 v4 v5 v6) ...) -- no body, active declareFunction
;; (defun cached-relation-arg-ok?-internal (v1 v2 v3 v4 v5 v6) ...) -- no body, active declareFunction
;; (defun cached-relation-arg-ok? (v1 v2 v3 v4 v5 v6) ...) -- no body, active declareFunction

(defun relation-arg-ok-int? (relation arg argnum &optional mt)
  (let ((ok? nil))
    (let ((*at-reln* relation)
          (*at-arg* arg)
          (*at-argnum* argnum))
      (setf ok? (defining-mts-ok? arg mt))
      (cond
        ((at-finished? (not ok?)))
        ((tou-wrt-arg-type? arg)
         (setf ok? (and t ; [Clyc] was (missing-larkc 23239), likely tou-arg-ok?; see NAUT-ARG-OK?
                        ok?)))
        ((weak-fort-wrt-arg-type? arg)
         (setf ok? (and (weak-fort-arg-ok? relation arg argnum mt)
                        ok?)))
        ((nat-function-wrt-arg-type? arg)
         (setf ok? (and t ; [Clyc] was (missing-larkc 23219), likely nat-function-arg-ok?
                        ok?)))
        ((nat-argument-wrt-arg-type? arg)
         (setf ok? (and t ; [Clyc] was (missing-larkc 23218), likely nat-argument-arg-ok?
                        ok?)))
        ((naut-wrt-arg-type? arg mt)
         (setf ok? (and (naut-arg-ok? relation arg argnum mt) ; [Clyc] was (missing-larkc 23220)
                        ok?)))
        ((strong-fort-wrt-arg-type? arg)
         (setf ok? (and (strong-fort-arg-ok? relation arg argnum mt)
                        ok?)))
        (t
         (setf ok? (and (opaque-arg-ok? relation arg argnum mt)
                        ok?)))))
    ok?))

(defun at-within-negation? (formula-arg0 arg)
  (if (or (eq formula-arg0 #$not)
          (and (implication-op? formula-arg0)
               (eql arg 1)))
      (not (within-negation?))
      (within-negation?)))

(defun at-within-predicate? (formula-arg0)
  (or *within-predicate?*
      (predicate-spec? formula-arg0)))

(defun at-within-function? (&optional formula-arg0)
  (or *within-function?*
      (functor? formula-arg0)))

(defun at-check-arg-types? (&optional relation argnum mt)
  "[Cyc] Return booleanp; t iff arg-type analysis should in fact impose type checks on args of nats."
  (and *at-check-arg-types?*
       (or (not (expression-arg? relation argnum mt))
           (assertable-formula-arg? relation argnum mt))))

(defun at-check-defining-mts? (formula argnum)
  "[Cyc] Return booleanp; t iff defining-mt should be applied to arg ARGNUM of relation RELATION."
  (when (and *at-possibly-check-defining-mts?*
             (missing-larkc 32208)) ;; likely checks if defining-mt checking is applicable
    (let ((relation (formula-arg0 formula)))
      (cond
        ((not (fort-p relation)) t)
        ((quoted-argument? relation argnum) nil)
        (t t)))))

(defun appraising-disjunct? (formula &optional mt)
  (when *relax-arg-constraints-for-disjunctions?*
    (when (not (reifiable-function-term? formula mt))
      (or *appraising-disjunct?*
          (within-disjunction?)))))

(defun at-within-disjunct? (formula argnum)
  (or (within-disjunction?)
      (and (formula-arity>= formula 2)
           (if (within-negation?)
               (or (el-conjunction-p formula)
                   (and (el-implication-p formula)
                        (eql argnum 1)))
               (or (el-disjunction-p formula)
                   (el-implication-p formula)
                   (holds-in-lit? formula)
                   (el-exception-p formula))))))

;; (defun appraising-disjunct-cnf? (cnf) ...) -- no body, active declareFunction

(defun at-within-decontextualized? (formula)
  (or *within-decontextualized?*
      (decontextualized-literal? formula)))

(defun variable-arg-ok? (relation arg argnum &optional mt)
  "[Cyc] Returns t iff ARG satisfies arg-types as a variable.
Variables are assumed to satisfy each local arg-type.
Nats that reference variables are considered variables
wrt (i.e., are assumed to satisfy) applicable arg-types
but each of their args must be ok."
  (cond
    ((eql relation #$termOfUnit)
     ;; [Clyc] was (missing-larkc 23240), the test for an argument of
     ;; #$termOfUnit. RECONSTRUCTED as accepting it, like TOU-ARG-OK?.
     t)
    ((and (first-order-naut? arg)
          (not (unreified-skolem-term? arg)))
     ;; [Clyc] was (missing-larkc 23221), which per the docstring checked the
     ;; arguments of the function term. ASSUMPTION: accepted as it is; a rule
     ;; with a function term that has a variable in it could not be asserted.
     ;; [Clyc] 2026-12-29 (forms test openwff): but not when a type its
     ;; function gives it is disjoint with a type the place requires. On
     ;; the server (#$isa ?A (#$PlusFn ?A 0)), (#$genls (#$PlusFn ?A 0)
     ;; #$Dog) and (#$resultGenlArg (#$CycLQueryOutputBindingsForVarFn ?V) 2)
     ;; are not well formed, while (#$isa (#$PlusFn ?A 0) #$Dog) and
     ;; (#$isa ?A (#$JuvenileFn ?B)) are.
     (clyc-open-naut-result-types-ok? relation arg argnum mt))
    (t t)))

(defun clyc-open-naut-result-types-ok? (relation arg argnum mt)
  (let ((functor (and (consp arg) (car arg))))
    (or (not (fort-p functor))
        (let ((types (remove-if-not #'fort-p (ignore-errors (naut-all-isa arg mt)))))
          (or (null types)
              (let ((*ignoring-sdc?* t))
                (every (lambda (constraint)
                         (or (not (fort-p constraint))
                             (eq constraint #$Thing)
                             (member constraint types)
                             (notany (lambda (type)
                                       (ignore-errors (disjoint-with? type constraint mt)))
                                     types)))
                       (ignore-errors (clyc-argn-isa-with-inherited relation argnum mt)))))))))

(defun weak-fort-arg-ok? (relation arg argnum &optional mt)
  (weak-fort-types-ok? relation arg argnum mt))

;; [Clyc] declared with no body. RECONSTRUCTED in the lenient way the checker
;; works for other arguments: a function term that is not reified is refused
;; only when a type its function gives it is disjoint with a type the
;; argument place requires. The three related tests (for the arguments of
;; #$termOfUnit, #$natFunction and #$natArgument) accept anything.
;; ASSUMPTION for all four; without them no fact with a #$TheSet, a
;; #$SubLQuoteFn or another unreified function term as an argument could be
;; asserted.
;; [Clyc] Refitted to the server (steps-test.sh typefam, typefam3 and the
;; assert sweep). A function term that is not reified is acceptable when
;; its own arguments are (NAUT-ARGS-ACCEPTABLE?) and, for each type the
;; place requires other than #$Thing, its function's result types include
;; the type, or a defn of the type admits the term, or the term has result
;; types, none of them disjoint with the type, and the type is not one
;; decided by a defn. So (P a (#$PlusFn 1 2)) is refused where P wants an
;; #$Integer and a list where a string is wanted; (P a (F b)) is refused
;; when F has no result type, or b is in a collection disjoint with the
;; argument type of F; (#$partitionedInto #$Dog (#$TheSet #$Dog)) is
;; accepted.
;; [Clyc] NEW 2026-12-29 (forms test qtype: a new predicate for each of the 88
;; collections the KB uses as a quoted argument type, asked with ten kinds of
;; term). A function term that is not reified was never held to the quoted
;; types of its place: (P (#$TheList 1 2)) passed where P wants a
;; #$SubLString, a #$CycLVariable or a #$CycLSentence, and the server refuses
;; it for 37 of the 88. The term is judged as the expression it is, by the
;; collection's deciding functions; where no definition decides (none, or
;; only a sufficient one) it is left open, as for a constant
;; (CONSTANT-QUOTED-TYPE-LENIENT?).
;; [Clyc] NEW 2026-12-29 (forms test qtype, countforms test fwdrule1 rule
;; 142). Each quoted type of a place is judged by itself. A collection with
;; no deciding definition of its own leaves the term open, unless one of its
;; genls has a quoted definition that refuses the term: the server refuses a
;; constant for #$SubLVariable (a spec of #$SubLSymbol) and
;; #$CycLSetExpression (of #$CycLClosedNonAtomicTerm), and a list for
;; #$ConceptNetPredicate (of #$CycLConstant), and takes a predicate for
;; #$HLPrototypicalTerm (whose genls up to #$CycLTerm all admit it) beside
;; #$CycLIndexedTerm in the same place. One type with a definition used to
;; make every type of the place strict.
(defun clyc-defn-assertion-function (defn)
  (let ((fn (cond ((symbolp defn) defn)
                  ((assertion-p defn)
                   (ignore-errors (second (third (assertion-formula defn))))))))
    (and fn (symbolp fn) (fboundp fn) fn)))

(defun clyc-quoted-type-open-for? (col arg mt)
  "[Clyc] COL has no deciding definition, and no genl's quoted definition refuses ARG."
  (and (not (or (ignore-errors (iff-defn col t))
                (ignore-errors (nec-defns col t))
                (ignore-errors (iff-defn col nil))
                (ignore-errors (nec-defns col nil))))
       (every (lambda (genl)
                (or (not (fort-p genl))
                    (eq genl col)
                    (every (lambda (defn)
                             (let ((fn (clyc-defn-assertion-function defn)))
                               (or (null fn)
                                   (multiple-value-bind (value err)
                                       (ignore-errors (funcall fn arg))
                                     (or value (and err t))))))
                           (append (let ((iff (ignore-errors (iff-defn genl t))))
                                     (and iff (list iff)))
                                   (ignore-errors (nec-defns genl t))))))
              (ignore-errors (all-genls col mt)))))

(defun clyc-naut-quoted-types-ok? (relation arg argnum mt)
  (every (lambda (col)
           (or (not (fort-p col))
               (ignore-errors (quoted-has-type? arg col mt))
               (clyc-quoted-type-open-for? col arg mt)))
         (ignore-errors (argn-quoted-isa relation argnum mt))))

;; [Clyc] 2026-12-29 (forms tests openwff, openwff2): EVERY over the
;; constraints of an argument place, and, when violations are being noted, a
;; note for each one a function term fails, in the server's shape
;; (:MAL-ARG-WRT-ARG-NOT-ISA-DISJOINT term relation argnum collection mt ...).
;; WHY-NOT-WFF gave nothing for (#$isa #$Dog (#$PlusFn 1 0)).
(defun clyc-every-constraint-noting (relation arg argnum mt test constraints)
  (if (not *noting-at-violations?*)
      (every test constraints)
      (let ((failed (remove-if test constraints)))
        (dolist (col failed)
          (ignore-errors
           (note-at-violations (clyc-naut-disjoint-notes relation arg argnum col (or mt *mt*)))))
        (null failed))))

(defun clyc-naut-disjoint-notes (relation arg argnum col mt)
  "[Clyc] One note for each stored constraint that names COL for the place,
the relation's own first and then those of its genl predicates."
  (let ((pred (ignore-errors (arg-isa-pred argnum)))
        (notes nil))
    (when (and pred (fort-p relation))
      (dolist (rel (cons relation
                         (and (ignore-errors (predicate? relation))
                              (remove relation (ignore-errors (all-genl-predicates relation mt))))))
        (let ((gaf (ignore-errors (find-gaf-any-mt (list pred rel col)))))
          (when gaf
            (push (list* :mal-arg-wrt-arg-not-isa-disjoint arg relation argnum col mt
                         (append (list (list :at-constraint-gaf gaf))
                                 (unless (eq rel relation)
                                   (list (list :via-genl-pred rel)))
                                 (ignore-errors (wff-violation-verbose-data))))
                  notes)))))
    (or (nreverse notes)
        (list (list* :mal-arg-wrt-arg-not-isa-disjoint arg relation argnum col mt
                     (ignore-errors (wff-violation-verbose-data)))))))

(defun naut-arg-ok? (relation arg argnum mt)
  ;; [Clyc] 2027-01-01 (steps test fnres): a reified term that was given no
  ;; result types (its arguments do not meet its function's argument types)
  ;; is held to nothing beyond what is stored of it, as on the server.
  (let ((nart (and (consp arg) (ignore-errors (find-nart arg)))))
    (when (and nart (not (clyc-nart-has-result-types? nart)))
      (let ((types (ignore-errors (all-isa nart mt))))
        (return-from naut-arg-ok?
          (every (lambda (constraint)
                   (or (not (fort-p constraint))
                       (member constraint types)
                       (notany (lambda (type)
                                 (and (fort-p type)
                                      (ignore-errors (disjoint-with? type constraint mt))))
                               types)))
                 (clyc-argn-isa-with-inherited relation argnum mt))))))
  (and (naut-args-acceptable? arg mt)
       (or (not *at-check-arg-quoted-isa?*)
           (clyc-naut-quoted-types-ok? relation arg argnum mt))
       ;; Sibling disjointness is not held against the result types: the
       ;; server takes (#$Kilogram 5) where a #$Distance is wanted (#$Mass
       ;; and #$Distance are disjoint only as siblings), while for a
       ;; constant it does count (sdcfam).
       (let ((*ignoring-sdc?* t))
       ;; A functor that is itself a reified function term, as the unit
       ;; (#$Centi #$Meter) in ((#$Centi #$Meter) 250), gives its result
       ;; types through its NART (numscen).
       (let ((types (ignore-errors
                     (naut-all-isa (let ((functor-nart (and (consp arg)
                                                            (consp (car arg))
                                                            (ignore-errors (find-nart (car arg))))))
                                     (if functor-nart
                                         (cons functor-nart (cdr arg))
                                         arg))
                                   mt))))
         (clyc-every-constraint-noting relation arg argnum mt
                (lambda (constraint)
                  (or (not (fort-p constraint))
                      (eq constraint #$Thing)
                      (member constraint types)
                      (ignore-errors (defns-admit? constraint arg))
                      ;; [Clyc] 2026-12-26: also when the check is strict.
                      ;; The server admits (#$Unity 0 23) as the second
                      ;; argument of #$integerRange (#$IntegerExtent, which
                      ;; the term is not known to be and is not disjoint
                      ;; from) in #$admittedArgument and in a forward
                      ;; conclusion, and refuses (#$Meter 3) there (steps
                      ;; test samprule). This was for the lenient check only.
                      (and types
                           (not (ignore-errors (iff-defn constraint nil)))
                           (notany (lambda (type)
                                     (and (fort-p type)
                                          (ignore-errors (disjoint-with? type constraint mt))))
                                   types))))
                (clyc-argn-isa-with-inherited relation argnum mt))))))

;; [Clyc] 2026-12-29 (forms tests wffbin1-3): a function term was held only
;; to the types the relation itself gives the place, a constant also to those
;; of the relation's genl predicates. The server holds both to both:
;; (#$birthChild B (#$YearFn 2001)) is refused in #$BaseKB, a year being
;; disjoint with #$PartiallyTangible, the type of the place in
;; #$primaryObjectMoving (:VIA-GENL-PRED).
(defun clyc-argn-isa-with-inherited (relation argnum mt)
  (let ((result (copy-list (ignore-errors (argn-isa relation argnum mt)))))
    (when (and (fort-p relation) (ignore-errors (predicate? relation)))
      (dolist (genl-pred (ignore-errors (all-genl-predicates relation mt)))
        (unless (eq genl-pred relation)
          (dolist (col (ignore-errors (argn-isa genl-pred argnum mt)))
            (pushnew col result))))
      (when (member argnum '(1 2))
        (dolist (inverse (ignore-errors (all-genl-inverses relation mt)))
          (when (eql 2 (ignore-errors (arity inverse)))
            (dolist (col (ignore-errors (argn-isa inverse (- 3 argnum) mt)))
              (pushnew col result))))))
    result))

(defun clyc-argn-genl-with-inherited (relation argnum mt)
  (let ((result (copy-list (ignore-errors (argn-genl relation argnum mt)))))
    (when (and (fort-p relation) (ignore-errors (predicate? relation)))
      (dolist (genl-pred (ignore-errors (all-genl-predicates relation mt)))
        (unless (eq genl-pred relation)
          (dolist (col (ignore-errors (argn-genl genl-pred argnum mt)))
            (pushnew col result))))
      (when (member argnum '(1 2))
        (dolist (inverse (ignore-errors (all-genl-inverses relation mt)))
          (when (eql 2 (ignore-errors (arity inverse)))
            (dolist (col (ignore-errors (argn-genl inverse (- 3 argnum) mt)))
              (pushnew col result))))))
    result))

(defun fort-provably-not-isa? (fort col mt)
  "[Clyc] FORT is in a collection disjoint with COL."
  (and (fort-p col)
       (not (eq col #$Thing))
       (not (ignore-errors (isa? fort col mt)))
       (let ((*ignoring-sdc?* (not *at-check-not-sdc?*)))
         (some (lambda (type)
                 (and (fort-p type)
                      (ignore-errors (disjoint-with? type col mt))))
               (ignore-errors (min-isa fort mt))))))

;; [Clyc] 2026-12-29 (forms test wffdefn). Of the 155 functions the KB names
;; in #$defnIff, #$defnSufficient, #$defnNecessary and their quoted forms, the
;; OpenCyc 4.0 server lacks these seven, which Clyc has. For a number or a
;; string Clyc's answer with them is the fuller one and is kept. For a
;; constant they are no test at all: #$TheCurrentKBNumber, which the KB
;; declares an #$IDString, is no Lisp string, and the rule below refused
;; (#$investmentSymbol X #$TheCurrentKBNumber), which the server takes. So a
;; constant is not held to these; the lenient check (not known to be in a
;; disjoint collection) decides, as on the server.
(defparameter *clyc-defns-the-server-lacks*
  '(cycl-string-w/o-control-chars? cycl-string-w/o-control-chars cycl-string-p
    cyc-c-program-identifier function-symbol-p hlmt? uri-p))

(defun clyc-defn-the-server-lacks? (col)
  (let ((iff-defn (ignore-errors (iff-defn col nil))))
    (and iff-defn
         (ignore-errors (valid-assertion iff-defn))
         (member (ignore-errors (cycl-subl-symbol-symbol (gaf-arg2 iff-defn)))
                 *clyc-defns-the-server-lacks*)
         t)))

(defun defn-decided-type-rejects? (col arg mt)
  "[Clyc] NEW, from server probes (steps-test.sh partscen). COL is decided by
a #$defnIff test (#$Integer, a string type) and ARG does not pass it. Such a
type is not checked leniently: the server refuses a constant where an
integer is wanted, typed or not, as an argument of a predicate and as an
argument of a function term."
  (and (fort-p col)
       (not (eq col #$Thing))
       (ignore-errors (iff-defn col nil))
       (not (and (fort-p arg) (clyc-defn-the-server-lacks? col)))
       (not (ignore-errors (defns-admit? col arg)))
       (not (and (or (fort-p arg) (nart-p arg))
                 (ignore-errors (isa? arg col mt))))))

(defun atom-has-defn-type? (col arg mt)
  "[Clyc] A number or string is an instance only of what a defn admits."
  (or (ignore-errors (defns-admit? col arg))
      (ignore-errors (defns-admit-via-spec? col arg mt))))

(defun naut-args-acceptable? (naut mt)
  "[Clyc] NEW, from server probes. The arguments of the function term NAUT
meet its function's argument types the way the server wants them to when a
sentence with the term is asserted: a constant or reified term must not be
in a collection disjoint with the type; a function term with no NART must be
acceptable itself and have the type from its own function's result types."
  (let ((functor (and (consp naut) (car naut))))
    (or (not (fort-p functor))
        (expression-find-if #'el-var? naut)
        (loop for arg in (cdr naut)
              for argnum from 1
              always
              (let ((cols (remove #$Thing
                                  (remove-if-not #'fort-p
                                                 (ignore-errors (argn-isa functor argnum mt)))))
                    (inner-nart (and (consp arg) (ignore-errors (find-nart arg)))))
                (cond ;; [Clyc] 2026-12-26: a collection disjoint with one the
                      ;; place wants a spec of (#$argGenl) is refused: the
                      ;; server takes no sentence with
                      ;; (#$LitterFn #$CycLRuleQuerySpecification), where a
                      ;; kind of #$Animal is wanted (steps test sampnartw).
                      ((and (or (fort-p arg) inner-nart)
                            (some (lambda (col)
                                    (and (fort-p col)
                                         (not (eq col #$Thing))
                                         ;; (not by sibling disjointness: the
                                         ;; server takes (#$JuvenileFn C) for a
                                         ;; new species C that is not yet under
                                         ;; #$Animal; clone sweep)
                                         (let ((*ignoring-sdc?* t))
                                           (ignore-errors (disjoint-with? (or inner-nart arg) col mt)))))
                                  (ignore-errors (argn-genl functor argnum mt))))
                       nil)
                      ((and (not (wff-lenient?))
                            (or (fort-p arg) inner-nart))
                       ;; strict (#$admittedArgument): known to have the type
                       (every (lambda (col) (ignore-errors (isa? (or inner-nart arg) col mt))) cols))
                      ((fort-p arg)
                       (notany (lambda (col) (or (fort-provably-not-isa? arg col mt)
                                                 (defn-decided-type-rejects? col arg mt)))
                               cols))
                      (inner-nart
                       (notany (lambda (col) (or (fort-provably-not-isa? inner-nart col mt)
                                                 (defn-decided-type-rejects? col inner-nart mt)))
                               cols))
                      ;; a number or string
                      ((or (numberp arg) (stringp arg))
                       (every (lambda (col) (atom-has-defn-type? col arg mt)) cols))
                      ((and (consp arg)
                            (fort-p (car arg))
                            (ignore-errors (isa? (car arg) #$Function-Denotational #$EverythingPSC)))
                       (and (naut-args-acceptable? arg mt)
                            ;; [Clyc] 2027-01-01 (formula calls at random):
                            ;; where a kind of something is wanted
                            ;; (#$argGenl), a function term whose function
                            ;; gives kinds (#$resultGenl) disjoint with it is
                            ;; refused: the server takes no sentence with
                            ;; (#$JuvenileFn (#$GroupFn #$Dog)), a kind of
                            ;; #$Group where a kind of #$Animal is wanted.
                            (let ((wanted (remove-if-not #'fort-p (ignore-errors (argn-genl functor argnum mt))))
                                  (given (remove-if-not #'fort-p (ignore-errors (result-genl (car arg) mt))))
                                  (*ignoring-sdc?* t))
                              (notany (lambda (want)
                                        (some (lambda (give)
                                                (ignore-errors (disjoint-with? give want mt)))
                                              given))
                                      wanted))
                            (let ((types (ignore-errors (naut-all-isa arg mt))))
                              ;; [Clyc] 2026-12-27: a type that is itself a
                              ;; function term, as the (#$SetOfTypeFn
                              ;; #$Collection) of #$CollectionUnionFn, is in
                              ;; no function's result types; the server takes
                              ;; (#$CollectionUnionFn (#$TheSet C1 C2)), and
                              ;; with sets of individuals, numbers and sets
                              ;; too (steps test elrt2, thirteen asked).
                              ;; [Clyc] 2027-01-01 (steps test fnnest): nor
                              ;; need the type be among the result types. The
                              ;; server refuses (OB (FA X)) only when a result
                              ;; type of FA is disjoint with the argument type
                              ;; of OB, and takes it for a type that is
                              ;; unrelated or more specific, in EL-WFF? and in
                              ;; an assert; membership was asked for.
                              (every (lambda (col)
                                       (or (nart-p col)
                                           (member col types)
                                           (and types
                                                ;; [Clyc] 2027-01-01 (steps test
                                                ;; fnargs, lost by the change
                                                ;; above): not where the type is
                                                ;; decided by a #$defnIff test
                                                ;; that the term fails: the
                                                ;; server refuses (F A (#$PlusFn
                                                ;; 1 2)) where an #$Integer is
                                                ;; wanted.
                                                (not (defn-decided-type-rejects? col arg mt))
                                                (let ((*ignoring-sdc?* t))
                                                  (notany (lambda (type)
                                                            (and (fort-p type)
                                                                 (ignore-errors
                                                                  (disjoint-with? type col mt))))
                                                          types)))))
                                     cols))))
                      (t t)))))))
;; (defun at-nat-ok? (naut &optional mt) ...) -- no body, active declareFunction
;; (defun nat-functor-ok? (naut &optional mt) ...) -- no body, active declareFunction
;; (defun nat-args-ok? (naut &optional mt) ...) -- no body, active declareFunction
;; (defun nart-or-reify-forward-naut? (naut mt) ...) -- no body, active declareFunction
;; (defun tou-arg-ok? (v-term argnum) ...) -- no body, active declareFunction
;; (defun nat-function-arg-ok? (v-term argnum) ...) -- no body, active declareFunction
;; (defun nat-argument-arg-ok? (v-term argnum) ...) -- no body, active declareFunction
;; (defun tou-naut-ok? (naut) ...) -- no body, active declareFunction

(defun strong-fort-arg-ok? (relation arg argnum mt)
  "[Cyc] Returns t iff ARG satisfies the stronger arg-types as a fort.
Adopts negation-as-failure while establishing ARG is
an instance of every applicable arg-type."
  (strong-fort-arg-types-ok? relation arg argnum mt))

(defun opaque-arg-ok? (relation arg argnum mt)
  "[Cyc] Returns t iff ARG satisfies arg-types as an opaque arg.
Opaque args must satisfy defns of each applicable arg-type.
Adopts negation-as-failure while establishing ARG is
an instance of every applicable arg-type."
  (opaque-arg-types-ok? relation arg argnum mt))

;; (defun naut-functor-ok? (naut &optional mt) ...) -- no body, active declareFunction
;; (defun naut-args-ok? (naut &optional mt) ...) -- no body, active declareFunction
;; (defun naut-args-ok-wrt-type? (naut &optional mt) ...) -- no body, active declareFunction

;; [Clyc] NEW. The leniency for #$argQuotedIsa holds only where no defn
;; decides the quoted type: the server takes a constant for a place typed
;; with a new, plain collection (quotfam) and refuses one where a string, a
;; SubL symbol or a sentence is wanted ((#$comment X #$PlanetMars),
;; (#$defnIff C #$Dog), (#$afterAdding P #$PlanetMars); ten asked).
;; A collection with only a sufficient definition leaves it open too: the
;; server takes a constant where the place is typed with a collection whose
;; one definition is a #$quotedDefnSufficient, and refuses it for a
;; #$quotedDefnIff or a #$quotedDefnNecessary (qdefscen).
(defun constant-quoted-type-lenient? (reln arg argnum mt)
  (and (constant-p arg)
       (let ((cols (ignore-errors (argn-quoted-isa reln argnum mt))))
         (and (every (lambda (col)
                       (or (not (fort-p col))
                           (ignore-errors (quoted-has-type? arg col mt))
                           (clyc-quoted-type-open-for? col arg mt)))
                     cols)
              ;; [Clyc] 2026-12-29: at least one type is open; where every
              ;; type has a definition the strict test goes on as before.
              (or (null cols)
                  (some (lambda (col)
                          (and (fort-p col) (clyc-quoted-type-open-for? col arg mt)))
                        cols))))))

(defun weak-fort-types-ok? (reln arg argnum &optional mt)
  (let ((isa-ok? (not *at-check-not-isa-disjoint?*))
        (quoted-isa-ok? (not *at-check-not-quoted-isa-disjoint?*))
        (not-isa-ok? (not *at-check-arg-not-isa?*))
        (genls-ok? (not *at-check-not-genls-disjoint?*))
        (different-ok? (not *at-check-inter-arg-different?*))
        (nat (if (arg-types-prescribe-unreified? reln argnum)
                 nil
                 (find-closed-naut arg)))
        (admit-consistent-nart? (and *at-admit-consistent-narts?*
                                     (nart-p arg))))
    (if (nart-p nat)
        (relation-arg-ok? reln nat argnum mt)
        (progn
          (when (not (and isa-ok? quoted-isa-ok? genls-ok? different-ok?))
            (let* ((*mt* (update-inference-mt-relevance-mt mt))
                   (*relevant-mt-function* (update-inference-mt-relevance-function mt))
                   (*relevant-mts* (update-inference-mt-relevance-mt-list mt))
                   (*at-arg-type* :weak-fort))
              (when (not isa-ok?)
                (cond
                  ;; [Clyc] strict (#$admittedArgument, #$admittedSentence):
                  ;; a reified function term must be known to have the
                  ;; type; the server does not admit one with no #$isa.
                  ((and (not (wff-lenient?))
                        (nart-p arg))
                   (setf isa-ok? (every (lambda (col)
                                          (or (not (fort-p col))
                                              (eq col #$Thing)
                                              (ignore-errors (isa? arg col mt))
                                              (ignore-errors (defns-admit? col arg))))
                                        (ignore-errors (argn-isa reln argnum mt)))))
                  ((or admit-consistent-nart?
                       (asserted-isa? arg mt))
                   (setf isa-ok? (arg-test-ok? reln arg argnum :not-isa-disjoint)))
                  ;; [Clyc] Not in the port. A term with no #$isa visible in
                  ;; the microtheory fell to the strict test below and was
                  ;; refused. The server, which checks leniently, accepts it:
                  ;; with nothing known of the term, nothing can be shown
                  ;; disjoint with the required type. Seen for a constant
                  ;; with no #$isa at all and for one typed only in a more
                  ;; specific microtheory.
                  ;; A function term is left to the test below: it has the
                  ;; result types of its function, and the server refuses one
                  ;; whose result type is disjoint with the type required.
                  ((and (wff-lenient?) (constant-p arg))
                   ;; except for a type decided by a defn, see
                   ;; defn-decided-type-rejects?
                   (setf isa-ok? (notany (lambda (col) (defn-decided-type-rejects? col arg mt))
                                         (ignore-errors (argn-isa reln argnum mt)))))
                  ;; [Clyc] a function term reified for this sentence whose
                  ;; own arguments are provably of the wrong type
                  ;; [Clyc] a function term new in this sentence, reified
                  ;; or not, is judged by what its function gives it
                  ;; [Clyc] 2027-01-01 (steps test fnres): and by the types
                  ;; another argument asks of it. With (#$interArgIsa1-2 R
                  ;; KA KB) and an A of KA, the server refuses (R A (F C))
                  ;; when F's result type is disjoint with KB, reified or
                  ;; not; the inter-argument test was not made for a
                  ;; function term.
                  ((or (nart-p arg) (consp arg))
                   (setf isa-ok? (and (naut-arg-ok? reln (if (nart-p arg) (nart-el-formula arg) arg)
                                                    argnum mt)
                                      (or (not *at-check-inter-arg-isa?*)
                                          (let ((*at-arg-type* (if (nart-p arg) :weak-fort :naut)))
                                            (not (ignore-errors
                                                  (inter-arg-test-fails? reln arg argnum
                                                                         :not-isa-disjoint))))))))
                  (t
                    (let ((*at-check-arg-quoted-isa?* nil)
                          (*at-check-arg-genls?* nil)
                          (*at-check-arg-format?* nil))
                      (setf isa-ok? (opaque-arg-types-ok? reln arg argnum mt))))))
              (when (not (at-finished? (not isa-ok?)))
                (when (not quoted-isa-ok?)
                  ;; [Clyc] a constant with no #$quotedIsa of its own is not
                  ;; held to an #$argQuotedIsa type, in an assert or by
                  ;; #$admittedArgument; only one whose #$quotedIsa is
                  ;; disjoint with the type is refused (quotfam).
                  (if (or admit-consistent-nart?
                          (constant-quoted-type-lenient? reln arg argnum mt)
                          (asserted-quoted-isa? arg mt))
                      (setf quoted-isa-ok? (arg-test-ok? reln arg argnum :not-quoted-isa-disjoint))
                      (let ((*at-check-arg-isa?* nil)
                            (*at-check-arg-genls?* nil)
                            (*at-check-arg-format?* nil))
                        (setf quoted-isa-ok? (opaque-arg-types-ok? reln arg argnum mt)))))
                ;; [Clyc] 2026-12-29 (forms test qtype): a reified function
                ;; term too is judged as the expression it is: the server
                ;; refuses (P (#$JuvenileFn #$Dog)) where P wants a
                ;; #$CycLSentence, a #$CycLConstant or a #$SubLSymbol (21 of
                ;; the 88 quoted types).
                (when (and quoted-isa-ok?
                           (nart-p arg)
                           *at-check-arg-quoted-isa?*
                           (not (clyc-naut-quoted-types-ok? reln arg argnum mt))
                           (not (clyc-naut-quoted-types-ok? reln (nart-el-formula arg) argnum mt)))
                  (setf quoted-isa-ok? nil)))
              (when (not (at-finished? (not (and isa-ok? quoted-isa-ok?))))
                (when (not not-isa-ok?)
                  (setf not-isa-ok? (arg-test-ok? reln arg argnum :not-isa))))
              (when (not (at-finished? (not (and isa-ok? quoted-isa-ok? not-isa-ok?))))
                (when (not genls-ok?)
                  (if (or admit-consistent-nart?
                          (asserted-genls? arg mt))
                      (setf genls-ok? (arg-test-ok? reln arg argnum :not-genls-disjoint))
                      (setf genls-ok? (arg-test-ok? reln arg argnum :genls)))))
              (when (not (at-finished? (not (and isa-ok? quoted-isa-ok? not-isa-ok? genls-ok?))))
                (when (not different-ok?)
                  (setf different-ok? (arg-test-ok? reln arg argnum :different))))))
          ;; [Clyc] The format of the argument place is checked on this
          ;; path too: the server refuses (P a c) beside (P a b) for a
          ;; single-entry place, and only the strict paths looked.
          (and isa-ok? quoted-isa-ok? not-isa-ok? genls-ok? different-ok?
               (or (not *at-check-arg-format?*)
                   (not (wff-lenient?))
                   (let* ((*mt* (update-inference-mt-relevance-mt mt))
                          (*relevant-mt-function* (update-inference-mt-relevance-function mt))
                          (*relevant-mts* (update-inference-mt-relevance-mt-list mt))
                          (*at-arg-type* :weak-fort))
                     (arg-test-ok? reln arg argnum :format))))))))

;; (defun naut-arg-types-ok? (reln arg argnum mt) ...) -- no body, active declareFunction
;; (defun naut-arg-types-consistent? (reln arg argnum mt) ...) -- no body, active declareFunction
;; (defun naut-arg-types-true? (reln arg argnum mt) ...) -- no body, active declareFunction

(defun strong-fort-arg-types-ok? (&optional
                                    (reln *at-reln*)
                                    (arg *at-arg*)
                                    (argnum *at-argnum*)
                                    (mt *mt*))
  (let ((isa-ok? (not *at-check-arg-isa?*))
        (quoted-isa-ok? (not *at-check-arg-quoted-isa?*))
        (not-isa-ok? (not *at-check-arg-not-isa?*))
        (genls-ok? (not *at-check-arg-genls?*))
        (format-ok? (not *at-check-arg-format?*))
        (different-ok? (not *at-check-inter-arg-different?*)))
    (when (not (and isa-ok? quoted-isa-ok? genls-ok? format-ok? different-ok?))
      (let* ((*mt* (update-inference-mt-relevance-mt mt))
             (*relevant-mt-function* (update-inference-mt-relevance-function mt))
             (*relevant-mts* (update-inference-mt-relevance-mt-list mt))
             (*at-arg-type* :strong-fort))
        (when (not isa-ok?)
          (setf isa-ok? (arg-test-ok? reln arg argnum :isa)))
        (when (not (at-finished? (not isa-ok?)))
          (when (not quoted-isa-ok?)
            ;; [Clyc] for a constant only disjointness counts (quotfam)
            (setf quoted-isa-ok? (arg-test-ok? reln arg argnum
                                               (if (constant-quoted-type-lenient? reln arg argnum mt)
                                                   :not-quoted-isa-disjoint
                                                   :quoted-isa)))))
        (when (not (at-finished? (not (and isa-ok? quoted-isa-ok?))))
          (when (not not-isa-ok?)
            (setf not-isa-ok? (arg-test-ok? reln arg argnum :not-isa))))
        (when (not (at-finished? (not (and isa-ok? quoted-isa-ok? not-isa-ok?))))
          (when (not genls-ok?)
            (setf genls-ok? (arg-test-ok? reln arg argnum :genls))))
        (when (not (at-finished? (not (and isa-ok? quoted-isa-ok? not-isa-ok? genls-ok?))))
          (when (not format-ok?)
            (setf format-ok? (arg-test-ok? reln arg argnum :format))))
        (when (not (at-finished? (not (and isa-ok? quoted-isa-ok? not-isa-ok? genls-ok? format-ok?))))
          (when (not different-ok?)
            (setf different-ok? (arg-test-ok? reln arg argnum :different))))))
    (and isa-ok? quoted-isa-ok? not-isa-ok? genls-ok? format-ok? different-ok?
         (or (not *at-ensure-consistency?*)
             (weak-fort-types-ok? reln arg argnum mt)))))

(defun opaque-arg-types-ok? (&optional
                               (reln *at-reln*)
                               (arg *at-arg*)
                               (argnum *at-argnum*)
                               (mt *mt*))
  (let ((isa-ok? (not *at-check-arg-isa?*))
        (quoted-isa-ok? (not *at-check-arg-quoted-isa?*))
        (not-isa-ok? (not *at-check-arg-not-isa?*))
        (genls-ok? (not *at-check-arg-genls?*))
        (format-ok? (not *at-check-arg-format?*))
        (different-ok? (not *at-check-inter-arg-different?*)))
    (when (not (and isa-ok? quoted-isa-ok? genls-ok? format-ok? different-ok?))
      (let* ((*mt* (update-inference-mt-relevance-mt mt))
             (*relevant-mt-function* (update-inference-mt-relevance-function mt))
             (*relevant-mts* (update-inference-mt-relevance-mt-list mt))
             (*at-arg-type* :opaque))
        (when (not isa-ok?)
          (setf isa-ok? (arg-test-ok? reln arg argnum :isa)))
        (when (not (at-finished? (not isa-ok?)))
          (when (not quoted-isa-ok?)
            ;; [Clyc] for a constant only disjointness counts (quotfam)
            (setf quoted-isa-ok? (arg-test-ok? reln arg argnum
                                               (if (constant-quoted-type-lenient? reln arg argnum mt)
                                                   :not-quoted-isa-disjoint
                                                   :quoted-isa)))))
        (when (not (at-finished? (not (and isa-ok? quoted-isa-ok?))))
          (when (not not-isa-ok?)
            (setf not-isa-ok? (arg-test-ok? reln arg argnum :not-isa))))
        (when (not (at-finished? (not (and isa-ok? quoted-isa-ok? not-isa-ok?))))
          (when (not genls-ok?)
            ;; Allocate a new sbhl marking space for genls check
            (let ((resourcing-p (resourcing-sbhl-marking-spaces-p)))
              (let* ((*resourcing-sbhl-marking-spaces-p* nil)
                     (*sbhl-table* (get-sbhl-marking-space)))
                (let ((*at-genls-space* *sbhl-table*)
                      (*resourcing-sbhl-marking-spaces-p* resourcing-p))
                  (setf genls-ok? (arg-test-ok? reln arg argnum :genls)))
                (free-sbhl-marking-space *sbhl-table*)))))
        (when (not (at-finished? (not (and isa-ok? quoted-isa-ok? not-isa-ok? genls-ok?))))
          (when (not format-ok?)
            (setf format-ok? (arg-test-ok? reln arg argnum :format))))
        (when (not (at-finished? (not (and isa-ok? quoted-isa-ok? not-isa-ok? genls-ok? format-ok?))))
          (when (not different-ok?)
            (setf different-ok? (arg-test-ok? reln arg argnum :different))))))
    (and isa-ok? quoted-isa-ok? not-isa-ok? genls-ok? format-ok? different-ok?)))

;; (defun arg-isa-arg-types-ok? (&optional reln arg argnum mt) ...) -- no body, active declareFunction

(defun arg-test-ok? (reln arg argnum &optional (test :isa))
  (let ((not-ok? nil))
    (if (eq reln #$Quote)
        (let ((*within-quote-form* t))
          (when (not (and (eq :opaque *at-arg-type*)
                          *at-relax-arg-constraints-for-opaque-expansion-nats?*
                          (validating-expansion?)
                          (missing-larkc 4385))) ;; likely checks if expansion nat
            (let ((*sbhl-table* (get-sbhl-marking-space)))
              (cond
                ((member? test '(:isa :not-isa-disjoint))
                 (when *at-check-inter-arg-isa?*
                   (setf not-ok? (inter-arg-test-fails? reln arg argnum test))))
                ((and *at-check-inter-arg-not-isa?*
                      (eql test :not-isa))
                 (setf not-ok? (inter-arg-test-fails? reln arg argnum test)))
                ((and *at-check-inter-arg-genl?*
                      (member? test '(:genls :not-genls-disjoint)))
                 (setf not-ok? (inter-arg-test-fails? reln arg argnum test)))
                ((and *at-check-inter-arg-format?*
                      (eql test :format))
                 (clear-cached-format-ok?)
                 (setf not-ok? (inter-arg-test-fails? reln arg argnum test)))
                ((and *at-check-inter-arg-different?*
                      (eql test :different))
                 (setf not-ok? (inter-arg-test-fails? reln arg argnum test))))
              (when (not (at-finished? not-ok?))
                (setf not-ok? (or (mal-intra-arg? reln arg argnum test)
                                  not-ok?)))
              (free-sbhl-marking-space *sbhl-table*))))
        ;; Non-Quote case
        (when (not (and (eq :opaque *at-arg-type*)
                        *at-relax-arg-constraints-for-opaque-expansion-nats?*
                        (validating-expansion?)
                        (missing-larkc 4386))) ;; likely checks if expansion nat
          (let ((*sbhl-table* (get-sbhl-marking-space)))
            (cond
              ((member? test '(:isa :not-isa-disjoint))
               (when *at-check-inter-arg-isa?*
                 (setf not-ok? (inter-arg-test-fails? reln arg argnum test))))
              ((and *at-check-inter-arg-not-isa?*
                    (eql test :not-isa))
               (setf not-ok? (inter-arg-test-fails? reln arg argnum test)))
              ((and *at-check-inter-arg-genl?*
                    (member? test '(:genls :not-genls-disjoint)))
               (setf not-ok? (inter-arg-test-fails? reln arg argnum test)))
              ((and *at-check-inter-arg-format?*
                    (eql test :format))
               (clear-cached-format-ok?)
               (setf not-ok? (inter-arg-test-fails? reln arg argnum test)))
              ((and *at-check-inter-arg-different?*
                    (eql test :different))
               (setf not-ok? (inter-arg-test-fails? reln arg argnum test))))
            (when (not (at-finished? not-ok?))
              (setf not-ok? (or (mal-intra-arg? reln arg argnum test)
                                not-ok?)))
            (free-sbhl-marking-space *sbhl-table*))))
    (not not-ok?)))

(defun inter-arg-test-fails? (reln arg argnum &optional (test :isa))
  (let ((ind-argnum 0)
        (not-ok? nil)
        (done? nil))
    (dolist (ind-arg (formula-args *at-formula*))
      (when done? (return))
      (incf ind-argnum)
      (when (not (eql argnum ind-argnum))
        (setf not-ok? (or (mal-inter-arg? reln ind-arg ind-argnum arg argnum test)
                          not-ok?))
        (setf done? (at-finished? not-ok?))))
    not-ok?))

;; [Clyc] NEW. The check of the #$argNotIsa family (#$arg1NotIsa to
;; #$arg5NotIsa, #$argNotIsa and #$argsNotIsa) was not in LarKC at all: the
;; test :NOT-ISA had no case in MAL-INTRA-ARG?, so such a constraint was never
;; enforced. The server refuses a fact whose argument is an instance of a
;; collection the place forbids, says no to #$admittedSentence and
;; #$admittedArgument and affirms the negation (nargscen).
;; [Clyc] 2026-12-29 (sweep binneg): the constraint comes down from the genl
;; predicates too, and from a predicate RELN is the inverse of with the two
;; places exchanged: (#$nearestArg3Isa #$isa #$Dog) is refused on the server by
;; (#$arg1NotIsa #$arg3Isa #$BinaryRelation) (:VIA-GENL-PRED #$arg3Isa).
(defun clyc-arg-not-isa-collections (reln argnum)
  (let ((result (clyc-arg-not-isa-collections-1 reln argnum)))
    (when (ignore-errors (predicate? reln))
      (dolist (genl-pred (ignore-errors (all-genl-predicates reln)))
        (unless (eq genl-pred reln)
          (dolist (col (ignore-errors (clyc-arg-not-isa-collections-1 genl-pred argnum)))
            (pushnew col result))))
      (when (member argnum '(1 2))
        (dolist (inverse (ignore-errors (all-genl-inverses reln)))
          ;; [Clyc] 2027-01-01 (random scenarios lz19, probe syprobe): not
          ;; the relation itself. A symmetric predicate is its own inverse,
          ;; and its #$arg2NotIsa was applied to the first argument too, so
          ;; (P A B) was refused for an A of the excluded collection; the
          ;; server takes it and refuses only (P B A).
          (unless (eq inverse reln)
            (dolist (col (ignore-errors (clyc-arg-not-isa-collections-1 inverse (- 3 argnum))))
              (pushnew col result))))))
    result))

(defun clyc-arg-not-isa-collections-1 (reln argnum)
  (let ((result nil)
        (numbered (nth (1- argnum)
                       (list #$arg1NotIsa #$arg2NotIsa #$arg3NotIsa #$arg4NotIsa #$arg5NotIsa))))
    (when numbered
      (dolist (col (pred-values reln numbered 1 2))
        (pushnew col result)))
    (dolist (col (pred-values reln #$argsNotIsa 1 2))
      (pushnew col result))
    (dolist (assertion (gather-gaf-arg-index reln 1 #$argNotIsa))
      (when (and (eq :true (assertion-truth assertion))
                 (eql argnum (gaf-arg2 assertion)))
        (pushnew (gaf-arg3 assertion) result)))
    result))

(defun mal-arg-not-isa? (reln arg argnum)
  (when (and *at-check-arg-not-isa?*
             (fort-p reln)
             (integerp argnum)
             (plusp argnum))
    (let ((mal? nil))
      (dolist (col (ignore-errors (clyc-arg-not-isa-collections reln argnum)))
        (when (and (fort-p col)
                   (ignore-errors (has-type? arg col *mt*)))
          (setf mal? t)
          (note-at-violation (list :mal-arg-wrt-arg-not-isa arg reln argnum col *mt*))))
      mal?)))

(defun mal-intra-arg? (reln arg argnum test)
  (case test
    (:not-isa (mal-arg-not-isa? reln arg argnum))
    (:isa (mal-arg-isa? reln arg argnum))
    (:quoted-isa (mal-arg-quoted-isa? reln arg argnum))
    (:genls (mal-arg-genls? reln arg argnum))
    (:not-isa-disjoint (mal-arg-not-isa-disjoint? reln arg argnum))
    (:not-quoted-isa-disjoint (mal-arg-not-quoted-isa-disjoint? reln arg argnum))
    (:not-genls-disjoint (mal-arg-not-genls-disjoint? reln arg argnum))
    (:format (mal-arg-format? reln arg argnum))
    (:different nil)
    (otherwise
     (el-error 3 "invalid at test ~s in mal-intra-arg?" test)
     nil)))

(defun mal-inter-arg? (reln ind-arg ind-argnum dep-arg dep-argnum test)
  (case test
    ;; [Clyc] also in the strict check the server holds an inter-argument
    ;; type only against a term in a collection disjoint with it (argfam):
    ;; (#$admittedSentence (P a b)) with (#$interArgIsa1-2 P A B) is true for
    ;; a b not known to be a B.  The ported strict test was
    ;; MAL-INTER-ARG-ISA?.
    (:isa (mal-inter-arg-not-isa-disjoint? reln ind-arg ind-argnum dep-arg dep-argnum))
    (:not-isa (mal-inter-arg-not-isa? reln ind-arg ind-argnum dep-arg dep-argnum))
    (:not-isa-disjoint (mal-inter-arg-not-isa-disjoint? reln ind-arg ind-argnum dep-arg dep-argnum))
    (:genls (missing-larkc 11255)) ;; likely mal-inter-arg-genls?
    (:not-genls-disjoint (missing-larkc 11256)) ;; likely mal-inter-arg-not-genls-disjoint?
    (:format (mal-inter-arg-format? reln ind-arg ind-argnum dep-arg dep-argnum))
    (:different
     (and (> ind-argnum dep-argnum)
          (mal-inter-arg-different? reln ind-arg ind-argnum dep-arg dep-argnum)))
    (otherwise
     (el-error 3 "invalid at test ~s in mal-inter-arg?" test)
     nil)))

(defun defining-mts-ok? (fort &optional mt)
  "[Cyc] Return booleanp; t iff FORT is ok wrt defining-mt constraints."
  (cond
    ((not (and (fort-p fort) (at-check-defining-mts-p)))
     t)
    ((within-wff?)
     (missing-larkc 23216)) ;; likely memoized-defining-mts-ok? within wff
    (t
     (missing-larkc 23205)))) ;; likely defining-mts-ok-int?

;; (defun memoized-defining-mts-ok?-internal (fort mt) ...) -- no body, active declareFunction
;; (defun memoized-defining-mts-ok? (fort mt) ...) -- no body, active declareFunction
;; (defun defining-mts-ok-int? (fort &optional mt) ...) -- no body, active declareFunction

(defun relator-constraints-ok? (relation &optional mt)
  (let ((relator (formula-arg0 relation))
        (ok? t))
    (cond
      ((not *at-check-relator-constraints?*))
      ((not (fort-p relator)))
      ((kb-predicate? relator)
       (setf ok? (predicate-constraints-ok? relation mt))))
    ok?))

;; [Clyc] The two checks below were stripped in LarKC. Written from the meaning
;; of the predicate types: an asymmetric predicate never holds both ways round
;; (so never of a thing and itself), an anti-symmetric one holds both ways only
;; of a thing and itself. Only an asserted converse is looked for.
;; [Clyc] 2026-12-28: the converse also counts when it is asserted with a
;; predicate below this one: with (#$geographicalSubRegions A B) there, the
;; server does not admit (#$spatiallySubsumes B A) and so answers its
;; negation (steps-test.sh qualspace, six lines). The predicates looked at
;; are those the second argument has facts for, so the cost is small.
(defun gaf-converse-asserted? (literal mt)
  (let* ((predicate (literal-predicate literal))
         (arg1 (literal-arg1 literal))
         (arg2 (literal-arg2 literal))
         (converse (list predicate arg2 arg1)))
    (or (and (find-accessible-gaf converse nil mt) t)
        (and (fort-p predicate)
             (or
              ;; a spec-predicate with the arguments the other way round
              (let ((term (or (and (consp arg2) (ignore-errors (find-nart arg2))) arg2)))
                (and (indexed-term-p term)
                     (some (lambda (other)
                             (and (fort-p other)
                                  (not (eq other predicate))
                                  (ignore-errors (genl-predicate? other predicate mt))
                                  (find-accessible-gaf (list other arg2 arg1) nil mt)))
                           (ignore-errors (key-gaf-arg-index term 1)))
                     t))
              ;; [Clyc] 2027-01-01 (steps test converse, random scenario
              ;; mz14): not a spec-inverse with the arguments this way
              ;; round. With (#$genlInverse I G) and (I A C), which gives
              ;; (G C A), the server finds (G A C) well formed and asserts
              ;; it, for an asymmetric and for an anti-symmetric G; through
              ;; a spec predicate it refuses. Both were refused here.
              )))))

(defun gaf-ok-wrt-asymmetric-pred? (literal &optional mt)
  (or (/= 2 (length (formula-args literal)))
      (and (not (equal (literal-arg1 literal) (literal-arg2 literal)))
           (not (gaf-converse-asserted? literal mt)))))

(defun gaf-ok-wrt-anti-symmetric-pred? (literal &optional mt)
  (or (/= 2 (length (formula-args literal)))
      ;; [Clyc] a predicate that is symmetric as well has its converse by
      ;; that; the server does not refuse it (symfam).  Without this the
      ;; answer depended on which order the two arguments were stored in.
      (ignore-errors (symmetric-predicate? (literal-predicate literal)))
      (equal (literal-arg1 literal) (literal-arg2 literal))
      (not (gaf-converse-asserted? literal mt))))

;; [Clyc] NEW 2026-12-27. A fact that is already asserted is not checked
;; again against the links between predicates: the server takes a second
;; assert of (p0 b) though (#$negationPreds p0 p3) came after it and (p3 b) is
;; there, and of (r0 a b) beside (r0 b a) after r0 was made asymmetric; once
;; the fact is unasserted the same assert is refused (probe pn2, steps test
;; tmg7).
(defun clyc-gaf-already-asserted? (literal mt)
  (let ((assertion (ignore-errors (find-accessible-gaf literal nil mt))))
    (and assertion
         (kb-assertion? assertion)
         (assertion-has-truth assertion :true)
         (ignore-errors (asserted-assertion? assertion)))))

(defun predicate-constraints-ok? (literal &optional mt)
  (when (clyc-gaf-already-asserted? literal mt)
    (return-from predicate-constraints-ok? t))
  (let ((ok? t)
        (predicate (literal-predicate literal))
        (done? nil))
    (let ((*at-mode* nil))
      (dolist (mode *at-pred-constraints*)
        (when done? (return))
        (setf *at-mode* mode)
        (case *at-mode*
          (:asymmetric-predicate
           (when (asymmetric-predicate? predicate)
             (let ((*gather-at-predicate-violations?* t)
                   (*at-predicate-violations* nil))
               (setf ok? (and (gaf-ok-wrt-asymmetric-pred? literal mt) ; [Clyc] was stripped (23211)
                              ok?)))))
          (:anti-symmetric-predicate
           (when (anti-symmetric-predicate? predicate)
             (let ((*gather-at-predicate-violations?* t)
                   (*at-predicate-violations* nil))
               (setf ok? (and (gaf-ok-wrt-anti-symmetric-pred? literal mt) ; [Clyc] was stripped (23209)
                              ok?)))))
          (:irreflexive-predicate
           (when (irreflexive-predicate? predicate)
             (let ((*gather-at-predicate-violations?* t)
                   (*at-predicate-violations* nil))
               (setf ok? (and (gaf-ok-wrt-irreflexive-pred? literal mt)
                              ok?)))))
          (:anti-transitive-predicate
           (when (anti-transitive-predicate? predicate)
             (let ((*gather-at-predicate-violations?* t)
                   (*at-predicate-violations* nil))
               (setf ok? (and (gaf-ok-wrt-anti-transitive-pred? literal mt) ; [Clyc] was stripped (23210)
                              ok?)))))
          (:negation-preds
           (let ((*gather-at-predicate-violations?* t)
                 (*at-predicate-violations* nil))
             (setf ok? (and (gaf-ok-wrt-negation-preds? literal mt)
                            ok?))))
          (:negation-inverses
           (let ((*gather-at-predicate-violations?* t)
                 (*at-predicate-violations* nil))
             (setf ok? (and (gaf-ok-wrt-negation-inverses? literal mt)
                            ok?))))
          (otherwise
           (el-error 3 "unknown predicate constraint: ~s" *at-mode*)))
        (when (not ok?)
          (when (not *accumulating-at-violations?*)
            (setf done? t)))))
    ok?))

;; (defun gaf-ok-wrt-asymmetric-pred? (gaf &optional mt) ...) -- no body, active declareFunction
;; (defun asymmetric-violations (gaf mt) ...) -- no body, active declareFunction
;; (defun gather-asymmetric-violations (pred arg1 arg2) ...) -- no body, active declareFunction
;; (defun select-asymmetric-pred-violation (assertion) ...) -- no body, active declareFunction
;; (defun gaf-ok-wrt-anti-symmetric-pred? (gaf &optional mt) ...) -- no body, active declareFunction
;; (defun anti-symmetric-violations (gaf mt) ...) -- no body, active declareFunction

(defun gaf-ok-wrt-irreflexive-pred? (gaf &optional mt)
  (let ((ok? t)
        (arg1 (reify-arg-when-closed-naut gaf 1))
        (arg2 (reify-arg-when-closed-naut gaf 2)))
    (let* ((*mt* (update-inference-mt-relevance-mt mt))
           (*relevant-mt-function* (update-inference-mt-relevance-function mt))
           (*relevant-mts* (update-inference-mt-relevance-mt-list mt)))
      (when (equals? arg1 arg2)
        (setf ok? nil)
        (let ((*at-pred* #$isa))
          (when *at-pred*
            ;; [Clyc] was (missing-larkc 7154), the report of the violation
            (note-at-violation (list :irreflexive-violation (formula-arg0 gaf) arg1)))))
      (when (or ok? *accumulating-at-violations?*)
        (let ((pred (reify-arg-when-closed-naut gaf 0)))
          (when (and (transitive-predicate? pred)
                     (gtm pred :completes-cycle? arg1 arg2 mt))
            (setf ok? nil)
            (when *gather-at-predicate-violations?*
              (setf *at-predicate-violations*
                    (gtm pred :why-completes-cycle? arg1 arg2))
              (when *at-predicate-violations*
                (setf *at-predicate-violations*
                      ;; [Clyc] was (nconc (missing-larkc 5082) ...), likely a
                      ;; support for the violation put in front; left out
                      *at-predicate-violations*)))
            (let ((*at-pred* #$isa))
              (when *at-pred*
                ;; [Clyc] was (missing-larkc 7155), the report of the
                ;; violation: asserting (#$superTaxons #$HaemophiliusDucreyi
                ;; #$FloweringPlant) signalled an error where the server
                ;; refuses the sentence (steps test sampassert)
                (note-at-violation (list :completes-cycle-violation (formula-arg0 gaf) arg1 arg2)))))))
    ok?)))

;; [Clyc] was declared with no body. RECONSTRUCTED from the meaning of
;; #$AntiTransitiveBinaryPredicate and the server's behaviour (declscen): with
;; (P a b) and (P b c) stored it refuses (P a c) and answers (#$not (P a c)).
;; The two other ways a new fact can close such a triangle are refused too.
(defun gaf-ok-wrt-anti-transitive-pred? (gaf &optional mt)
  (or (/= 2 (length (formula-args gaf)))
      (let ((pred (reify-arg-when-closed-naut gaf 0))
            (arg1 (reify-arg-when-closed-naut gaf 1))
            (arg2 (reify-arg-when-closed-naut gaf 2)))
        (or (not (fort-p pred))
            (not (anti-transitive-predicate? pred))
            (let* ((*mt* (update-inference-mt-relevance-mt mt))
                   (*relevant-mt-function* (update-inference-mt-relevance-function mt))
                   (*relevant-mts* (update-inference-mt-relevance-mt-list mt)))
              (flet ((values-of (term index gather)
                       (and (indexed-term-p term)
                            (ignore-errors (pred-values term pred index gather)))))
                (let ((after1 (values-of arg1 1 2))
                      (before2 (values-of arg2 2 1))
                      (before1 (values-of arg1 2 1))
                      (after2 (values-of arg2 1 2)))
                  (not (or
                        ;; (P a b) and (P b c) are stored: (P a c) is the short cut
                        (intersection after1 before2 :test #'equal)
                        ;; (P z a) and the short cut (P z c) are stored
                        (intersection before1 before2 :test #'equal)
                        ;; (P c z) and the short cut (P a z) are stored
                        (intersection after1 after2 :test #'equal))))))))))
;; (defun anti-transitive-violations (gaf mt) ...) -- no body, active declareFunction
;; (defun gather-anti-transitive-violations (pred arg1 arg2) ...) -- no body, active declareFunction
;; (defun search-for-anti-transitive-pred-violation (assertion) ...) -- no body, active declareFunction
;; (defun search-for-anti-transitive-pred-violation-pivot (assertion) ...) -- no body, active declareFunction
;; (defun search-for-anti-transitive-pred-violation-swap (assertion) ...) -- no body, active declareFunction
;; (defun select-anti-transitive-pred-violation (assertion) ...) -- no body, active declareFunction
;; (defun select-anti-transitive-pred-violation-via-pred (assertion) ...) -- no body, active declareFunction

(defun find-accessible-gaf (gaf &optional index mt (truth :true))
  (let ((assertion nil))
    (let ((*mapping-target* gaf)
          (*mapping-answer* nil))
      (let* ((*relevant-mt-function* (possibly-in-mt-determine-function mt))
             (*mt* (possibly-in-mt-determine-mt mt)))
        (cond
          ((eql 0 index)
           (setf *mapping-answer* (find-gaf-in-relevant-mt gaf))) ; [Clyc] was stripped (9471); see below
          (index
           (gp-map-arg-index 'select-target-gaf
                                            (literal-arg gaf index)
                                            index
                                            (literal-predicate gaf)))
          (t
           (let ((best-count (num-best-gaf-lookup-index gaf truth '(:predicate-extent :gaf-arg))))
             (when (or (not (numberp *fag-search-limit*))
                       (>= *fag-search-limit* best-count))
               (let ((lookup-index (best-gaf-lookup-index gaf truth '(:predicate-extent :gaf-arg))))
                 (let ((index-type (lookup-index-get-type lookup-index)))
                   (case index-type
                     (:predicate-extent
                      ;; [Clyc] Was stripped (12758, 9472): a mapping over the
                      ;; predicate extent, spec predicates included. This
                      ;; looks up the exact GAF only.
                      (setf *mapping-answer* (find-gaf-in-relevant-mt gaf)))
                     (:gaf-arg
                      (multiple-value-bind (v-term argnum predicate)
                          (lookup-index-gaf-arg-values lookup-index)
                        (gp-map-arg-index 'select-target-gaf v-term argnum predicate)))))))))))
      (setf assertion *mapping-answer*))
    assertion))

;; [Clyc] Had no body in LarKC. Written from its use as the mapping function of
;; FIND-ACCESSIBLE-GAF: it keeps the first assertion with the target's arguments.
(defun select-target-gaf (assertion)
  (when (and (null *mapping-answer*)
             (gaf-assertion? assertion)
             (equal (gaf-args assertion) (formula-args *mapping-target*)))
    (setf *mapping-answer* assertion))
  nil)

(defparameter *clyc-negation-pred-args* nil
  "[Clyc] The arguments of the fact GAF-OK-WRT-NEGATION-PREDS? is checking, when it has other than two.")

(defun gaf-ok-wrt-negation-preds? (gaf &optional mt)
  (let ((pred (reify-arg-when-closed-naut gaf 0))
        (arg1 (reify-arg-when-closed-naut gaf 1))
        (arg2 (reify-arg-when-closed-naut gaf 2))
        (violations nil))
    (let* ((*mt* (update-inference-mt-relevance-mt mt))
           (*relevant-mt-function* (update-inference-mt-relevance-function mt))
           (*relevant-mts* (update-inference-mt-relevance-mt-list mt)))
      ;; [Clyc] 2026-12-27: the port passes two arguments whatever the arity,
      ;; so a unary predicate was looked up as (NEGATION-PRED ARG1 NIL) and
      ;; the check never fired: (p2 d) was accepted beside (p3 d) with
      ;; (#$negationPreds p2 p3), which the server refuses (steps test tmg2).
      ;; The arguments the fact has are passed.
      (let ((*clyc-negation-pred-args*
              (let ((n (length (formula-args gaf))))
                (unless (= n 2)
                  (loop for i from 1 to n
                        collect (reify-arg-when-closed-naut gaf i))))))
        (setf violations (negation-pred-violations pred arg1 arg2))))
    (null violations)))

(defun negation-pred-violations (pred arg1 arg2)
  (let ((done? nil)
        (violations nil)
        (args (or *clyc-negation-pred-args* (list arg1 arg2))))
    (dolist (negation-pred (max-negation-preds pred))
      (when done? (return))
      (let ((assertion (find-accessible-gaf
                        (canonicalize-literal-commutative-terms
                         (make-el-literal negation-pred args)))))
        ;; [Clyc] a fact since made false is no violation
        (when (and (kb-assertion? assertion)
                   (assertion-has-truth assertion :true))
          (let ((*gather-at-predicate-violations?* t)
                (*at-predicate-violations* nil))
            (pushnew assertion *at-predicate-violations* :test #'eql)
            (let ((*at-pred* #$negationPreds))
              (when *at-pred*
                ;; [Clyc] stripped (7157): the report of the violation.
                (note-at-violation (list :negation-pred-violation pred negation-pred args)))))
          (push negation-pred violations)
          (when (not *accumulating-at-violations?*)
            (setf done? t)))))
    violations))

(defun gaf-ok-wrt-negation-inverses? (gaf &optional mt)
  (let ((pred (reify-arg-when-closed-naut gaf 0))
        (arg1 (reify-arg-when-closed-naut gaf 1))
        (arg2 (reify-arg-when-closed-naut gaf 2))
        (violations nil))
    (let* ((*mt* (update-inference-mt-relevance-mt mt))
           (*relevant-mt-function* (update-inference-mt-relevance-function mt))
           (*relevant-mts* (update-inference-mt-relevance-mt-list mt)))
      (setf violations (negation-inverse-violations pred arg1 arg2)))
    (null violations)))

(defun negation-inverse-violations (pred arg1 arg2)
  (let ((done? nil)
        (violations nil)
        (args (list arg2 arg1)))
    (dolist (negation-inverse (max-negation-inverses pred))
      (when done? (return))
      (let ((assertion (find-accessible-gaf
                        (canonicalize-literal-commutative-terms
                         (make-el-literal negation-inverse args)))))
        ;; [Clyc] a fact since made false is no violation
        (when (and (kb-assertion? assertion)
                   (assertion-has-truth assertion :true))
          (let ((*gather-at-predicate-violations?* t)
                (*at-predicate-violations* nil))
            (pushnew assertion *at-predicate-violations* :test #'eql)
            (let ((*at-pred* #$negationInverse))
              (when *at-pred*
                ;; [Clyc] was (missing-larkc 7158), the report of the violation
                (note-at-violation (list :negation-inverse-violation pred arg1 arg2)))))
          (push negation-inverse violations)
          (when (not *accumulating-at-violations?*)
            (setf done? t)))))
    violations))

(defun clear-cached-format-ok? ()
  (let ((cs *cached-format-ok?-caching-state*))
    (when cs
      (caching-state-clear cs)))
  nil)

;; (defun remove-cached-format-ok? (v1) ...) -- no body, active declareFunction
;; (defun cached-format-ok?-internal (v1) ...) -- no body, active declareFunction
;; (defun cached-format-ok? (v1) ...) -- no body, active declareFunction

(defun memoized-format-ok?-internal (format literal argnum mt)
  (at-format-ok? format literal argnum mt))

(defun memoized-format-ok? (format literal argnum mt)
  (let ((v-memoization-state *memoization-state*))
    (if (null v-memoization-state)
        (memoized-format-ok?-internal format literal argnum mt)
        (let ((caching-state (memoization-state-lookup v-memoization-state 'memoized-format-ok?)))
          (when (null caching-state)
            (setf caching-state (create-caching-state (memoization-state-lock v-memoization-state)
                                                      'memoized-format-ok? 4 nil #'equal))
            (memoization-state-put v-memoization-state 'memoized-format-ok? caching-state))
          (let* ((sxhash (sxhash-calc-4 format literal argnum mt))
                 (collisions (caching-state-lookup caching-state sxhash)))
            (if (not (eq collisions :&memoized-item-not-found&))
                (dolist (collision collisions
                         ;; Fall through: compute and cache
                         (let ((results (multiple-value-list (memoized-format-ok?-internal format literal argnum mt))))
                           (caching-state-enter-multi-key-n caching-state sxhash collisions results
                                                            (list format literal argnum mt))
                           (caching-results results)))
                  (let ((cached-args (first collision))
                        (results2 (second collision)))
                    (when (and (equal format (pop cached-args))
                               (equal literal (pop cached-args))
                               (equal argnum (pop cached-args))
                               cached-args
                               (null (rest cached-args))
                               (equal mt (first cached-args)))
                      (return (caching-results results2)))))
                (let ((results (multiple-value-list (memoized-format-ok?-internal format literal argnum mt))))
                  (caching-state-enter-multi-key-n caching-state sxhash collisions results
                                                   (list format literal argnum mt))
                  (caching-results results))))))))

(defun at-format-ok? (format &optional
                        (literal *at-formula*)
                        (argnum *at-argnum*)
                        (mt *mt*))
  (case format
    (#$SingleEntry (single-entry-ok? literal argnum mt))
    (#$IntervalEntry (interval-entry-ok? literal argnum mt)) ; [Clyc] was stripped (23213)
    (#$SetTheFormat (set-entry-ok? literal argnum mt))
    ;; [Clyc] not enforced, as on the server, which accepts a second
    ;; (#$collectionConventionMt #$Collection M); only #$SingleEntry is.
    (#$singleEntryFormatInArgs t)
    (#$intervalEntryFormatInArgs (interval-entry-ok? literal argnum mt)) ; [Clyc] was stripped (23214)
    (#$openEntryFormatInArgs (set-entry-ok? literal argnum mt))
    (#$temporallyIntersectingEntryFormatInArgs t) ; [Clyc] NOT RECONSTRUCTED (23238): not checked
    (#$spatiallyIntersectingEntryFormatInArgs t) ; [Clyc] NOT RECONSTRUCTED (23236): not checked
    (#$spatioTemporallyIntersectingEntryFormatInArgs t) ; [Clyc] NOT RECONSTRUCTED (23237): not checked
    (otherwise
     (el-error 3 "unknown entry format: ~s" format)
     t)))

(defun single-entry-ok? (literal argnum mt)
  (when *at-check-sef?*
    ;; [Clyc] A function term offered for the place breaks nothing: it may
    ;; denote what is stored there. After (P d b) the server accepts
    ;; (P d (#$JuvenileFn #$Dog)) and does not affirm its negation (steps
    ;; test sefnat); a constant, number or string beside a stored function
    ;; term is refused.
    (let ((arg (formula-arg literal argnum)))
      (or (consp arg)
          (nart-p arg)
          (null (sef-violations literal argnum mt))))))

;; (defun literal-single-entry-ok? (literal argnum mt) ...) -- no body, active declareFunction
;; (defun why-not-literal-single-entry-ok? (literal argnum mt &optional v4) ...) -- no body, active declareFunction

(defun sef-violations (literal argnum mt)
  (let ((violations nil)
        (find-formula (replace-nth argnum (find-variable-by-id 0) literal))
        (arg (reify-arg-when-closed-naut literal argnum)))
    (unless (or (and (validating-expansion?)
                     (asent-unify (unexpanded-formula) find-formula t))
                ;; [Clyc] ASSUMPTION from server probes: a predicate with a
                ;; quoted argument place is not held to a single entry.
                ;; (#$definingMt X M) and (#$rewriteOf X Y) are admitted
                ;; beside a stored fact with another value; #$arity,
                ;; #$elInverse, #$independentArg and new predicates are not.
                ;; [Clyc] Nor an arity fact about a function term: the server
                ;; admits (#$arityMin (#$PerFn #$Pascal-UnitOfPressure
                ;; #$Meter) 2) beside the stored 1, and (#$arity
                ;; (#$ResourceWithURIFn "...") 0) beside 2 (steps test
                ;; sampassert). For a constant, and for a new single-entry
                ;; predicate with a function term in that place, it does
                ;; not (probed).
                ;; (It refuses (#$arityMax <such a term> 0), but for another
                ;; reason: the KB's #$constraint rule that #$arityMax is not
                ;; below #$arityMin, which Clyc does not enforce.)
                ;; Only when asserting: asked, the server still denies a
                ;; second value, (#$not (#$arity <such a term> 2)) for a
                ;; term of arity 4 (answers tests d1neg2, sampneg2).
                (and *within-assert*
                     (member (formula-arg0 literal) (list #$arity #$arityMin #$arityMax))
                     (let ((arg1 (formula-arg1 literal)))
                       (or (consp arg1) (nart-p arg1))))
                (let ((pred (formula-arg0 literal)))
                  (and (fort-p pred)
                       (loop for n from 1 to (length (formula-args literal))
                             thereis (and (/= n argnum)
                                          (ignore-errors (quoted-argument? pred n)))))))
      (let* ((*mt* (update-inference-mt-relevance-mt mt))
             (*relevant-mt-function* (update-inference-mt-relevance-function mt))
             (*relevant-mts* (update-inference-mt-relevance-mt-list mt)))
        (let ((lookup-index (best-gaf-lookup-index find-formula :true '(:predicate-extent :gaf-arg)))
              (done? nil))
          (let ((*within-at-mapping?* t))
            (let ((index-type (lookup-index-get-type lookup-index)))
              (case index-type
                (:predicate-extent
                 (let ((predicate (lookup-index-get-property lookup-index :predicate))) ; [Clyc] was stripped (12759)
                   (when t ; [Clyc] The stripped test (23202) allowed a scan of the whole extent. It is the smaller index here, so it is scanned: without it (P a c) was accepted beside (P a b) for a single-entry argument.
                     (when (do-predicate-extent-index-key-validator predicate)
                       (let ((iterator-var (new-predicate-extent-final-index-spec-iterator predicate)))
                         (do ((done-var done?)
                              (token-var nil))
                             (done-var)
                           (let* ((final-index-spec (iteration-next-without-values-macro-helper iterator-var token-var))
                                  (valid (not (eq token-var final-index-spec))))
                             (when valid
                               (let ((final-index-iterator nil))
                                 (unwind-protect
                                      (progn
                                        (setf final-index-iterator
                                              (new-final-index-iterator final-index-spec :gaf nil nil))
                                        (do ((done-var-2 done?)
                                             (token-var-2 nil))
                                            (done-var-2)
                                          (let* ((assertion (iteration-next-without-values-macro-helper final-index-iterator token-var-2))
                                                 (valid-2 (not (eq token-var-2 assertion))))
                                            (when valid-2
                                              (when (sef-violating-assertion? assertion find-formula arg argnum)
                                                (push assertion violations)
                                                (when (not *accumulating-at-violations?*)
                                                  (setf done? t))))
                                            (setf done-var-2 (or (not valid-2) done?)))))
                                   (when final-index-iterator
                                     (destroy-final-index-iterator final-index-iterator)))))
                             (setf done-var (or (not valid) done?)))))))))
                (:gaf-arg
                 (multiple-value-bind (v-term largnum predicate)
                     (lookup-index-gaf-arg-values lookup-index)
                   (when (do-gaf-arg-index-key-validator v-term largnum predicate)
                     (let ((iterator-var (new-gaf-arg-final-index-spec-iterator v-term largnum predicate)))
                       (do ((done-var done?)
                            (token-var nil))
                           (done-var)
                         (let* ((final-index-spec (iteration-next-without-values-macro-helper iterator-var token-var))
                                (valid (not (eq token-var final-index-spec))))
                           (when valid
                             (let ((final-index-iterator nil))
                               (unwind-protect
                                    (progn
                                      (setf final-index-iterator
                                            (new-final-index-iterator final-index-spec :gaf nil nil))
                                      (do ((done-var-2 done?)
                                           (token-var-2 nil))
                                          (done-var-2)
                                        (let* ((assertion (iteration-next-without-values-macro-helper final-index-iterator token-var-2))
                                               (valid-2 (not (eq token-var-2 assertion))))
                                          (when valid-2
                                            (when (sef-violating-assertion? assertion find-formula arg argnum)
                                              (push assertion violations)
                                              (when (not *accumulating-at-violations?*)
                                                (setf done? t))))
                                          (setf done-var-2 (or (not valid-2) done?)))))
                                 (when final-index-iterator
                                   (destroy-final-index-iterator final-index-iterator)))))
                           (setf done-var (or (not valid) done?))))))))))))))
    violations))

;; (defun check-inter-assert-format-w/o-arg-index? (predicate) ...) -- no body, active declareFunction

(defun sef-violating-assertion? (assertion find-formula arg argnum)
  (when (gaf-assertion? assertion)
    (let ((gaf (gaf-formula assertion)))
      (when (asent-unify find-formula gaf t)
        (when (not (equals? arg (reify-arg-when-closed-naut gaf argnum)))
          (when *gather-at-format-violations?*
            (pushnew assertion *at-format-violations* :test #'eql))
          t)))))

;; (defun temporally-intersecting-ok? (literal argnum mt) ...) -- no body, active declareFunction
;; (defun tief-violations (literal argnum mt) ...) -- no body, active declareFunction
;; (defun spatially-intersecting-ok? (literal argnum mt) ...) -- no body, active declareFunction
;; (defun sief-violations (literal argnum mt) ...) -- no body, active declareFunction
;; (defun sief-violating-assertion? (assertion find-formula arg argnum) ...) -- no body, active declareFunction
;; (defun spatio-temporally--intersecting-ok? (literal argnum mt) ...) -- no body, active declareFunction
;; (defun stief-violations (literal argnum mt) ...) -- no body, active declareFunction
;; [Clyc] Had no body in LarKC. An interval-entry argument may hold several
;; values when they are intervals that overlap. Not checked: the server does
;; not deny (P d 2) beside a stored (P d 1) for such a place (steps test
;; sefneg), so two different numbers are let through as well.
(defun interval-entry-ok? (literal argnum mt)
  (declare (ignore literal argnum mt))
  t)

(defun set-entry-ok? (literal argnum mt)
  (declare (ignore literal argnum mt))
  t)

(defun variable-wrt-arg-type? (arg)
  (cond
    ((not *recognize-variables?*) nil)
    ((variable-term-wrt-arg-type? arg) t)
    ((and (first-order-naut? arg)
          ;; [Clyc] The three tests here were stripped (6981, 6985, 6989).
          ;; ASSUMPTION: together they say the term has no variable in it.
          (not (formula-find-if 'variable-term-wrt-arg-type? arg)))
     nil)
    ((and (naut? arg)
          (formula-find-if 'variable-term-wrt-arg-type? arg))
     t)
    (t nil)))

(defun variable-term-wrt-arg-type? (v-term)
  (or (el-var? v-term)
      (kb-var? v-term)
      ;; [Clyc] was (missing-larkc 3469), likely generic-arg-variable-p: the
      ;; keywords :ARG1, :ARG2 and so on that stand for arguments in templates
      (generic-arg-var? v-term)
      (and *permit-keyword-variables?*
           (keywordp v-term))
      (reified-skolem-term? v-term)
      (unreified-skolem-term? v-term)
      (and *relax-type-restrictions-for-nats*
           (nart-p v-term))))

(defun naut-wrt-arg-type? (v-term mt)
  (declare (ignore mt))
  (or (and *within-decontextualized?*
           (naut-p v-term))
      (and (not (nart-p v-term))
           (function-term? v-term)
           (or (fort-p (nat-functor v-term))
               ;; [Clyc] stripped (8828). ASSUMPTION: a functor that is
               ;; itself a function term, as in ((#$Centi #$Meter) 250),
               ;; counts when it has no variable in it.
               (let ((functor (nat-functor v-term)))
                 (and (consp functor)
                      (not (variable-term-wrt-arg-type? functor))
                      (not (formula-find-if 'variable-term-wrt-arg-type? functor))))))))

(defun tou-wrt-arg-type? (v-term)
  (declare (ignore v-term))
  (eql *at-reln* #$termOfUnit))

(defun nat-function-wrt-arg-type? (v-term)
  (declare (ignore v-term))
  (eq *at-reln* #$natFunction))

(defun nat-argument-wrt-arg-type? (v-term)
  (declare (ignore v-term))
  (eq *at-reln* #$natArgument))

(defun strong-fort-wrt-arg-type? (v-term &optional mt)
  (declare (ignore mt))
  (fort-p v-term))

(defun weak-fort-wrt-arg-type? (v-term)
  (or (and (or *appraising-disjunct?*
               *within-decontextualized?*
               (wff-lenient?))
           (fort-p v-term))
      (and *at-admit-consistent-narts?*
           (or (nart-p v-term)
               (and (reifiable-naut? v-term)
                    ;; [Clyc] Was stripped (10319). ASSUMPTION: a test that the
                    ;; term's own arguments are well typed; taken as true here.
                    t)))))

;; (defun semantically-valid-dnf? (dnf &optional mt v3) ...) -- no body, active declareFunction
;; (defun semantically-valid-dnf-type-literals? (dnf &optional mt v3) ...) -- no body, active declareFunction
;; (defun semantically-valid-literal? (literal &optional mt v3) ...) -- no body, active declareFunction
;; (defun semantically-valid-literal-int? (literal &optional mt v3) ...) -- no body, active declareFunction
;; (defun why-not-assertion-semantically-valid? (assertion) ...) -- no body, active declareFunction
;; (defun why-not-cnf-semantically-valid? (cnf &optional mt) ...) -- no body, active declareFunction
;; (defun why-not-cnf-semantically-valid-int (cnf mt) ...) -- no body, active declareFunction
;; (defun why-not-literal-semantically-valid? (literal &optional mt) ...) -- no body, active declareFunction

;; arg-constraint struct definition
;; print-object is missing-larkc 23227 — CL's default print-object handles this.
(defstruct (arg-constraint (:conc-name "ARGCONST-"))
  sentence
  mt
  test-function
  test-args
  closed?
  atomic?)

;; (defun arg-constraint-p (object) ...) -- generated by defstruct
;; (defun argconst-sentence (arg-constraint) ...) -- generated by defstruct
;; (defun argconst-mt (arg-constraint) ...) -- generated by defstruct
;; (defun argconst-test-function (arg-constraint) ...) -- generated by defstruct
;; (defun argconst-test-args (arg-constraint) ...) -- generated by defstruct
;; (defun argconst-closed? (arg-constraint) ...) -- generated by defstruct
;; (defun argconst-atomic? (arg-constraint) ...) -- generated by defstruct
;; (defun _csetf-argconst-sentence (arg-constraint val) ...) -- setf of slot accessor
;; (defun _csetf-argconst-mt (arg-constraint val) ...) -- setf of slot accessor
;; (defun _csetf-argconst-test-function (arg-constraint val) ...) -- setf of slot accessor
;; (defun _csetf-argconst-test-args (arg-constraint val) ...) -- setf of slot accessor
;; (defun _csetf-argconst-closed? (arg-constraint val) ...) -- setf of slot accessor
;; (defun _csetf-argconst-atomic? (arg-constraint val) ...) -- setf of slot accessor
;; (defun make-arg-constraint (&optional v1) ...) -- generated by defstruct
;; (defun print-arg-constraint (object stream depth) ...) -- no body, active declareFunction
;; (defun arg-constraint-sentence (arg-constraint) ...) -- no body, active declareFunction
;; (defun arg-constraint-mt (arg-constraint) ...) -- no body, active declareFunction
;; (defun arg-constraint-test-function (arg-constraint) ...) -- no body, active declareFunction
;; (defun arg-constraint-test-args (arg-constraint) ...) -- no body, active declareFunction
;; (defun arg-constraint-open-p (arg-constraint) ...) -- no body, active declareFunction
;; (defun arg-constraint-closed-p (arg-constraint) ...) -- no body, active declareFunction
;; (defun arg-constraint-atomic-p (arg-constraint) ...) -- no body, active declareFunction
;; (defun arg-constraint-non-atomic-p (arg-constraint) ...) -- no body, active declareFunction
;; (defun arg-constraint-gaf-p (arg-constraint) ...) -- no body, active declareFunction
;; (defun arg-constraint-type-string (arg-constraint) ...) -- no body, active declareFunction
;; (defun new-arg-constraint (sentence mt test-function test-args &optional closed? atomic?) ...) -- no body, active declareFunction
;; (defun determine-arg-constraint-closed? (sentence mt) ...) -- no body, active declareFunction
;; (defun determine-arg-constraint-atomic? (sentence mt) ...) -- no body, active declareFunction
;; (defun new-isa-arg-constraint (sentence mt assertion) ...) -- no body, active declareFunction
;; (defun new-genls-arg-constraint (sentence mt assertion) ...) -- no body, active declareFunction
;; (defun clear-sorted-arg-constraint-predicates () ...) -- no body, active declareFunction
;; (defun remove-sorted-arg-constraint-predicates () ...) -- no body, active declareFunction
;; (defun sorted-arg-constraint-predicates-internal () ...) -- no body, active declareFunction
;; (defun sorted-arg-constraint-predicates () ...) -- no body, active declareFunction
;; (defun sorted-top-level-arg-constraints-on-formula (formula) ...) -- no body, active declareFunction
;; (defun inside-out-arg-constraints-on-formula (formula) ...) -- no body, active declareFunction
;; (defun arg-constraint-satisfied? (arg-constraint) ...) -- no body, active declareFunction
;; (defun arg-constraints-on-formula-with-variable-operator (formula) ...) -- no body, active declareFunction
;; (defun compute-constraint-for-assertion-and-formula (assertion formula) ...) -- no body, active declareFunction

;; Setup phase

(toplevel
  (note-globally-cached-function 'cached-relation-arg-ok?)
  (note-memoized-function 'memoized-defining-mts-ok?)
  (note-globally-cached-function 'cached-format-ok?)
  (note-memoized-function 'memoized-format-ok?)
  (note-globally-cached-function 'sorted-arg-constraint-predicates))

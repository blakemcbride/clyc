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

(deflexical *hl-predicates*
  (list #$isa #$quotedIsa #$genls #$termOfUnit #$equals #$equalSymbols
        #$different #$differentSymbols #$evaluate #$elementOf #$subsetOf
        #$disjointWith #$genlMt #$genlPreds #$genlInverse #$negationPreds
        #$negationInverse #$conceptuallyRelated))

(defun hl-predicate-p (object)
  (member-eq? object *hl-predicates*))

(defun non-hl-predicate-p (object)
  (and (fort-p object)
       (not (hl-predicate-p object))))

;; (defun declare-hl-predicate (predicate) ...) -- present in original Cyc, not in LarKC
;; (defun undeclare-hl-predicate (predicate) ...) -- present in original Cyc, not in LarKC

(defglobal *hl-support-modules* nil)

;; TODO - useless, only used like twice in the codebase. Once everything is ported, remove and change all callers to read the variable directly
(defun* hl-support-modules () (:inline t)
  *hl-support-modules*)

(defparameter *hl-support-module-plist-indicators*
  '(:verify :justify :validate :forward-mt-combos))

(defun hl-support-module-p (object)
  "[Cyc] Return T iff OBJECT is an HL support module."
  (member-eq? object *hl-support-modules*))

(defun setup-hl-support-module (name plist)
  "[Cyc] Declare NAME as a new HL support module"
  (declare (type keyword name))
  ;; Clear any existing properties for this module
  (dolist (indicator *hl-support-module-plist-indicators*)
    (remprop name indicator))
  ;; Set new properties from plist
  (loop for (indicator value) on plist by #'cddr
        do (must (member indicator *hl-support-module-plist-indicators*)
                 "~S was not a valid hl-support-module indicator" indicator)
           (setf (get name indicator) value))
  ;; Register the module if not already registered
  (pushnew name *hl-support-modules* :test #'eql)
  name)

;; (defun hl-support-module-verify-func (hl-support-module) ...) -- present in original Cyc, not in LarKC

;; [Clyc] Most of the verify, justify and forward-mt-combos functions that the
;; module declarations at the end of this file name are not in LarKC. A name
;; with no definition is treated as no function, which every caller allows for.
(defun hl-support-module-defined-func (func)
  (and func
       (or (functionp func)
           (and (symbolp func) (fboundp func)))
       func))

(defun hl-support-module-justify-func (hl-support-module)
  (hl-support-module-defined-func (get hl-support-module :justify nil)))

;; (defun hl-support-module-validate-func (hl-support-module) ...) -- present in original Cyc, not in LarKC

(defun hl-support-module-forward-mt-combos-func (hl-support-module)
  (or (hl-support-module-defined-func (get hl-support-module :forward-mt-combos 'list))
      'list))

;; (defun hl-verify (support) ...) -- present in original Cyc, not in LarKC

(defun hl-justify (support)
  "[Cyc] Return a list of supports."
  ;; [Clyc] 2026-12-31 (apisweep1): NIL for what is no support
  (unless (support-p support) (return-from hl-justify nil))
  (support-justification support))

;; (defun hl-justify-expanded (support) ...) -- present in original Cyc, not in LarKC
;; (defun hl-justification-expand (justification) ...) -- present in original Cyc, not in LarKC

(defun hl-support-justify (hl-support)
  (declare (type (satisfies hl-support-p) hl-support))
  (let ((module (hl-support-module hl-support))
        (justification nil))
    (when (hl-support-module-p module)
      (let ((justify-func (hl-support-module-justify-func module)))
        (when justify-func
          (let ((mt (hl-support-mt hl-support)))
            (with-inference-mt-relevance mt
              (setf justification (funcall justify-func hl-support))))))
      (unless (non-empty-hl-justification-p justification)
        (setf justification (hl-trivial-justification hl-support))))
    justification))

(defun hl-trivial-justification (support)
  (list support))

;; (defun hl-validate (support mt) ...) -- present in original Cyc, not in LarKC
;; (defun hl-validate-wff-violations (support mt) ...) -- present in original Cyc, not in LarKC

(defun hl-forward-mt-combos (support)
  (let ((hl-module (support-module support)))
    (declare (type (satisfies hl-support-module-p) hl-module))
    (let ((forward-mt-combos-func (hl-support-module-forward-mt-combos-func hl-module))
          (mt (support-mt support)))
      (if (and forward-mt-combos-func
               (eq mt #$InferencePSC))
          (funcall forward-mt-combos-func support)
          (list support)))))

(defun find-assertion-or-make-support (sentence &optional mt)
  "[Cyc] Return an assertion corresponding to SENTENCE iff one exists (within MT relevance), or a :code support with SENTENCE as support sentence."
  (possibly-in-mt (mt)
    (let ((assertion (find-assertion-cycl sentence)))
      (if assertion
          assertion
          (make-hl-support :code sentence mt)))))

;; (defun max-floor-mts-of-justification (justification) ...) -- present in original Cyc, not in LarKC
;; (defun hl-verify-opaque (support) ...) -- present in original Cyc, not in LarKC

;; commented declareFunction, but body present in Java — ported for reference
(defun opaque-hl-support-p (support)
  (and (not (assertion-p support))
       (eq :opaque (support-module support))))

;; (defun hl-verify-bookkeeping (support) ...) -- present in original Cyc, not in LarKC
;; (defun hl-justify-bookkeeping (support) ...) -- present in original Cyc, not in LarKC

(defparameter *perform-opaque-support-verification* nil)

(defglobal *bookkeeping-justification-assertion-mt* #$BaseKB
  ;; [Cyc] The mt in which assertions for HL justifications of bookkeeping assertions are expected to be.
  )

(deflexical *cached-find-assertion-cycl-caching-state* nil)

;; (defun clear-cached-find-assertion-cycl () ...) -- present in original Cyc, not in LarKC
;; (defun remove-cached-find-assertion-cycl (sentence) ...) -- present in original Cyc, not in LarKC
;; (defun cached-find-assertion-cycl-internal (sentence) ...) -- present in original Cyc, not in LarKC
;; (defun cached-find-assertion-cycl (sentence) ...) -- present in original Cyc, not in LarKC
;; (defun hl-forward-mt-combos-bookkeeping (support) ...) -- present in original Cyc, not in LarKC
;; (defun hl-verify-defn (support) ...) -- present in original Cyc, not in LarKC
;; (defun hl-justify-defn (support) ...) -- present in original Cyc, not in LarKC
;; (defun hl-forward-mt-combos-defn (support) ...) -- present in original Cyc, not in LarKC
;; (defun hl-verify-elementof (support) ...) -- present in original Cyc, not in LarKC
;; (defun hl-forward-mt-combos-elementof (support) ...) -- present in original Cyc, not in LarKC
;; (defun hl-verify-subsetof (support) ...) -- present in original Cyc, not in LarKC
;; (defun hl-forward-mt-combos-subsetof (support) ...) -- present in original Cyc, not in LarKC
;; (defun hl-verify-sibling-disjoint (support) ...) -- present in original Cyc, not in LarKC
;; (defun hl-justify-sibling-disjoint (support) ...) -- present in original Cyc, not in LarKC
;; (defun hl-forward-mt-combos-sibling-disjoint (support) ...) -- present in original Cyc, not in LarKC
;; (defun hl-verify-equality (support) ...) -- present in original Cyc, not in LarKC
;; (defun hl-forward-mt-combos-equality (support) ...) -- present in original Cyc, not in LarKC
;; (defun hl-validate-equality (support mt) ...) -- present in original Cyc, not in LarKC
;; (defun hl-validate-default (support mt) ...) -- present in original Cyc, not in LarKC
;; (defun hl-validate-literal-minimal (support mt) ...) -- present in original Cyc, not in LarKC
;; [Clyc] 2026-12-30 (apizero3), not in LarKC: a thing equal to itself is so
;; by reflexivity, as on the server; anything else is its own justification.
(defun hl-justify-equality (support)
  (destructuring-bind (hl-module literal mt tv) support
    (declare (ignore hl-module))
    (let ((sentence (literal-atomic-sentence literal)))
      (when (and (not (negated? literal))
                 (eq (literal-predicate literal) #$equals)
                 (= 3 (length sentence))
                 (equal (second sentence) (third sentence)))
        (list (list :reflexive literal mt tv))))))
;; (defun hl-verify-eval (support) ...) -- present in original Cyc, not in LarKC

(defun hl-justify-eval (support)
  (destructuring-bind (hl-module literal mt tv) support
    (declare (ignore hl-module))
    (let* ((justification nil)
           (predicate (literal-predicate literal)))
      (cond
        ((eq predicate #$evaluate)
         (let ((result (literal-arg1 literal))
               (expression (literal-arg2 literal)))
           (if (not (negated? literal))
               (with-inference-mt-relevance mt
                 ;; [Clyc] was (missing-larkc 30327): the evaluation's own
                 ;; justification. The server gives the support itself
                 ;; (apizero3, 2026-12-30); an :opaque copy was given here.
                 (setf justification (list support)))
               (with-inference-mt-relevance mt
                 (multiple-value-bind (answer valid?)
                     (cyc-evaluate expression)
                   (when (and valid?
                              (not (term-unify answer result)))
                     (let ((evaluate-support (missing-larkc 1324))
                           (different-support (missing-larkc 32841)))
                       (setf justification (list evaluate-support different-support)))))))))
        ((eq predicate #$different)
         (let ((args (literal-args literal)))
           (setf justification (why-different args))))
        (t
         (let ((atomic-sentence (literal-atomic-sentence literal)))
           (if (not (negated? literal))
               (with-inference-mt-relevance mt
                 (setf justification ; [Clyc] was (missing-larkc 30328): the evaluation's own
                       ;; justification. Given as the literal itself, unexplained.
                       (list (make-hl-support :opaque (literal-atomic-sentence literal) mt))))
               (with-inference-mt-relevance mt
                 (multiple-value-bind (answer valid?)
                     (cyc-evaluate atomic-sentence)
                   (when (and valid? (null answer))
                     (let ((unknown-support (missing-larkc 1298)))
                       (setf justification (list unknown-support))))))))))
      justification)))

;; (defun hl-verify-reflexive (support) ...) -- present in original Cyc, not in LarKC

(defun hl-justify-reflexive (support)
  (destructuring-bind (hl-module literal mt tv) support
    (declare (ignore hl-module tv))
    (let ((negated? (negated? literal))
          (atomic-sentence (literal-atomic-sentence literal)))
      (destructuring-bind (pred arg1 arg2) atomic-sentence
        (let* ((reflexive-col (if negated?
                                  #$IrreflexiveBinaryPredicate
                                  #$ReflexiveBinaryPredicate))
               (isa-sentence (make-binary-formula #$isa pred reflexive-col))
               (arg1-sentence (make-ternary-formula #$admittedArgument arg1 1 pred))
               (arg2-sentence (make-ternary-formula #$admittedArgument arg2 2 pred))
               (equals-sentence (unless (equal arg1 arg2)
                                  (make-binary-formula #$equals arg1 arg2)))
               (isa-support (make-hl-support :isa isa-sentence mt))
               (arg1-support (make-hl-support :admit arg1-sentence mt))
               (arg2-support (make-hl-support :admit arg2-sentence mt))
               (equals-support (when equals-sentence
                                 (make-hl-support :equality equals-sentence mt))))
          (list* isa-support arg1-support arg2-support
                 (when equals-support (list equals-support))))))))

;; [Clyc] Not in LarKC. RECONSTRUCTED 2026-12-29 from the server (countforms
;; test fwdjoin1 line 101, forms test reflarg; the stripped names beside it
;; are MAX-FLOOR-MTS-WHERE-REFLEXIVE and
;; MAX-FLOOR-MTS-WHERE-ARG-CONSTRAINTS-MET). A query answers
;; (#$genlFuncs #$AgeFn ?X) with #$AgeFn by reflexivity, but a forward rule
;; draws no conclusion from that: #$AgeFn is no #$CollectionDenotingFunction,
;; so it is not admitted as an argument of #$genlFuncs and there is no
;; microtheory for the support. Of 263 functions with a #$resultQuotedIsa
;; fact the server concludes for the 26 that are admitted. Where the
;; arguments are admitted the stored support is in #$BaseKB on the server;
;; ASSUMPTION: when they are admitted only in some other microtheory the
;; support is kept as it is.
(defun hl-forward-mt-combos-reflexive (support)
  (destructuring-bind (hl-module literal mt tv) support
    (declare (ignore mt))
    (let ((atomic-sentence (literal-atomic-sentence literal)))
      (if (and (consp atomic-sentence) (= 3 (length atomic-sentence)))
          (destructuring-bind (pred arg1 arg2) atomic-sentence
            (flet ((admitted-in? (in-mt)
                     (let ((*clyc-czer-create-narts?* nil))
                       (declare (special *clyc-czer-create-narts?*))
                       (and (ignore-errors
                             (removal-recursive-ask
                              (list #$admittedArgument arg1 1 pred) in-mt))
                            (ignore-errors
                             (removal-recursive-ask
                              (list #$admittedArgument arg2 2 pred) in-mt))))))
              (cond ((admitted-in? #$BaseKB)
                     (list (make-hl-support hl-module literal #$BaseKB tv)))
                    ((admitted-in? #$InferencePSC)
                     (list support))
                    (t nil))))
          (list support)))))
;; (defun inference-semantically-valid-irreflexive-literal? (literal &optional mt) ...) -- present in original Cyc, not in LarKC
;; (defun max-floor-mts-where-reflexive (pred &optional mt) ...) -- present in original Cyc, not in LarKC
;; (defun max-floor-mts-where-arg-constraints-met-internal (arg argnum &optional pred) ...) -- present in original Cyc, not in LarKC
;; (defun max-floor-mts-where-arg-constraints-met (arg argnum &optional pred) ...) -- present in original Cyc, not in LarKC
;; (defun hl-validate-reflexive (support mt) ...) -- present in original Cyc, not in LarKC
;; (defun hl-verify-reflexive-on (support) ...) -- present in original Cyc, not in LarKC
;; (defun hl-justify-reflexive-on (support) ...) -- present in original Cyc, not in LarKC
;; (defun hl-forward-mt-combos-reflexive-on (support) ...) -- present in original Cyc, not in LarKC
;; (defun max-floor-mts-where-reflexive-on (pred) ...) -- present in original Cyc, not in LarKC
;; (defun hl-verify-transitivity (support) ...) -- present in original Cyc, not in LarKC
;; (defun hl-forward-mt-combos-transitivity (support) ...) -- present in original Cyc, not in LarKC

(defun hl-justify-transitivity (support)
  (destructuring-bind (hl-module literal mt tv) support
    (declare (ignore hl-module))
    (if (negated? literal)
        nil
        (destructuring-bind (predicate arg1 arg2) (literal-atomic-sentence literal)
          (inference-transitivity-justify predicate arg1 arg2 mt tv)))))

;; (defun hl-verify-contextual-transitivity (support) ...) -- present in original Cyc, not in LarKC
;; (defun hl-justify-contextual-transitivity (support) ...) -- present in original Cyc, not in LarKC
;; (defun max-floor-mts-of-transitivity-paths (predicate arg1 arg2 &optional mt) ...) -- present in original Cyc, not in LarKC
;; (defun hl-verify-tva (support) ...) -- present in original Cyc, not in LarKC
;; [Clyc] Not in LarKC. NEW, and simpler than the original must have been:
;; the sentence is asked again and the other supports of its first proof are
;; the justification (the stored fact the transitive-via-argument module
;; started from; the #$transitiveViaArg assertion and the link are not named).
;; Needed to justify a stored :tva support anew when the fact that justified
;; it is removed and the sentence still holds by another route
;; (TMS-REJUSTIFY-KB-HL-SUPPORT; steps test sampcount2).
(defun hl-justify-tva (support)
  (destructuring-bind (hl-module sentence mt tv) support
    (declare (ignore hl-module tv))
    ;; [Clyc] 2026-12-29: of the facts that give the sentence, the one whose
    ;; microtheory is the support's (see HL-FORWARD-MT-COMBOS-TVA)
    (unless (eq mt #$InferencePSC)
      (dolist (justification (ignore-errors (clyc-tva-all-justifications sentence)))
        (when (member mt (ignore-errors (clyc-tva-justification-placements justification))
                      :test #'equal)
          (return-from hl-justify-tva
            (mapcar (lambda (x)
                      (if (hl-support-p x)
                          (make-hl-support (hl-support-module x) (hl-support-sentence x)
                                           mt (hl-support-tv x))
                          x))
                    justification)))))
    (let ((answer (let ((*clyc-czer-create-narts?* nil))
                    (declare (special *clyc-czer-create-narts?*))
                    (first (ignore-errors (removal-recursive-ask sentence mt))))))
      (clyc-tva-full-justification
       sentence
       (remove-if (lambda (other)
                    (or (and (hl-support-p other)
                             (equal (hl-support-sentence other) sentence))
                        (and (assertion-p other) (not (valid-assertion other)))))
                  (second answer))
       mt))))

;; [Clyc] NEW 2026-12-29 (countforms test fwdjoin1, tools/tests/deds.sh): the
;; server's stored justification of
;; (:tva (#$requiredArg2Pred #$PathSystem #$componentOfPathSystem)) names
;; three supports: the assertion (#$transitiveViaArg #$requiredArg2Pred
;; #$genlPreds 2), the fact (#$requiredArg2Pred #$PathSystem #$nodeInSystem)
;; and (:genlpreds (#$genlPreds #$nodeInSystem #$componentOfPathSystem)),
;; which then has a deduction of its own. When JUSTIFICATION is one stored
;; fact of the same predicate that differs from SENTENCE in one argument, and
;; a #$transitiveViaArg or #$transitiveViaArgInverse assertion with an SBHL
;; predicate covers that argument, the three are returned; otherwise
;; JUSTIFICATION as it is.
(defun clyc-tva-link-for-arg (pred fact argnum from to mt)
  "[Clyc] For one argument place in which the stored FACT differs from the
sentence: a list of the #$transitiveViaArg or #$transitiveViaArgInverse
assertion of PRED for that place and the HL support of the link from FROM
(the fact's argument) to TO (the sentence's), or NIL."
  (dolist (via (list #$transitiveViaArg #$transitiveViaArgInverse))
    ;; of two copies of the assertion the one in the fact's microtheory is
    ;; named (fwdjoin1 line 87)
    ;; [Clyc] 2026-12-29 (fwdtern1 line 102): the via-argument assertion
    ;; may be that of the fact's own, more specific predicate. The server
    ;; justifies (:tva (#$argSometimesIsa #$affixRuleResultPOS 2
    ;; #$Collection)) by the #$argIsa fact about #$SpeechPart with
    ;; (#$transitiveViaArg #$argIsa #$genls 3).
    (dolist (assertion (stable-sort
                        (append (copy-list (gather-gaf-arg-index pred 1 via))
                                (and (gaf-assertion? fact)
                                     (not (eq pred (gaf-predicate fact)))
                                     (copy-list (gather-gaf-arg-index
                                                 (gaf-predicate fact) 1 via))))
                        (lambda (a b)
                          (and (equal (assertion-mt a) (assertion-mt fact))
                               (not (equal (assertion-mt b) (assertion-mt fact)))))))
      (when (and (gaf-assertion? assertion)
                 (relevant-mt? (assertion-mt assertion))
                 (eql argnum (gaf-arg assertion 3)))
        (let* ((link-pred (gaf-arg assertion 2))
               (module (cond ((eq link-pred #$genlPreds) :genlpreds)
                             ((eq link-pred #$genls) :genls)
                             ((eq link-pred #$isa) :isa)
                             ((eq link-pred #$genlMt) :genlmt)
                             ;; any other link predicate: the server names a
                             ;; :transitivity support, (#$subsetOf C U)
                             (t :transitivity)))
               (x (if (eq via #$transitiveViaArg) from to))
               (y (if (eq via #$transitiveViaArg) to from)))
          (when (case module
                  (:genlpreds (genl-predicate? x y))
                  (:genls (genl? x y))
                  (:isa (isa? x y))
                  (:genlmt (genl-mt? x y))
                  (:transitivity
                   (and (fort-p link-pred)
                        ;; by transitivity, as the :transitivity support
                        ;; says: (#$subsetOf C U) has no answer as a query
                        ;; on either system
                        (inference-transitivity-check-strict link-pred x y))))
            (return-from clyc-tva-link-for-arg
              (list assertion (make-hl-support module (list link-pred x y) mt))))))))
  nil)

(defun clyc-tva-full-justification (sentence justification &optional (mt *mt*))
  (or
   (ignore-errors
    (let ((fact (find-if (lambda (x) (and (assertion-p x) (gaf-assertion? x))) justification)))
      (when (and fact
                 (= 1 (count-if #'assertion-p justification)))
        (let* ((formula (gaf-formula fact))
               (pred (first sentence))
               (fact-pred (first formula))
               ;; [Clyc] 2026-12-29 (fwdjoin1 line 68): the fact may be of a
               ;; spec predicate, (#$collectionUnion U S) for
               ;; (#$covering C S); the server then names
               ;; (:genlpreds (#$genlPreds #$collectionUnion #$covering)) too.
               (pred-support (unless (eq pred fact-pred)
                               (and (fort-p fact-pred)
                                    (genl-predicate? fact-pred pred)
                                    ;; in the microtheory of the :tva
                                    ;; support, as the server has them
                                    (make-hl-support :genlpreds
                                                     (list #$genlPreds fact-pred pred)
                                                     mt)))))
          (when (and (or (eq pred fact-pred) pred-support)
                     (= (length formula) (length sentence)))
            ;; [Clyc] 2026-12-29 (fwdjoin2 line 4): the fact may differ in
            ;; more than one place. The server's justification of
            ;; (:tva (#$requiredActorSlots (#$BuyingFn #$HumanResidence)
            ;; #$prospectiveBuyer)) is the fact about
            ;; #$MonetaryExchangeOfUserRights and #$buyer, both
            ;; via-argument assertions and both links.
            (let ((vias nil) (links nil) (differ 0) (ok? t))
              (loop for n from 1 below (length sentence)
                    unless (equal (nth n sentence) (nth n formula))
                      do (incf differ)
                         (let ((found (clyc-tva-link-for-arg pred fact n (nth n formula)
                                                             (nth n sentence) mt)))
                           (if found
                               (progn (push (first found) vias)
                                      (push (second found) links))
                               (setf ok? nil))))
              (when (and ok? (plusp differ))
                (append (reverse vias)
                        (list fact)
                        (and pred-support (list pred-support))
                        (reverse links)))))))))
   justification))
;; [Clyc] Not in LarKC. NEW. As for :genlpreds (HL-FORWARD-MT-COMBOS-GENLPREDS):
;; a :tva support of a forward conclusion kept #$InferencePSC, the stored one
;; is in the microtheory of the fact it rests on, so it was not found again
;; and a fact asserted again made a second stored support with its own
;; deduction (steps tests sampcount2, 4 and 5, the #$interArgIsa2-1 lines).
;; The microtheory is that of the stored fact HL-JUSTIFY-TVA finds, when
;; there is just one.
(defun clyc-tva-justification-placements (justification)
  "[Clyc] The microtheories a :tva support with JUSTIFICATION is stored in."
  ;; [Clyc] 2026-12-29 (countforms test fwdjoin1, line 68): the
  ;; microtheory is the one that sees every assertion the support rests
  ;; on, those under its link too. The server stores
  ;; (:tva (#$covering #$CycLAssertion ...)) in #$BaseKB when the
  ;; #$collectionUnion fact is there and the rest in
  ;; #$UniversalVocabularyMt, and in #$CycAPIMt when a #$genls assertion
  ;; on the #$subsetOf path is there. It was the stored fact's alone.
  (let* ((assertions (remove-if-not #'assertion-p justification))
       ;; a list of alternatives, each a list of microtheories
       (alternatives (list (mapcar #'assertion-mt assertions)))
       (ok? (and assertions (every #'valid-assertion assertions))))
  ;; The link: a hierarchy support counts with the microtheory its own
  ;; function gives it (the most general one where the relation holds:
  ;; #$UniversalVocabularyMt for (#$genls #$BranchOfMilitaryService
  ;; #$Organization), though a direct link is stored in
  ;; #$DBPediaOntologyMappingMt; line 87), a :transitivity support with
  ;; the microtheories of its shortest path over every microtheory
  ;; (line 20: the path above #$Organism-Whole starts in
  ;; (#$ContextOfPCWFn #$TheAURABiologyOntology), which the rule's
  ;; microtheory does not see, so the server concludes nothing there).
  ;; A link that holds in several such microtheories gives the support
  ;; once for each: the server stores (:tva (#$requiredActorSlots
  ;; (#$BuyingFn #$HumanResidence) #$prospectiveBuyer)) in #$BaseKB and
  ;; in #$UniversalVocabularyMt (fwdjoin2 line 4).
  (dolist (other justification)
    (when (hl-support-p other)
      (let ((anywhere (make-hl-support (hl-support-module other)
                                       (hl-support-sentence other)
                                       #$InferencePSC
                                       (hl-support-tv other))))
        (case (hl-support-module other)
          ((:genls :isa :genlpreds :genlmt)
           (let ((link-mts (remove #$InferencePSC
                                   (mapcar #'hl-support-mt
                                           (ignore-errors (hl-forward-mt-combos anywhere))))))
             ;; A #$genlPreds link asserted in #$BaseKB counts for
             ;; #$UniversalVocabularyMt as well: the server stores
             ;; (:genlpreds (#$genlPreds #$buyer #$prospectiveBuyer))
             ;; in both, each justified by the one assertion in
             ;; #$BaseKB, and so the :tva support twice (fwdjoin2 line
             ;; 4). A fact in #$BaseKB with the rest in
             ;; #$UniversalVocabularyMt gives one support, in #$BaseKB
             ;; (fwdjoin1 line 68).
             ;; 2026-12-29, later: a :genls link too, when it does not
             ;; hold by the assertions of #$UniversalVocabularyMt
             ;; alone ((#$genls (#$BuyingFn #$RealEstate)
             ;; #$BuyingAnObject), on the path above (#$BuyingFn
             ;; #$HumanResidence), is in #$BaseKB only); a link with a
             ;; path wholly in #$UniversalVocabularyMt counts for that
             ;; one (#$EnzymeMolecule under #$LinearObject, fwdjoin1
             ;; line 87).
             (when (and (or (member #$BaseKB link-mts)
                            (member #$UniversalVocabularyMt link-mts))
                        (let ((sentence (hl-support-sentence other)))
                          (and (consp sentence) (= 3 (length sentence))
                               ;; a walk of the facts stored in
                               ;; that microtheory itself: the
                               ;; hierarchy functions take the two
                               ;; core microtheories as one
                               ;; Both, too, when the link holds by
                               ;; #$BaseKB's own facts alone:
                               ;; (#$genlPreds #$buyer
                               ;; #$prospectiveBuyer) is asserted in
                               ;; each of the two.
                               (member (hl-support-module other) '(:genlpreds :genls))
                               (or (not (ignore-errors
                                         (clyc-gt-shortest-path
                                          (first sentence) (second sentence) (third sentence)
                                          #$UniversalVocabularyMt)))
                                   (ignore-errors
                                    (clyc-gt-shortest-path
                                     (first sentence) (second sentence) (third sentence)
                                     #$BaseKB))))))
               (setf link-mts (union link-mts
                                     (list #$BaseKB #$UniversalVocabularyMt))))
             (if link-mts
                 (setf alternatives
                       (loop for alternative in alternatives
                             append (loop for link-mt in link-mts
                                          collect (cons link-mt alternative))))
                 (setf ok? nil))))
          (:transitivity
           (let ((path (remove-if-not #'assertion-p
                                      (ignore-errors (hl-support-justify anywhere)))))
             (if path
                 (setf alternatives
                       (loop for alternative in alternatives
                             collect (append (mapcar #'assertion-mt path) alternative)))
                 (setf ok? nil))))))))
  (let ((placements nil))
    (when (and ok? (<= (length alternatives) 16))
      (dolist (alternative alternatives)
        (let ((found (ignore-errors
                      (forward-mt-placements-from-support-mts
                       (remove-duplicates alternative :test #'equal)
                       (symbol-value '*require-cached-gaf-mt-from-supports*)))))
          (when (and found (null (rest found)))
            (pushnew (first found) placements :test #'equal)))))
    placements)))

(defun clyc-tva-all-justifications (sentence)
  "[Clyc] A full justification of the :tva SENTENCE for each stored fact that
gives it, with every microtheory in view (at most 40)."
  (with-inference-mt-relevance #$InferencePSC
    (let ((facts nil))
      (ignore-errors
       (loop for (case-asent specs) in (tva-cases sentence)
             do (dolist (assertion (tva-candidate-assertions case-asent specs))
                  (when (and (assertion-p assertion)
                             (valid-assertion assertion)
                             (not (equal (gaf-formula assertion) sentence)))
                    (pushnew assertion facts)))))
      (setf facts (nreverse facts))
      (when (> (length facts) 40) (setf facts (subseq facts 0 40)))
      (remove nil
              (mapcar (lambda (fact)
                        (let ((full (clyc-tva-full-justification sentence (list fact)
                                                                 #$InferencePSC)))
                          ;; only one that names its links
                          (and (rest full) full)))
                      facts)))))

;; [Clyc] 2026-12-29 (fwdjoin2 line 56): every stored fact that gives the
;; sentence counts, each with its own links, and the support is stored once
;; for each microtheory any of them gives. The server has
;; (:tva (#$requiredActorSlots #$InformationBearingPerformance #$performedBy))
;; in #$UniversalVocabularyMt and in #$WebSearchEnhancementMt, the second from
;; the fact about #$Event-Organized, which is above the collection only
;; through a #$genls assertion of that microtheory; Clyc looked at the first
;; fact found alone.
(defun hl-forward-mt-combos-tva (support)
  (destructuring-bind (hl-module sentence mt tv) support
    (declare (ignore mt))
    (let ((placements nil))
      (dolist (justification
               (or (ignore-errors (clyc-tva-all-justifications sentence))
                   (list (ignore-errors
                          (with-inference-mt-relevance #$InferencePSC
                            (hl-justify-tva
                             (make-hl-support hl-module sentence #$InferencePSC tv)))))))
        (dolist (placement (ignore-errors (clyc-tva-justification-placements justification)))
          (pushnew placement placements :test #'equal)))
      (if placements
          (mapcar (lambda (placement)
                    (make-hl-support hl-module sentence placement tv))
                  (nreverse placements))
          (list support)))))
;; (defun hl-verify-rtv (support) ...) -- present in original Cyc, not in LarKC
;; (defun hl-justify-rtv (support) ...) -- present in original Cyc, not in LarKC
;; (defun hl-forward-mt-combos-rtv (support) ...) -- present in original Cyc, not in LarKC
;; (defun hl-verify-minimize (support) ...) -- present in original Cyc, not in LarKC
;; (defun hl-verify-consistent (support) ...) -- present in original Cyc, not in LarKC
;; (defun hl-justify-consistent (support) ...) -- present in original Cyc, not in LarKC
;; (defun hl-verify-conceptually-related (support) ...) -- present in original Cyc, not in LarKC
;; [Clyc] Not in LarKC. RECONSTRUCTED 2026-12-29 from the server's stored
;; supports (countforms test fwdjoin1): a forward conclusion resting on
;; (:conceptually-related (#$conceptuallyRelated #$SubLQuoteFn #$ExpandSubLFn))
;; has that support stored in the microtheory of the fact,
;; #$UniversalVocabularyMt, with a deduction of its own whose one support is
;; the fact. ASSUMPTION for an inherited answer: the fact about the collection
;; and an :isa or :genls support for the step up to it.
(defun hl-justify-conceptually-related (support)
  (let* ((sentence (hl-support-sentence support))
         (a (second sentence))
         (b (third sentence))
         (found nil))
    (when (and (consp sentence) (= 3 (length sentence)) (fort-p a))
      (dolist (upper (cons a (remove a (union (ignore-errors (all-isa a))
                                              (and (ignore-errors (collection? a))
                                                   (ignore-errors (all-genls a)))))))
        (when (and (fort-p upper) (null found))
          (dolist (assertion (ignore-errors (gather-gaf-arg-index upper 1)))
            (when (and (null found)
                       (gaf-assertion? assertion)
                       (relevant-mt? (assertion-mt assertion))
                       (= 3 (length (gaf-formula assertion)))
                       (equal b (gaf-arg assertion 2))
                       (or (eq (gaf-predicate assertion) #$conceptuallyRelated)
                           (and (fort-p (gaf-predicate assertion))
                                (ignore-errors (genl-predicate? (gaf-predicate assertion)
                                                                #$conceptuallyRelated)))))
              (setf found
                    (if (eq upper a)
                        (list assertion)
                        (list assertion
                              (if (ignore-errors (isa? a upper))
                                  (make-hl-support :isa (list #$isa a upper))
                                  (make-hl-support :genls (list #$genls a upper)))))))))))
    found))

(defun hl-forward-mt-combos-conceptually-related (support)
  (destructuring-bind (hl-module sentence mt tv) support
    (declare (ignore mt))
    (let ((justification (ignore-errors (hl-justify-conceptually-related support))))
      (if (and justification (null (rest justification)) (assertion-p (first justification)))
          (list (make-hl-support hl-module sentence (assertion-mt (first justification)) tv))
          (list support)))))
;; (defun hl-verify-admit (support) ...) -- present in original Cyc, not in LarKC
;; (defun hl-forward-mt-combos-admit (support) ...) -- present in original Cyc, not in LarKC

(defun hl-justify-admit (support)
  (declare (ignore support))
  nil)

;; (defun hl-verify-admitted-argument (support) ...) -- present in original Cyc, not in LarKC
;; (defun hl-verify-admitted-sentence (support) ...) -- present in original Cyc, not in LarKC
;; (defun hl-verify-admitted-nat (support) ...) -- present in original Cyc, not in LarKC
;; (defun hl-forward-mt-combos-admitted-argument (support) ...) -- present in original Cyc, not in LarKC
;; (defun hl-forward-mt-combos-admitted-sentence (support) ...) -- present in original Cyc, not in LarKC
;; (defun hl-forward-mt-combos-admitted-nat (support) ...) -- present in original Cyc, not in LarKC
;; (defun hl-justify-reformulate (support) ...) -- present in original Cyc, not in LarKC
;; (defun hl-justify-assertion (support) ...) -- present in original Cyc, not in LarKC
;; (defun hl-verify-assertion (support) ...) -- present in original Cyc, not in LarKC
;; (defun hl-forward-mt-combos-assertion (support) ...) -- present in original Cyc, not in LarKC

;; (declareMacro "possibly-with-negated-truth") -- macro, present in original Cyc, not in LarKC

(defun hl-justify-sbhl (support)
  (destructuring-bind (hl-module literal mt tv) support
    (declare (ignore hl-module))
    (cond
      ((el-negation-p literal)
       (let ((new-literal (formula-arg1 literal :regularize))
             ;; [Clyc] was (missing-larkc 32094). RECONSTRUCTED 2027-01-01
             ;; (random scenarios iz13 and iz32: an assert whose forward
             ;; conclusion rests on a (#$not (#$isa X K)) support stopped
             ;; with that error): the negation is taken off the literal, so
             ;; the truth of the value is turned round and its strength kept.
             (new-tv (tv-from-truth-strength (if (eq (tv-truth tv) :true) :false :true)
                                             (tv-strength tv))))
         (destructuring-bind (predicate arg1 arg2) new-literal
           (with-inference-mt-relevance mt
             ;; [Clyc] 2027-01-01: the SBHL search for why a relation is
             ;; false reaches stripped code (1442). Then the facts are
             ;; found as WHY-NOT-ISA? and WHY-NOT-GENL? give them (the
             ;; chains up to two collections asserted disjoint, and that
             ;; fact), as HL-JUSTIFY-DISJOINTWITH does.
             (or (ignore-errors
                  (why-sbhl-relation? (get-sbhl-module predicate) arg1 arg2
                                      nil (support-tv-to-sbhl-tv new-tv) :assertion))
                 (ignore-errors
                  (loop for (fact) in (cond ((eq predicate #$isa) (why-not-isa? arg1 arg2))
                                            ((eq predicate #$genls) (why-not-genl? arg1 arg2)))
                        for assertion = (and (consp fact)
                                             (or (find-assertion-cycl fact) (find-gaf-any-mt fact)))
                        when assertion collect assertion)))))))
      ((el-formula-p literal)
       (destructuring-bind (predicate arg1 arg2) literal
         (with-inference-mt-relevance mt
           ;; [Clyc] 2026-12-29 (killcount-test.sh killsweep2, kill 85):
           ;; nothing justifies a #$genls relation that no longer holds.
           ;; A collection whose only type has been killed is no longer
           ;; known to be a collection, and neither system then answers a
           ;; #$genls question about it, though its #$genls facts are still
           ;; stored; the chain of links was given all the same, so a stored
           ;; support for such a relation was justified anew where the
           ;; server withdraws it with what rests on it (625 deductions).
           (unless (and (eq predicate #$genls)
                        (fort-p arg1) (fort-p arg2)
                        (not (ignore-errors (genl? arg1 arg2))))
             (why-sbhl-relation? (get-sbhl-module predicate) arg1 arg2
                                 nil (support-tv-to-sbhl-tv tv) :assertion))))))))

;; (defun hl-verify-isa (support) ...) -- present in original Cyc, not in LarKC
;; [Clyc] Not in LarKC. The SBHL justification is the same as for #$genls.
(defun hl-justify-isa (support)
  (if (member (literal-predicate (second support)) (list #$isa #$quotedIsa))
      (hl-justify-sbhl support)
      nil))
;; [Clyc] Not in LarKC. Written after HL-FORWARD-MT-COMBOS-GENLS below: an :isa
;; support made during forward inference (in #$InferencePSC) is replaced by one
;; support for each most general microtheory in which the isa path holds, so
;; that a forward conclusion is filed in the right microtheory.
(defun hl-forward-mt-combos-isa (support)
  (destructuring-bind (hl-module literal mt tv) support
    (let ((mts nil)
          (ans nil))
      (if (and (not (negated? literal))
               (eq (literal-predicate literal) #$isa))
          (setf mts (inference-max-floor-mts-of-isa-paths
                     (literal-arg1 literal) (literal-arg2 literal)))
          (setf mts (list mt)))
      (dolist (combo-mt mts)
        (push (make-hl-support hl-module literal combo-mt tv) ans))
      (nreverse ans))))
;; (defun justify-not-type-by-extent-known (term collection mt) ...) -- present in original Cyc, not in LarKC
(defun inference-max-floor-mts-of-isa-paths (spec genl)
  (if (first-order-naut? spec)
      nil
      (let* ((min-mt-sets (sbhl-min-mts-of-predicate-paths (get-sbhl-module #$isa) spec genl))
             (reduced-min-mt-sets (minimize-mt-sets-wrt-core min-mt-sets))
             (max-floor-mts (sbhl-max-floor-mts-of-paths reduced-min-mt-sets))
             (reduced-max-floor-mts (maximize-mts-wrt-core max-floor-mts)))
        reduced-max-floor-mts)))
;; (defun inference-max-floor-mts-of-quoted-isa-paths (spec genl) ...) -- present in original Cyc, not in LarKC
;; (defun gaf-axioms (sentence mt) ...) -- present in original Cyc, not in LarKC
;; (defun gaf-axioms-genl-mts (sentence mt) ...) -- present in original Cyc, not in LarKC
;; (defun symmetric-hl-pred? (pred) ...) -- present in original Cyc, not in LarKC
;; (defun hl-verify-genls (support) ...) -- present in original Cyc, not in LarKC

(defun hl-justify-genls (support)
  (destructuring-bind (hl-module literal mt tv) support
    (declare (ignore hl-module tv))
    (let ((predicate (literal-predicate literal)))
      (cond
        ((eq predicate #$nearestGenls)
         (missing-larkc 1314))
        ((eq predicate #$nearestGenlsOfType)
         (missing-larkc 1315))
        (t (or (hl-justify-sbhl support)
               (clyc-hl-justify-nat-genls support)))))))

;; [Clyc] NEW 2026-12-29 (killcount-test.sh killfam; the name
;; ANY-JUST-OF-NAT-GENL in genls.lisp has no body). A collection named by a
;; function term has no asserted #$genls links of its own: what it is a spec
;; of comes from the #$resultGenl of its function. The KB file justifies such
;; a stored support by the #$resultGenl fact, the #$genls chain from there
;; and the transitivity of #$genls, and this gives the same. Without it a
;; stored support of this kind could not be justified anew when its
;; justification went, and what rested on it was withdrawn (killing
;; #$TransitiveBinaryPredicate took the #$arityMax and #$arityMin facts of
;; three currency units with it; on the server it does not).
(defun clyc-nat-genls-justification-via (functor col genl tv)
  "The supports for a result of FUNCTOR being a spec of GENL by way of
(#$resultGenl FUNCTOR COL), or NIL."
  (let ((fact (find-gaf-any-mt (list #$resultGenl functor col))))
    (cond ((null fact) nil)
          ((eq col genl) (list fact))
          ((ignore-errors (genl? col genl))
           (let ((rest (ignore-errors
                        (why-sbhl-relation? (get-sbhl-module #$genls) col genl
                                            nil (support-tv-to-sbhl-tv tv) :assertion))))
             (when rest
               (remove-duplicates
                (append (list fact)
                        rest
                        (list (make-hl-support
                               :isa (list #$isa #$genls #$TransitiveBinaryPredicate)
                               #$UniversalVocabularyMt :true-def)))
                :test #'equal :from-end t)))))))

(defun clyc-hl-justify-nat-genls (support)
  (destructuring-bind (hl-module literal mt tv) support
    (declare (ignore hl-module))
    (when (and (el-formula-p literal)
               (eq (literal-predicate literal) #$genls)
               (length= literal 3))
      (let* ((spec (second literal))
             (genl (third literal))
             ;; Only a term that is not reified. A reified one (a NART)
             ;; has #$genls facts of its own, derived by the forward rule
             ;; from #$natFunction and #$resultGenl, and the server
             ;; justifies its stored supports by those alone: with that
             ;; rule unasserted it withdraws what rested on them
             ;; (countforms-test.sh unrule1).
             (naut (and (consp spec) spec))
             (functor (and (consp naut) (car naut))))
        (when (and (fort-p functor) (fort-p genl))
          (with-inference-mt-relevance mt
            (dolist (col (ignore-errors (pred-values-in-relevant-mts functor #$resultGenl nil)))
              (when (fort-p col)
                (let ((just (clyc-nat-genls-justification-via functor col genl tv)))
                  (when just
                    (return just)))))))))))

(defun hl-forward-mt-combos-genls (support)
  (destructuring-bind (hl-module literal mt tv) support
    (let ((mts nil)
          (ans nil))
      (if (not (negated? literal))
          (setf mts (inference-max-floor-mts-of-genls-paths
                     (literal-arg1 literal) (literal-arg2 literal)))
          (setf mts (list mt)))
      (dolist (combo-mt mts)
        (push (make-hl-support hl-module literal combo-mt tv) ans))
      (nreverse ans))))

(defun inference-max-floor-mts-of-genls-paths (spec genl)
  (if (first-order-naut? spec)
      (missing-larkc 5038)
      (let* ((min-mt-sets (sbhl-min-mts-of-predicate-paths (get-sbhl-module #$genls) spec genl))
             (reduced-min-mt-sets (minimize-mt-sets-wrt-core min-mt-sets))
             (max-floor-mts (sbhl-max-floor-mts-of-paths reduced-min-mt-sets))
             (reduced-max-floor-mts (maximize-mts-wrt-core max-floor-mts)))
        reduced-max-floor-mts)))

;; (defun hl-verify-disjointwith (support) ...) -- present in original Cyc, not in LarKC
(defun hl-justify-disjointwith (support) ; [Clyc] not in LarKC
  ;; [Clyc] 2026-12-30 (forms test apizero3): the SBHL search for the
  ;; justification of a disjointness reaches stripped code (missing-larkc
  ;; 1442). Then the facts are found another way, as the server gives them:
  ;; the #$genls chain from each side up to the two collections asserted
  ;; disjoint, and that fact.
  (or (ignore-errors (hl-justify-sbhl support))
      (ignore-errors
       (destructuring-bind (hl-module literal mt tv) support
         (declare (ignore hl-module tv))
         (unless (negated? literal)
           (let ((sentence (literal-atomic-sentence literal)))
             (with-inference-mt-relevance mt
               (loop for (fact) in (why-disjoint-collections (second sentence) (third sentence))
                     for assertion = (or (find-assertion-cycl fact) (find-gaf-any-mt fact))
                     when assertion collect assertion))))))))
;; (defun hl-forward-mt-combos-disjointwith (support) ...) -- present in original Cyc, not in LarKC
;; (defun hl-verify-genlmt (support) ...) -- present in original Cyc, not in LarKC
(defun hl-justify-genlmt (support) ; [Clyc] not in LarKC
  (hl-justify-sbhl support))
;; (defun hl-forward-mt-combos-genlmt (support) ...) -- present in original Cyc, not in LarKC
;; (defun hl-verify-genlpreds (support) ...) -- present in original Cyc, not in LarKC
(defun hl-justify-genlpreds (support) ; [Clyc] not in LarKC
  (hl-justify-sbhl support))
;; [Clyc] Not in LarKC. Written after HL-FORWARD-MT-COMBOS-GENLS. Without it a
;; :genlpreds support of a forward conclusion kept #$InferencePSC as its
;; microtheory; the KB stores none there (373 of its 427 are in
;; #$UniversalVocabularyMt), so a stored support was never found again and each
;; fact asserted again made a new one (steps test sampcount).
(defun hl-forward-mt-combos-genlpreds (support)
  (destructuring-bind (hl-module literal mt tv) support
    (let ((mts nil)
          (ans nil))
      (if (and (not (negated? literal))
               (member (literal-predicate literal) (list #$genlPreds #$genlInverse))
               (fort-p (literal-arg1 literal))
               (fort-p (literal-arg2 literal)))
          (setf mts (ignore-errors
                     (maximize-mts-wrt-core
                      (sbhl-max-floor-mts-of-paths
                       (minimize-mt-sets-wrt-core
                        (sbhl-min-mts-of-predicate-paths
                         (get-sbhl-module (literal-predicate literal))
                         (literal-arg1 literal) (literal-arg2 literal)))))))
          (setf mts (list mt)))
      (unless mts (setf mts (list mt)))
      (dolist (combo-mt mts)
        (push (make-hl-support hl-module literal combo-mt tv) ans))
      (nreverse ans))))
;; (defun hl-verify-negationpreds (support) ...) -- present in original Cyc, not in LarKC
;; [Clyc] Not in LarKC. RECONSTRUCTED 2026-12-29 from the server's stored
;; supports (countforms test fwdjoin2, line 21): the justification of
;; (:negationpreds (#$negationInverse A B)) or (.. (#$negationPreds A B)) is
;; the stored #$negationPreds or #$negationInverse fact together with the
;; #$genlPreds and #$genlInverse assertions that lead up to its two
;; predicates from A and from B, and nothing else. An odd number of
;; #$genlInverse steps (with a #$negationInverse fact counting as one) makes
;; the relation #$negationInverse, an even number #$negationPreds. The
;; shortest such chain is taken.
(defun clyc-pred-upward-paths (pred)
  "A hash table from (PREDICATE . PARITY) to the list of #$genlPreds and
#$genlInverse assertions leading there from PRED; PARITY is 1 after an odd
number of #$genlInverse steps."
  (let ((paths (make-hash-table :test #'equal))
        (frontier (list (cons pred 0))))
    (setf (gethash (cons pred 0) paths) :start)
    (loop while (and frontier (< (hash-table-count paths) 4000))
          do (let ((next nil))
               (dolist (state (reverse frontier))
                 (destructuring-bind (node . parity) state
                   (when (indexed-term-p node)
                     (dolist (link (list #$genlPreds #$genlInverse))
                       (dolist (assertion (ignore-errors (gather-gaf-arg-index node 1 link)))
                         (when (and (gaf-assertion? assertion)
                                    (eq :true (assertion-truth assertion))
                                    (relevant-mt? (assertion-mt assertion)))
                           (let ((key (cons (gaf-arg assertion 2)
                                            (if (eq link #$genlInverse) (- 1 parity) parity))))
                             (unless (gethash key paths)
                               (setf (gethash key paths) (cons assertion state))
                               (push key next)))))))))
               (setf frontier next)))
    paths))

(defun clyc-pred-upward-path (paths key)
  (let ((path nil))
    (loop for entry = (gethash key paths)
          while (consp entry)
          do (push (car entry) path)
             (setf key (cdr entry)))
    path))

(defun hl-justify-negationpreds (support)
  (destructuring-bind (hl-module sentence mt tv) support
    (declare (ignore hl-module tv mt))
    (when (and (consp sentence) (= 3 (length sentence))
               (member (first sentence) (list #$negationPreds #$negationInverse))
               (fort-p (second sentence)) (fort-p (third sentence)))
      (let* ((target (if (eq (first sentence) #$negationInverse) 1 0))
             (paths-a (clyc-pred-upward-paths (second sentence)))
             (paths-b (clyc-pred-upward-paths (third sentence)))
             (best nil) (best-length nil))
        (maphash
         (lambda (key-a entry-a)
           (declare (ignore entry-a))
           (destructuring-bind (p . parity-a) key-a
             (when (indexed-term-p p)
               (dolist (negation (list #$negationPreds #$negationInverse))
                 (dolist (place '(1 2))
                   (dolist (assertion (ignore-errors (gather-gaf-arg-index p place negation)))
                     (when (and (gaf-assertion? assertion)
                                (eq :true (assertion-truth assertion))
                                (relevant-mt? (assertion-mt assertion)))
                       (let* ((q (gaf-arg assertion (if (= place 1) 2 1)))
                              (parity-b (mod (- target parity-a
                                                (if (eq negation #$negationInverse) 1 0))
                                             2))
                              (key-b (cons q parity-b)))
                         (when (gethash key-b paths-b)
                           (let* ((path-a (clyc-pred-upward-path paths-a key-a))
                                  (path-b (clyc-pred-upward-path paths-b key-b))
                                  (length (+ (length path-a) (length path-b))))
                             (when (or (null best-length) (< length best-length))
                               (setf best-length length
                                     best (remove-duplicates
                                           (append path-a path-b (list assertion)))))))))))))))
         paths-a)
        best))))
;; (defun hl-forward-mt-combos-negationpreds (support) ...) -- present in original Cyc, not in LarKC
;; (defun hl-verify-time-sentence (support) ...) -- present in original Cyc, not in LarKC
;; (defun hl-true-mts-for-time-sentence (support) ...) -- present in original Cyc, not in LarKC
;; (defun hl-validate-time (support mt) ...) -- present in original Cyc, not in LarKC
;; (defun hl-justify-time-sentence (support) ...) -- present in original Cyc, not in LarKC
;; (defun hl-verify-asserted-arg1-binary-preds (support) ...) -- present in original Cyc, not in LarKC
;; (defun hl-justify-asserted-arg1-binary-preds (support) ...) -- present in original Cyc, not in LarKC
;; (defun hl-verify-shop-effect (support) ...) -- present in original Cyc, not in LarKC
;; (defun hl-justify-shop-effect (support) ...) -- present in original Cyc, not in LarKC
;; [Clyc] RECONSTRUCTED 2026-12-29 from the names and from what the server
;; does: a (:query <sentence> <mt>) support stands for a sentence answered as
;; a question of its own (a #$trueSentence literal); it is verified by asking
;; again and justified by the supports of the first answer.
(defun hl-justify-query-int (support sentence mt)
  (declare (ignore support))
  (let ((answers (ignore-errors
                  (new-cyc-query sentence mt '(:return :supports :max-number 1)))))
    (when (consp answers)
      (copy-list (first answers)))))

(defun hl-verify-query (support)
  (destructuring-bind (hl-module sentence mt tv) support
    (declare (ignore hl-module tv))
    (and (ignore-errors (new-cyc-query sentence mt '(:max-number 1))) t)))

(defun hl-justify-query (support)
  (destructuring-bind (hl-module sentence mt tv) support
    (declare (ignore hl-module tv))
    (hl-justify-query-int support sentence mt)))

(defun hl-forward-mt-combos-of-query (support)
  (list support))
;; (defun hl-verify-matrix-of-reaction-type (support) ...) -- present in original Cyc, not in LarKC
;; (defun hl-justify-matrix-of-reaction-type (support) ...) -- present in original Cyc, not in LarKC
;; (defun hl-forward-mt-combos-matrix-of-reaction-type (support) ...) -- present in original Cyc, not in LarKC
;; (defun hl-verify-parse-tree-relation (support) ...) -- present in original Cyc, not in LarKC
;; (defun hl-justify-parse-tree-relation (support) ...) -- present in original Cyc, not in LarKC

;;; Setup phase

(declare-defglobal '*hl-support-modules*)
(register-cyc-api-function 'hl-support-module-p '(object)
  "Return T iff OBJECT is an HL support module." nil '(booleanp))

(setup-hl-support-module :code '(:verify t))
(setup-hl-support-module :opaque '(:verify hl-verify-opaque))
(setup-hl-support-module :abduction '(:verify t))

(declare-defglobal '*bookkeeping-justification-assertion-mt*)
(note-mt-var '*bookkeeping-justification-assertion-mt* nil)
(note-globally-cached-function 'cached-find-assertion-cycl)

(setup-hl-support-module :bookkeeping
  '(:verify hl-verify-bookkeeping
    :justify hl-justify-bookkeeping
    :forward-mt-combos hl-forward-mt-combos-bookkeeping))
(setup-hl-support-module :defn
  '(:verify hl-verify-defn
    :justify hl-justify-defn
    :forward-mt-combos hl-forward-mt-combos-defn))
(setup-hl-support-module :elementof
  '(:verify hl-verify-elementof
    :forward-mt-combos hl-forward-mt-combos-elementof))
(setup-hl-support-module :subsetof
  '(:verify hl-verify-subsetof
    :forward-mt-combos hl-forward-mt-combos-subsetof))
(setup-hl-support-module :sibling-disjoint
  '(:verify hl-verify-sibling-disjoint
    :forward-mt-combos hl-forward-mt-combos-sibling-disjoint
    :justify hl-justify-sibling-disjoint))
(setup-hl-support-module :equality
  '(:verify hl-verify-equality
    :forward-mt-combos hl-forward-mt-combos-equality
    :validate hl-validate-equality
    :justify hl-justify-equality))
(setup-hl-support-module :eval
  '(:verify hl-verify-eval
    :justify hl-justify-eval))
(note-memoized-function 'max-floor-mts-where-arg-constraints-met)
(setup-hl-support-module :reflexive
  '(:verify hl-verify-reflexive
    :justify hl-justify-reflexive
    :validate hl-validate-reflexive
    :forward-mt-combos hl-forward-mt-combos-reflexive))
(setup-hl-support-module :reflexive-on
  '(:verify hl-verify-reflexive-on
    :justify hl-justify-reflexive-on
    :forward-mt-combos hl-forward-mt-combos-reflexive-on))
(setup-hl-support-module :transitivity
  '(:verify hl-verify-transitivity
    :forward-mt-combos hl-forward-mt-combos-transitivity
    :justify hl-justify-transitivity))
(setup-hl-support-module :contextual-transitivity
  '(:verify hl-verify-contextual-transitivity
    :forward-mt-combos hl-forward-mt-combos-transitivity
    :justify hl-justify-contextual-transitivity))
(setup-hl-support-module :tva
  '(:verify hl-verify-tva
    :justify hl-justify-tva
    :forward-mt-combos hl-forward-mt-combos-tva))
(setup-hl-support-module :rtv
  '(:verify hl-verify-rtv
    :justify hl-justify-rtv
    :forward-mt-combos hl-forward-mt-combos-rtv))
(setup-hl-support-module :minimize '(:verify hl-verify-minimize))
(setup-hl-support-module :consistent
  '(:verify hl-verify-consistent
    :justify hl-justify-consistent))
(setup-hl-support-module :conceptually-related
  '(:verify hl-verify-conceptually-related
    :forward-mt-combos hl-forward-mt-combos-conceptually-related
    :justify hl-justify-conceptually-related))
(setup-hl-support-module :admit
  '(:verify hl-verify-admit
    :forward-mt-combos hl-forward-mt-combos-admit
    :justify hl-justify-admit))
(setup-hl-support-module :reformulate '(:justify hl-justify-reformulate))
(setup-hl-support-module *assertion-support-module*
  '(:verify hl-verify-assertion
    :justify hl-justify-assertion
    :forward-mt-combos hl-forward-mt-combos-assertion))
(setup-hl-support-module :external nil)
(setup-hl-support-module :external-eval nil)
(setup-hl-support-module :isa
  '(:verify hl-verify-isa
    :justify hl-justify-isa
    :forward-mt-combos hl-forward-mt-combos-isa))
(setup-hl-support-module :genls
  '(:verify hl-verify-genls
    :justify hl-justify-genls
    :forward-mt-combos hl-forward-mt-combos-genls))
(setup-hl-support-module :disjointwith
  '(:verify hl-verify-disjointwith
    :forward-mt-combos hl-forward-mt-combos-disjointwith
    :justify hl-justify-disjointwith))
(setup-hl-support-module :genlmt
  '(:verify hl-verify-genlmt
    :justify hl-justify-genlmt
    :forward-mt-combos hl-forward-mt-combos-genlmt))
(setup-hl-support-module :genlpreds
  '(:verify hl-verify-genlpreds
    :forward-mt-combos hl-forward-mt-combos-genlpreds
    :justify hl-justify-genlpreds))
(setup-hl-support-module :negationpreds
  '(:verify hl-verify-negationpreds
    :forward-mt-combos hl-forward-mt-combos-negationpreds
    :justify hl-justify-negationpreds))
(setup-hl-support-module :time
  '(:verify hl-verify-time-sentence
    :forward-mt-combos hl-true-mts-for-time-sentence
    :validate hl-validate-time
    :justify hl-justify-time-sentence))
(setup-hl-support-module :asserted-arg1-binary-preds
  '(:verify hl-verify-asserted-arg1-binary-preds
    :justify hl-justify-asserted-arg1-binary-preds
    :forward-mt-combos nil))
(setup-hl-support-module :fcp
  '(:verify removal-fcp-verify
    :justify removal-fcp-justify
    :forward-mt-combos nil))
(setup-hl-support-module :shop-effect
  '(:verify hl-verify-shop-effect
    :justify hl-justify-shop-effect
    :forward-mt-combos nil))
(note-funcall-helper-function 'hl-verify-parse-tree-relation)
(note-funcall-helper-function 'hl-justify-parse-tree-relation)
(setup-hl-support-module :parse-tree
  '(:verify hl-verify-parse-tree-relation
    :justify hl-justify-parse-tree-relation))
(setup-hl-support-module :word-strings
  '(:verify hl-verify-word-strings
    :justify hl-justify-word-strings
    :forward-mt-combos hl-forward-mt-combos-word-strings))
(setup-hl-support-module :term-phrases
  '(:verify hl-verify-term-phrases
    :justify hl-justify-term-phrases
    :forward-mt-combos hl-forward-mt-combos-term-phrases))
(setup-hl-support-module :rkf-irrelevant-fort-cache
  '(:verify hl-verify-rkf-irrelevant-fort-cache
    :justify hl-justify-rkf-irrelevant-fort-cache
    :forward-mt-combos hl-forward-mt-combos-rkf-irrelevant-fort-cache))
(setup-hl-support-module :query
  '(:verify hl-verify-query :justify hl-justify-query
    :forward-mt-combos hl-forward-mt-combos-of-query))
(setup-hl-support-module :matrix-of-reaction-type
  '(:verify hl-verify-matrix-of-reaction-type
    :justify hl-justify-matrix-of-reaction-type
    :forward-mt-combos hl-forward-mt-combos-matrix-of-reaction-type))

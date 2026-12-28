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

;;;; [Clyc] New file, not a port. Functions of forward modules that
;;;; forward-modules.lisp registers and that had no body, so that a forward
;;;; rule was triggered only by a fact with the very predicate of its
;;;; antecedent (or by #$isa, #$genls and a spec-pred). Each is written after
;;;; its neighbours there and checked against the OpenCyc 4.0 server
;;;; (tools/tests/steps-test.sh fwdkinds).

(in-package :clyc)

(defun forward-rules-with-literal (pred sense)
  "The rules, in the relevant directions, with a SENSE literal of PRED."
  (let ((rules nil))
    (dolist (direction (relevant-directions))
      (do-predicate-rule-index (rule pred :sense sense :direction direction)
        (push rule rules)))
    (fast-delete-duplicates rules #'eq)))

(defun forward-rule-literals (rule sense test)
  "The SENSE literals of RULE that satisfy TEST."
  (let ((cnf (assertion-cnf rule)))
    (remove-if-not test (if (eq sense :neg) (neg-lits cnf) (pos-lits cnf)))))

;;; A symmetric predicate: (P a b) also triggers as (P b a).

(defun forward-symmetric-pos-expand-int (asent rule &optional boolean?)
  (forward-normal-pos-expand-int asent rule boolean?))

(defun forward-symmetric-pos-rule-filter (asent rule)
  (forward-symmetric-pos-expand-int asent rule t))

(defun forward-symmetric-pos-expand (asent rule)
  (let ((pred (atomic-sentence-predicate asent)))
    (when (= 2 (length (atomic-sentence-args asent)))
      (let ((swapped (list pred (atomic-sentence-arg2 asent) (atomic-sentence-arg1 asent)))
            (supports (list (make-hl-support :isa (list #$isa pred #$SymmetricBinaryPredicate)))))
        (dolist (examine-lit (forward-symmetric-pos-expand-int asent rule))
          (forward-module-callback swapped :pos examine-lit :neg rule supports)))))
  nil)

;;; (INV a b) with (#$genlInverse INV G) triggers a rule about G as (G b a).

(defun forward-genlinverse-pos-expand-int (asent rule &optional boolean?)
  (let* ((pred (atomic-sentence-predicate asent))
         (examine-lits
           (forward-rule-literals
            rule :neg
            (lambda (lit)
              (let ((rule-pred (atomic-sentence-predicate lit)))
                (and (fort-p rule-pred)
                     (not (hl-predicate-p rule-pred))
                     (= 2 (length (atomic-sentence-args lit)))
                     (ignore-errors (genl-inverse? pred rule-pred))))))))
    (if boolean? (sublisp-boolean examine-lits) examine-lits)))

(defun forward-genlinverse-pos-rule-filter (asent rule)
  (forward-genlinverse-pos-expand-int asent rule t))

(defun forward-genlinverse-pos-expand (asent rule)
  (let ((pred (atomic-sentence-predicate asent)))
    (when (= 2 (length (atomic-sentence-args asent)))
      (dolist (examine-lit (forward-genlinverse-pos-expand-int asent rule))
        (let ((genl (atomic-sentence-predicate examine-lit)))
          (forward-module-callback
           (list genl (atomic-sentence-arg2 asent) (atomic-sentence-arg1 asent))
           :pos examine-lit :neg rule
           (list (make-hl-support :genlpreds (list #$genlInverse pred genl))))))))
  nil)

;;; A false fact (#$not (P a b)) triggers a rule with (#$not (P ...)) in
;;; its antecedent.

(defun forward-normal-neg-rule-select (asent)
  (forward-rules-with-literal (atomic-sentence-predicate asent) :pos))

(defun forward-normal-neg-expand-int (asent rule &optional boolean?)
  (let* ((pred (atomic-sentence-predicate asent))
         (examine-lits (forward-rule-literals
                        rule :pos
                        (lambda (lit) (eq pred (atomic-sentence-predicate lit))))))
    (if boolean? (sublisp-boolean examine-lits) examine-lits)))

(defun forward-normal-neg-rule-filter (asent rule)
  (forward-normal-neg-expand-int asent rule t))

(defun forward-normal-neg-expand (asent rule)
  (dolist (examine-lit (forward-normal-neg-expand-int asent rule))
    (forward-module-callback asent :neg examine-lit :pos rule))
  nil)

;;; (#$not (#$isa a COL)) triggers a rule with (#$not (#$isa ?X S)) for COL
;;; and for each spec S of COL (what is no animal is no dog; steps-test.sh
;;; fwdnegfam). A rule about a genl of COL is not triggered, as on the server.

(defun forward-not-isa-rule-select (asent)
  (let ((col (atomic-sentence-arg2 asent))
        (rules nil))
    (when (fort-p col)
      (dolist (spec (adjoin col (ignore-errors (all-specs col))))
        (when (fort-p spec)
          (dolist (direction (relevant-directions))
            (do-isa-rule-index (rule spec :sense :pos :direction direction)
              (pushnew rule rules))))))
    rules))

(defun forward-not-isa-expand-int (asent rule &optional boolean?)
  (let* ((col (atomic-sentence-arg2 asent))
         (examine-lits (forward-rule-literals
                        rule :pos
                        (lambda (lit)
                          (and (eq #$isa (atomic-sentence-predicate lit))
                               (let ((lit-col (atomic-sentence-arg2 lit)))
                                 (or (eq col lit-col)
                                     (and (fort-p lit-col)
                                          (ignore-errors (genl? lit-col col))))))))))
    (if boolean? (sublisp-boolean examine-lits) examine-lits)))

(defun forward-not-isa-rule-filter (asent rule)
  (forward-not-isa-expand-int asent rule t))

(defun forward-not-isa-expand (asent rule)
  (let ((col (atomic-sentence-arg2 asent)))
    (dolist (examine-lit (forward-not-isa-expand-int asent rule))
      (let ((lit-col (atomic-sentence-arg2 examine-lit)))
        (if (eq col lit-col)
            (forward-module-callback asent :neg examine-lit :pos rule)
            (forward-module-callback (list #$isa (atomic-sentence-arg1 asent) lit-col)
                                     :neg examine-lit :pos rule
                                     (list (make-hl-support :genls (list #$genls lit-col col))))))))
  nil)

;;; A fact (P a) in MT triggers a rule with (#$ist MT (P ?X)) in its
;;; antecedent, and a false one a rule with (#$ist MT (#$not (P ?X))). The
;;; microtheory must be the fact's own: a fact in a genl microtheory of MT
;;; does not trigger on the server either (steps-test.sh fwdnegfam). The
;;; selection of the rules and the positive filter were there; the expand
;;; functions and the whole negative module had no body.

(defun forward-ist-trigger-mt ()
  "The microtheory of the fact being propagated; *mt* is the propagation one."
  (declare (special *forward-inference-gaf*))
  (if (and (boundp '*forward-inference-gaf*)
           (assertion-p *forward-inference-gaf*))
      (assertion-mt *forward-inference-gaf*)
      *mt*))

(defun forward-ist-pos-expand (asent rule)
  (dolist (examine-lit (forward-ist-pos-expand-int asent rule))
    (if (el-negation-p (literal-arg2 examine-lit))
        (forward-module-callback (list #$ist (forward-ist-trigger-mt) (list #$not asent)) :neg examine-lit :pos rule)
        (forward-module-callback (list #$ist (forward-ist-trigger-mt) asent) :pos examine-lit :neg rule)))
  nil)

(defun forward-ist-neg-rule-select (asent)
  (all-ist-predicate-forward-rules (atomic-sentence-predicate asent)))

(defun forward-ist-neg-expand-int (asent rule &optional boolean?)
  (let* ((pred (atomic-sentence-predicate asent))
         (cnf (assertion-cnf rule))
         (examine-lits
           (append
            ;; (#$ist MT (#$not (P ...))) in the antecedent
            (remove-if-not (lambda (lit)
                             (and (eq #$ist (atomic-sentence-predicate lit))
                                  (let ((sub (literal-arg2 lit)))
                                    (and (el-negation-p sub)
                                         (eq pred (literal-predicate sub))))))
                           (neg-lits cnf))
            ;; (#$not (#$ist MT (P ...))) in the antecedent
            (remove-if-not (lambda (lit)
                             (and (eq #$ist (atomic-sentence-predicate lit))
                                  (let ((sub (literal-arg2 lit)))
                                    (and (not (el-negation-p sub))
                                         (eq pred (literal-predicate sub))))))
                           (pos-lits cnf)))))
    (if boolean? (sublisp-boolean examine-lits) examine-lits)))

(defun forward-ist-neg-rule-filter (asent rule)
  (forward-ist-neg-expand-int asent rule t))

(defun forward-ist-neg-expand (asent rule)
  (dolist (examine-lit (forward-ist-neg-expand-int asent rule))
    (if (el-negation-p (literal-arg2 examine-lit))
        (forward-module-callback (list #$ist (forward-ist-trigger-mt) (list #$not asent)) :pos examine-lit :neg rule)
        (forward-module-callback (list #$ist (forward-ist-trigger-mt) asent) :neg examine-lit :pos rule)))
  nil)

;;; (#$quotedIsa a COL) triggers a rule about (#$quotedIsa ?X G) for a genl
;;; G of COL.

(defun forward-quoted-isa-rule-select (asent)
  (let ((col (atomic-sentence-arg2 asent))
        (rules nil))
    (when (fort-p col)
      (dolist (genl (forward-inference-all-genls col))
        (dolist (direction (relevant-directions))
          (do-quoted-isa-rule-index (rule genl :sense :neg :direction direction)
            (push rule rules)))))
    (fast-delete-duplicates rules #'eq)))

(defun forward-quoted-isa-expand-int (asent rule &optional boolean?)
  (let* ((col (atomic-sentence-arg2 asent))
         (examine-lits (forward-rule-literals
                        rule :neg
                        (lambda (lit)
                          (and (eq #$quotedIsa (atomic-sentence-predicate lit))
                               (fully-bound-p (atomic-sentence-arg2 lit))
                               (forward-inference-genl? col (atomic-sentence-arg2 lit)))))))
    (if boolean? (sublisp-boolean examine-lits) examine-lits)))

(defun forward-quoted-isa-rule-filter (asent rule)
  (forward-quoted-isa-expand-int asent rule t))

(defun forward-quoted-isa-expand (asent rule)
  (let ((term (atomic-sentence-arg1 asent))
        (col (atomic-sentence-arg2 asent)))
    (dolist (examine-lit (forward-quoted-isa-expand-int asent rule))
      (let ((genl (atomic-sentence-arg2 examine-lit)))
        (forward-module-callback (list #$quotedIsa term genl) :pos examine-lit :neg rule
                                 (if (eq genl col)
                                     nil
                                     (list (make-hl-support :genls (list #$genls col genl))))))))
  nil)

;;; (#$genlMt M1 M2) triggers a rule about (#$genlMt ?X G) for a genl
;;; microtheory G of M2. The selection and the filter were there.

(defun forward-genlmt-expand (asent rule)
  (let ((spec (atomic-sentence-arg1 asent))
        (mt (atomic-sentence-arg2 asent)))
    (dolist (examine-lit (forward-genlmt-expand-int asent rule))
      (let ((genl (atomic-sentence-arg2 examine-lit)))
        (forward-module-callback (list #$genlMt spec genl) :pos examine-lit :neg rule
                                 (if (equal genl mt)
                                     nil
                                     (list (make-hl-support :genlmt (list #$genlMt mt genl))))))))
  nil)

;;; A new function term triggers a rule with (#$termOfUnit ?N (F ...)).

(defun forward-term-of-unit-rule-select (asent)
  ;; A rule that names the function is filed under the function; one with a
  ;; variable there under #$termOfUnit.
  (let ((rules (forward-rules-with-literal #$termOfUnit :neg))
        (formula (atomic-sentence-arg2 asent)))
    (when (and (consp formula) (fort-p (first formula)))
      (let ((function (first formula)))
        (if (simple-indexed-term-p function)
            ;; the index iterator gives nothing for a function with a simple
            ;; index (a new one): take its rules from the list
            (dolist (assertion (simple-term-assertion-list function))
              (when (and (rule-assertion? assertion)
                         (member (assertion-direction assertion) (relevant-directions)))
                (push assertion rules)))
            (dolist (direction (relevant-directions))
              (do-function-rule-index (rule function :direction direction)
                (push rule rules))))))
    (fast-delete-duplicates rules #'eq)))

(defun forward-term-of-unit-expand-int (asent rule &optional boolean?)
  (let ((examine-lits (forward-rule-literals
                       rule :neg
                       (lambda (lit)
                         (and (eq #$termOfUnit (atomic-sentence-predicate lit))
                              (unify-possible asent lit))))))
    (if boolean? (sublisp-boolean examine-lits) examine-lits)))

(defun forward-term-of-unit-rule-filter (asent rule)
  (forward-term-of-unit-expand-int asent rule t))

(defun forward-term-of-unit-expand (asent rule)
  (dolist (examine-lit (forward-term-of-unit-expand-int asent rule))
    (forward-module-callback asent :pos examine-lit :neg rule))
  nil)

;;; Tests that the modules for negated facts call. They had no body, and an
;;; undefined one stopped every assertion of a false fact once propagation
;;; from negations was on.

(defun forward-unbound-pred-neg-required (asent)
  (declare (ignore asent))
  *unbound-rule-backchain-enabled*)

(defun forward-eval-exclusive-neg (asent)
  "As forward-eval-exclusive-pos: a negated literal of an evaluatable
predicate is not a trigger for other modules."
  (forward-eval-exclusive-pos asent))

(defun forward-eval-expand-neg (asent rule)
  (declare (ignore asent rule))
  nil)

(defun forward-eval-expand-pos (asent rule)
  (declare (ignore asent rule))
  nil)

;;; Second batch (steps-test.sh commkinds).

;;; (#$not (S a b)) for a symmetric S also triggers as (#$not (S b a)).

(defun forward-symmetric-neg-rule-select (asent)
  (forward-normal-neg-rule-select asent))

(defun forward-symmetric-neg-expand-int (asent rule &optional boolean?)
  (forward-normal-neg-expand-int asent rule boolean?))

(defun forward-symmetric-neg-rule-filter (asent rule)
  (forward-symmetric-neg-expand-int asent rule t))

(defun forward-symmetric-neg-expand (asent rule)
  (when (= 2 (length (atomic-sentence-args asent)))
    (let* ((pred (atomic-sentence-predicate asent))
           (swapped (list pred (atomic-sentence-arg2 asent) (atomic-sentence-arg1 asent)))
           (supports (list (make-hl-support :isa (list #$isa pred #$SymmetricBinaryPredicate)))))
      (dolist (examine-lit (forward-symmetric-neg-expand-int asent rule))
        (forward-module-callback swapped :neg examine-lit :pos rule supports))))
  nil)

;;; A fact of a commutative or partially commutative predicate triggers in
;;; every other order of its exchangeable arguments.

(defun forward-commutative-expand-int (asent rule rule-sense boolean?)
  (let* ((pred (atomic-sentence-predicate asent))
         (examine-lits (forward-rule-literals
                        rule rule-sense
                        (lambda (lit) (eq pred (atomic-sentence-predicate lit))))))
    (if boolean? (sublisp-boolean examine-lits) examine-lits)))

(defun forward-commutative-expand (asent rule sense)
  (let ((supports
          ;; [Clyc] 2026-12-27: the supports are made in the mt of the fact
          ;; that is propagating. Made in the propagation mt (#$InferencePSC)
          ;; they had no mt a conclusion could be placed in, so every
          ;; conclusion from another order of the arguments was dropped, and
          ;; a forward rule fired on a commutative fact only when the order
          ;; the fact is stored in happened to fit the rule (steps-test.sh
          ;; commkinds, a different count from run to run).
          (ignore-errors
           (let ((*mt* (if (assertion-p *forward-inference-gaf*)
                           (assertion-mt *forward-inference-gaf*)
                           *mt*)))
             (additional-predicate-commutativity-supports (atomic-sentence-predicate asent)))))
        (rule-sense (if (eq sense :pos) :neg :pos)))
    (dolist (permuted (commutative-asent-permutations asent))
      (unless (equal permuted asent)
        (dolist (examine-lit (forward-commutative-expand-int asent rule rule-sense nil))
          (forward-module-callback permuted sense examine-lit rule-sense rule supports)))))
  nil)

(defun forward-commutative-pos-rule-select (asent)
  (forward-rules-with-literal (atomic-sentence-predicate asent) :neg))
(defun forward-commutative-pos-expand-int (asent rule &optional boolean?)
  (forward-commutative-expand-int asent rule :neg boolean?))
(defun forward-commutative-pos-rule-filter (asent rule)
  (forward-commutative-pos-expand-int asent rule t))
(defun forward-commutative-pos-expand (asent rule)
  (forward-commutative-expand asent rule :pos))

(defun forward-commutative-neg-rule-select (asent)
  (forward-rules-with-literal (atomic-sentence-predicate asent) :pos))
(defun forward-commutative-neg-expand-int (asent rule &optional boolean?)
  (forward-commutative-expand-int asent rule :pos boolean?))
(defun forward-commutative-neg-rule-filter (asent rule)
  (forward-commutative-neg-expand-int asent rule t))
(defun forward-commutative-neg-expand (asent rule)
  (forward-commutative-expand asent rule :neg))

;;; A new function term (#$termOfUnit N (F ...)) triggers a rule with
;;; (#$natFunction ?N F) in its antecedent.

(defvar *clyc-result-types-by-rule?* t
  "[Clyc] T: a new function term gets all its result types from the KB's
forward rules, as on the server; NIL: from the #$termOfUnit hook, except
those that depend on an argument.")

(defun forward-nat-function-expand-int (asent rule &optional boolean?)
  (let* ((formula (atomic-sentence-arg2 asent))
         (functor (and (consp formula) (first formula)))
         (examine-lits (forward-rule-literals
                        rule :neg
                        (lambda (lit)
                          (and (eq #$natFunction (atomic-sentence-predicate lit))
                               (= 2 (length (atomic-sentence-args lit)))
                               ;; Only a rule that names the function. The
                               ;; KB's rules with a variable there are the
                               ;; ones that give a term its result types
                               ;; (#$resultIsa and the like); the
                               ;; #$termOfUnit hook does that, and leaves an
                               ;; ill-typed term untyped as the server does.
                               ;; [Clyc] 2026-12-26: but the rules for the
                               ;; types that depend on an argument
                               ;; (#$resultIsaArg, #$resultGenlArg) are run
                               ;; as rules: the server's conclusion stands
                               ;; in the microtheory the rule gives
                               ;; (#$BaseKB, not that of the #$resultIsaArg
                               ;; fact) and goes when the rule is removed
                               ;; (steps test fwdnat).
                               (or (eq functor (atomic-sentence-arg2 lit))
                                   (and (cyc-var? (atomic-sentence-arg2 lit))
                                        (or *clyc-result-types-by-rule?*
                                            (clyc-rule-has-nat-argument-literal? rule))
                                        (consp formula)
                                        ;; (an ill-typed term too: its
                                        ;; conclusions are refused when
                                        ;; they are drawn, but for the
                                        ;; decontextualized ones)
                                        (or *clyc-result-types-by-rule?*
                                            (naut-args-well-typed-anywhere? formula)))))))))
    (if boolean? (sublisp-boolean examine-lits) examine-lits)))

(defun clyc-rule-has-nat-argument-literal? (rule)
  (sublisp-boolean
   (forward-rule-literals
    rule :neg
    (lambda (lit) (eq #$natArgument (atomic-sentence-predicate lit))))))

(defun forward-nat-function-rule-select (asent)
  (remove-if-not (lambda (rule) (forward-nat-function-expand-int asent rule t))
                 (forward-rules-with-literal #$natFunction :neg)))

(defun forward-nat-function-rule-filter (asent rule)
  (forward-nat-function-expand-int asent rule t))

(defun forward-nat-function-expand (asent rule)
  (let* ((nart (atomic-sentence-arg1 asent))
         (formula (atomic-sentence-arg2 asent))
         (trigger (list #$natFunction nart (and (consp formula) (first formula)))))
    (dolist (examine-lit (forward-nat-function-expand-int asent rule))
      (forward-module-callback trigger :pos examine-lit :neg rule
                               ;; [Clyc] 2026-12-26: the server's support
                               ;; (was an :opaque one)
                               (list (make-hl-support :code *nat-function-code-rule*
                                                      #$BaseKB :true-mon)))))
  nil)

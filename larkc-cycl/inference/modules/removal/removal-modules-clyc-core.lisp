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

(in-package :clyc)

;;; [Clyc] Removal modules for predicates whose module files LarKC did not ship
;;; (removal-modules-ist, -true-sentence, -nearest-isa, -genlinverse,
;;; -negationpreds, -admitted-formula; see the MISSING-LARKC lines in
;;; clyc.asd) and for three lookups whose functions were stripped from files it
;;; did ship (#$natFunction, #$quotedIsa). Everything here is NEW, written from
;;; the meaning of each predicate and checked against the answer counts of the
;;; OpenCyc 4.0 server (tools/tests/queries4-*). They are simple: each computes
;;; its answers directly and gives one :opaque or SBHL support per answer.

(defparameter *clyc-core-module-cost* 2)

(defun removal-unify-and-add (asent values argnum support-module)
  "Add one answer for each of VALUES that unifies with argument ARGNUM of ASENT."
  (let ((arg (formula-arg asent argnum)))
    (dolist (value values)
      (let ((v-bindings (term-unify arg value t t)))
        (when v-bindings
          (removal-add-node (make-hl-support support-module (subst-bindings v-bindings asent))
                            v-bindings)))))
  nil)

(defun minimal-collections (cols)
  "The members of COLS that have no proper spec in COLS."
  (remove-if (lambda (col)
               (some (lambda (other)
                       (and (not (eq other col))
                            (genl? other col)
                            (not (genl? col other))))
                     cols))
             cols))

;;; #$nearestIsa, #$nearestGenls

(defun removal-nearest-isa-expand (asent &optional sense)
  (declare (ignore sense))
  (let ((term (atomic-sentence-arg1 asent)))
    (when (fort-p term)
      (removal-unify-and-add asent (minimal-collections (asserted-isa term)) 2 :isa)))
  nil)

(defun removal-nearest-genls-expand (asent &optional sense)
  (declare (ignore sense))
  (let ((col (atomic-sentence-arg1 asent)))
    (when (fort-p col)
      (removal-unify-and-add asent (minimal-collections (remove col (asserted-genls col))) 2 :genls)))
  nil)

;;; #$quotedIsa with the collection open

(defun all-quoted-isa (term &optional mt tv)
  "Every collection TERM is a quoted instance of: its asserted ones and their genls."
  (let ((result nil))
    (dolist (col (sbhl-asserted-true-links (get-sbhl-module #$quotedIsa) term mt))
      (dolist (genl (adjoin col (all-genls col mt tv)))
        (pushnew genl result)))
    (nreverse result)))

(defun removal-all-quoted-isa-expand (asent &optional sense)
  (declare (ignore sense))
  (let ((term (atomic-sentence-arg1 asent)))
    (when (fort-p term)
      (removal-unify-and-add asent (all-quoted-isa term) 2 :isa)))
  nil)

;;; #$genlInverse through the SBHL graph

(defun removal-genl-inverse-expand (asent &optional sense)
  (declare (ignore sense))
  (let ((arg1 (atomic-sentence-arg1 asent))
        (arg2 (atomic-sentence-arg2 asent)))
    (cond ((fort-p arg1)
           (removal-unify-and-add asent (all-genl-inverses arg1) 2 :genlpreds))
          ((fort-p arg2)
           (removal-unify-and-add asent (all-spec-inverses arg2) 1 :genlpreds))))
  nil)

;; #$negationPreds is left to the lookup modules: the server gives 4 answers for
;; (#$negationPreds #$isa ?X) where the SBHL closure has 122.

;;; #$natFunction with the function given. The module is declared in
;;; removal-modules-natfunction.lisp; its two functions were stripped.

(defun removal-nat-function-lookup-cost (asent &optional sense)
  (declare (ignore sense))
  (let ((functor (atomic-sentence-arg2 asent)))
    (if (fort-p functor)
        (length (narts-with-functor functor))
        0)))

(defun removal-nat-function-lookup-expand (asent &optional sense)
  (declare (ignore sense))
  (let ((functor (atomic-sentence-arg2 asent)))
    (when (fort-p functor)
      (removal-unify-and-add asent (narts-with-functor functor) 1 :opaque)))
  nil)

;;; #$admittedArgument

(defun removal-admitted-argument-check-expand (asent &optional sense)
  (declare (ignore sense))
  (destructuring-bind (term argnum relation) (formula-args asent)
    (when (and (integerp argnum)
               (fort-p relation)
               (ignore-errors (relation-arg-ok? relation term argnum *mt*)))
      (removal-add-node (make-hl-support :opaque asent))))
  nil)

;;; Sentence-valued predicates. The sentence argument is asked as a query of
;;; its own. Only an atomic sentence is handled, through REMOVAL-ASK.

(defun removal-recursive-ask (sentence mt)
  "A list of (BINDINGS SUPPORTS) for the atomic SENTENCE asked in MT."
  (when (and (el-formula-p sentence)
             (fort-p (formula-arg0 sentence))
             (predicate? (formula-arg0 sentence)))
    (ignore-errors (removal-ask sentence mt))))

(defun removal-known-sentence-expand (asent &optional sense)
  (declare (ignore sense))
  (dolist (result (removal-recursive-ask (atomic-sentence-arg1 asent) *mt*))
    (destructuring-bind (v-bindings supports) result
      (removal-add-node (make-hl-support :opaque (subst-bindings v-bindings asent))
                        v-bindings supports)))
  nil)

(defun removal-unknown-sentence-expand (asent &optional sense)
  (declare (ignore sense))
  (unless (removal-recursive-ask (atomic-sentence-arg1 asent) *mt*)
    (removal-add-node (make-hl-support :opaque asent)))
  nil)

;; (#$ist <mt> <sentence>) inside a larger query. With the microtheory given
;; the sentence is asked there. With it open, the sentence is asked with every
;; microtheory in view and each answer is credited to the microtheory of its
;; support: an assertion's own, or for an #$isa or #$genls answer the most
;; general microtheories in which the path holds.
(defun removal-ist-support-mts (bound-sentence supports)
  (let ((support (first supports)))
    (cond ((assertion-p support)
           (list (assertion-mt support)))
          ((and (consp bound-sentence)
                (eq (formula-arg0 bound-sentence) #$isa))
           (inference-max-floor-mts-of-isa-paths (formula-arg1 bound-sentence)
                                                 (formula-arg2 bound-sentence)))
          ((and (consp bound-sentence)
                (eq (formula-arg0 bound-sentence) #$genls))
           (inference-max-floor-mts-of-genls-paths (formula-arg1 bound-sentence)
                                                   (formula-arg2 bound-sentence)))
          (t nil))))

(defun removal-ist-expand (asent &optional sense)
  (declare (ignore sense))
  (let ((mt-arg (atomic-sentence-arg1 asent))
        (sentence (atomic-sentence-arg2 asent)))
    (if (hlmt-p mt-arg)
        (dolist (result (removal-recursive-ask sentence mt-arg))
          (destructuring-bind (v-bindings supports) result
            (removal-add-node (make-hl-support :opaque (subst-bindings v-bindings asent))
                              v-bindings supports)))
        (dolist (result (removal-recursive-ask sentence #$EverythingPSC))
          (destructuring-bind (v-bindings supports) result
            (let ((bound-sentence (subst-bindings v-bindings sentence)))
              (dolist (mt (removal-ist-support-mts bound-sentence supports))
                (let ((mt-bindings (term-unify mt-arg mt t t)))
                  (when mt-bindings
                    (let ((all-bindings (append (remove-if (lambda (b) (eq (car b) t)) mt-bindings)
                                                v-bindings)))
                      (removal-add-node
                       (make-hl-support :opaque (list #$ist mt bound-sentence))
                       all-bindings supports))))))))))
  nil)

(toplevel
  (inference-removal-module :removal-nearest-isa
    (list :sense :pos :predicate #$nearestIsa
          :required-pattern (list #$nearestIsa :fort :anything)
          :cost-expression '*clyc-core-module-cost*
          :expand 'removal-nearest-isa-expand
          :documentation "(#$nearestIsa <fort> <anything>)"
          :example "(#$nearestIsa #$PlanetMars ?X)"))
  (inference-removal-module :removal-nearest-genls
    (list :sense :pos :predicate #$nearestGenls
          :required-pattern (list #$nearestGenls :fort :anything)
          :cost-expression '*clyc-core-module-cost*
          :expand 'removal-nearest-genls-expand
          :documentation "(#$nearestGenls <fort> <anything>)"
          :example "(#$nearestGenls #$Dog ?X)"))
  (inference-removal-module :removal-all-quoted-isa
    (list :sense :pos :predicate #$quotedIsa
          :required-pattern (list #$quotedIsa :fort :not-fully-bound)
          :cost-expression '*clyc-core-module-cost*
          :expand 'removal-all-quoted-isa-expand
          :documentation "(#$quotedIsa <fort> <not fully bound>)"
          :example "(#$quotedIsa #$Dog ?X)"))
  (inference-removal-module :removal-genl-inverse-all
    (list :sense :pos :predicate #$genlInverse
          :required-pattern (list :or
                                  (list #$genlInverse :fort :not-fully-bound)
                                  (list #$genlInverse :not-fully-bound :fort))
          :cost-expression '*clyc-core-module-cost*
          :expand 'removal-genl-inverse-expand
          :documentation "(#$genlInverse <fort> <not fully bound>) or the reverse"
          :example "(#$genlInverse ?X #$genls)"))
  (inference-removal-module :removal-admitted-argument-check
    (list :sense :pos :predicate #$admittedArgument
          :required-pattern (list #$admittedArgument :fully-bound :fully-bound :fort)
          :cost-expression '*clyc-core-module-cost*
          :expand 'removal-admitted-argument-check-expand
          :documentation "(#$admittedArgument <term> <argnum> <relation>)"
          :example "(#$admittedArgument #$PlanetMars 1 #$isa)"))
  (inference-removal-module :removal-known-sentence
    (list :sense :pos :predicate #$knownSentence
          :required-pattern (list #$knownSentence :anything)
          :cost-expression '*clyc-core-module-cost*
          :expand 'removal-known-sentence-expand
          :documentation "(#$knownSentence <atomic sentence>)"
          :example "(#$knownSentence (#$isa #$PlanetMars #$Planet))"))
  (inference-removal-module :removal-unknown-sentence
    (list :sense :pos :predicate #$unknownSentence
          :required-pattern (list #$unknownSentence :fully-bound)
          :cost-expression '*clyc-core-module-cost*
          :expand 'removal-unknown-sentence-expand
          :documentation "(#$unknownSentence <closed atomic sentence>)"
          :example "(#$unknownSentence (#$isa #$PlanetMars #$Dog))"))
  (inference-removal-module :removal-ist
    (list :sense :pos :predicate #$ist
          :required-pattern (list #$ist :anything :anything)
          :cost-expression '*clyc-core-module-cost*
          :expand 'removal-ist-expand
          :documentation "(#$ist <mt or variable> <atomic sentence>)"
          :example "(#$ist ?MT (#$isa #$PlanetMars #$Planet))")))

;; A sentence-valued literal waits until the variables in it are bound by the
;; rest of the query; #$unknownSentence must, and for the others it is cheaper.
(toplevel
  (inference-preference-module :unknown-sentence-delay-until-closed
    (list :sense :pos
          :predicate #$unknownSentence
          :required-pattern (list #$unknownSentence :not-fully-bound)
          :preference-level :disallowed))
  (inference-preference-module :known-sentence-delay-until-closed
    (list :sense :pos
          :predicate #$knownSentence
          :required-pattern (list #$knownSentence :not-fully-bound)
          :preference-level :dispreferred)))

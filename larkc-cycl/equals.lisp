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

;; Functions — following declare_equals_file() ordering

;; (defun all-equals (obj &optional mt tv) ...) -- active declareFunction, no body

(defun equals? (obj1 obj2 &optional mt tv)
  "[Cyc] Test whether OBJ1 and OBJ2 are equal."
  (or (equal obj1 obj2)
      (cond
        ((fort-p obj1)
         (if (fort-p obj2)
             (equal-forts? obj1 obj2 mt tv)
             (equal-fort? obj1 obj2 mt tv)))
        ((fort-p obj2)
         (equal-fort? obj2 obj1 mt tv))
        (t nil))))

;; (defun why-equals (obj1 obj2 &optional mt tv) ...) -- active declareFunction, no body

(defun equal-fort? (fort non-fort &optional mt tv)
  "[Cyc] Check if FORT is equal to NON-FORT."
  (let ((ans nil))
    (when (and *perform-equals-unification*
               (not (meta-variable-p non-fort))
               (some-equality-assertions? fort))
      (setf ans (gt-predicate-relation-p #$equals fort non-fort mt tv)))
    ans))

(defun equal-forts? (fort1 fort2 &optional mt tv)
  "[Cyc] Check if FORT1 is equal to FORT2."
  (let ((ans nil))
    (when (and *perform-equals-unification*
               (some-equality-assertions-somewhere? fort1)
               (some-equality-assertions-somewhere? fort2)
               (some-equality-assertions? fort1)
               (some-equality-assertions? fort2))
      (setf ans (gt-predicate-relation-p #$equals fort1 fort2 mt tv)))
    ans))

;; (defun max-floor-mts-where-equals (obj1 obj2) ...) -- active declareFunction, no body
;; (defun max-floor-mts-where-equals-fort (fort non-fort) ...) -- active declareFunction, no body
;; (defun max-floor-mts-where-equals-non-forts (obj1 obj2) ...) -- active declareFunction, no body
;; (defun equal-everywhere? (obj1 obj2) ...) -- active declareFunction, no body
;; (defun equal-somewhere? (obj1 obj2) ...) -- active declareFunction, no body
;; (defun direct-rewrite-of? (fort1 fort2 &optional mt) ...) -- active declareFunction, no body
;; (defun any-direct-rewrite-of? (fort1 fort2 &optional mt) ...) -- active declareFunction, no body
;; (defun simplest-forts-wrt-rewrite (fort &optional mt) ...) -- active declareFunction, no body

;; [Clyc] NEW, in place of the bodiless ALL-EQUALS and DIRECT-REWRITE-OF?. The
;; OpenCyc 4.0 server takes the two terms of a (#$rewriteOf A B) assertion to
;; be equal: (#$equals #$CatholicismMt ?X) gives both #$CatholicismMt and
;; (#$MtOfBeliefSystemFn #$Catholicism), and #$different of the two is false.
;; An asserted (#$equals A B) is not used that way there.
(defun rewrite-equal-terms (v-term)
  "[Clyc] The other terms that #$rewriteOf assertions, in any microtheory, make
equal to V-TERM; function terms are given as formulas."
  (let ((start (if (consp v-term) (or (find-nart v-term) v-term) v-term)))
    (when (fort-p start)
      (let ((seen (list start))
            (queue (list start))
            (*mt* #$EverythingPSC)
            (*relevant-mt-function* #'relevant-mt-is-everything))
        (loop while queue
              do (let ((fort (pop queue)))
                   (dolist (pair '((1 . 2) (2 . 1)))
                     (dolist (assertion (gather-gaf-arg-index fort (car pair) #$rewriteOf))
                       (when (and (valid-assertion assertion)
                                  (eq :true (assertion-truth assertion)))
                         (let ((other (gaf-arg assertion (cdr pair))))
                           (unless (member other seen :test #'equal)
                             (push other seen)
                             (when (fort-p other) (push other queue)))))))))
        (mapcar #'nart-expand (remove start seen))))))

(defun rewrite-equal? (term1 term2)
  (and (member (nart-expand term2) (rewrite-equal-terms term1) :test #'equal) t))

(defun different? (objects &optional unknown-value)
  (let ((result t)
        (failure? nil))
    (do ((object (first objects) (first other-objects))
         (other-objects (rest objects) (rest other-objects)))
        ((or failure? (null other-objects))
         result)
      (unless failure?
        (dolist (other-object other-objects)
          (when failure? (return))
          (let ((different (different?-binary object other-object unknown-value)))
            (cond
              ((eq different unknown-value)
               (setf failure? t)
               (setf result unknown-value))
              ((null different)
               (setf failure? t)
               (setf result nil)))))))))

(defun asserted-equal? (obj1 obj2)
  "[Clyc] Do true #$equals facts in view, taken either way round and one after
another, make OBJ1 and OBJ2 equal?"
  (and (member (nart-expand obj2) (asserted-equal-terms obj1) :test #'equal)
       t))

;; [Clyc] 2026-12-28, steps test cachefam: on the server a fact of any spec
;; predicate of #$equals states an equality ((s e1 e3) with (#$genlPreds s
;; #$equals) makes (#$equals e1 e3) and (#$equals e3 e1) true and
;; (#$different e1 e3) false). #$rewriteOf is one such predicate, which is
;; what REWRITE-EQUAL-TERMS found earlier from the outside; the server keeps
;; the spec predicates of #$equals in its SBHL caches for this.
(defun clyc-equality-predicates ()
  "[Clyc] #$equals and its spec predicates and spec inverses in view."
  (let ((specs (ignore-errors (all-spec-preds #$equals)))
        (inverses (ignore-errors (all-spec-inverses #$equals))))
    (cons #$equals (remove #$equals (union specs inverses :test #'eq)))))

(defun asserted-equal-terms-direct (v-term)
  "[Clyc] The terms that a true fact in view of #$equals, or of a spec predicate
of #$equals, pairs with V-TERM."
  (let ((result nil)
        (v-term (let ((nart (and (consp v-term) (ignore-errors (find-nart v-term)))))
                  (or nart v-term))))
    (when (fort-p v-term)
      (dolist (pred (clyc-equality-predicates))
        (dolist (pair '((1 . 2) (2 . 1)))
          (dolist (assertion (ignore-errors (gather-gaf-arg-index v-term (car pair) pred)))
            (when (and (valid-assertion assertion)
                       (eq :true (assertion-truth assertion))
                       (= (length (gaf-formula assertion)) 3)
                       (relevant-mt? (assertion-mt assertion)))
              (pushnew (nart-expand (gaf-arg assertion (cdr pair))) result :test #'equal))))))
    result))

(defun asserted-equal-terms (v-term)
  "[Clyc] The terms that true #$equals facts in view make equal to V-TERM,
through any number of them: the server answers (#$equals ?X a) with c after
(#$equals a b) and (#$equals b c) (steps-test.sh eqscen). V-TERM itself is not
among them."
  (let* ((start (nart-expand v-term))
         (seen (list start))
         (queue (list v-term)))
    (loop while (and queue (< (length seen) 500))
          do (let ((term (pop queue)))
               ;; [Clyc] 2026-12-28: #$rewriteOf facts as well, see ALL-EQUAL-TERMS
               (dolist (other (append (asserted-equal-terms-direct term)
                                      (ignore-errors (rewrite-equal-terms term))))
                 (unless (member other seen :test #'equal)
                   (push other seen)
                   (push other queue)))))
    (remove start seen :test #'equal)))

;; [Clyc] NEW 2026-12-28. The server takes #$equals facts and #$rewriteOf
;; facts as one relation: after (rewriteOf j i), (rewriteOf i a), (equals j h),
;; (rewriteOf b h) and (rewriteOf b f), (#$equals f ?X) gives a, i, h, j and b
;; (steps test rwscen).
(defun all-equal-terms (v-term)
  "[Clyc] The terms that #$equals facts in view and #$rewriteOf facts make
equal to V-TERM, through any number of either. V-TERM itself is not among them."
  (let* ((start (nart-expand v-term))
         (seen (list start))
         (queue (list v-term)))
    (loop while (and queue (< (length seen) 500))
          do (let ((term (pop queue)))
               (dolist (other (append (asserted-equal-terms-direct term)
                                      (ignore-errors (rewrite-equal-terms term))))
                 (unless (member other seen :test #'equal)
                   (push other seen)
                   (push other queue)))))
    (remove start seen :test #'equal)))

(defun different?-binary (obj1 obj2 &optional unknown-value)
  (cond
    ((term-unify obj1 obj2) nil)
    ((rewrite-equal? obj1 obj2) nil) ; [Clyc] see REWRITE-EQUAL-TERMS
    ;; [Clyc] nor are two terms different that an #$equals fact in view makes
    ;; equal (eqfam): the server denies (#$different A B) and
    ;; (#$not (#$equals A B)) after (#$equals A B) is asserted
    ((asserted-equal? obj1 obj2) nil)
    ((and (subl-strict-atomic-term-p obj1)
          (subl-strict-atomic-term-p obj2))
     t)
    ((and (unique-names-assumption-applicable-to-term? obj1)
          (unique-names-assumption-applicable-to-term? obj2))
     t)
    ;; missing-larkc 29996 (likely asserted-different?): not reconstructed.
    ;; [Clyc] was missing-larkc 29998: see DIFFERENT-BY-DISJOINTNESS?.
    ((different-by-disjointness? obj1 obj2) t)
    (t unknown-value)))

;; [Clyc] RECONSTRUCTED (no body in LarKC) from the server's answers for terms
;; exempt from the unique names assumption: (#$different
;; #$ThePrototypicalUnitOfFlowRate #$Centime-France), (#$different #$TheUser
;; #$ThisInference) and (#$different #$ThePrototypicalNonNumericQuantitySlot 5)
;; are true, (#$different #$TheContactLocationType #$ICareCard) and
;; (#$different #$ThePrototypicalEventQualifyingFunction
;; #$ManagerTypeOfOrganizationTypeFn) are not. The first three pairs are
;; instances of disjoint collections (answers test sampandn).
(defun different-by-disjointness? (obj1 obj2)
  (flet ((collections (obj)
           (cond ((fort-p obj)
                  (and (fboundp 'minimal-collections)
                       (ignore-errors (funcall 'minimal-collections (asserted-isa obj)))))
                 ((integerp obj) (list #$Integer))
                 ((numberp obj) (list #$RealNumber))
                 ((stringp obj) (list #$CharacterString))
                 ;; [Clyc] 2026-12-30: a function term that is not stored
                 ;; has the types its function gives it, and (#$TheFn C) is
                 ;; a C. The server calls (#$YearFn 2000) and (#$Meter 5)
                 ;; different from #$SecondsSince1970-Indexical, and
                 ;; (#$JuvenileFn #$Dog) from (#$TheFn #$Dog).
                 ((and (consp obj) (eq (car obj) #$TheFn) (fort-p (second obj)))
                  (list (second obj)))
                 ((and (consp obj) (fort-p (car obj)) (fboundp 'isa))
                  (remove-if-not #'fort-p (ignore-errors (funcall 'isa obj)))))))
    (let ((isas-1 (collections obj1))
          (isas-2 (collections obj2)))
      (and (or (fort-p obj1) (fort-p obj2) (consp obj1) (consp obj2))
           (or (some (lambda (col-1)
                       (some (lambda (col-2) (ignore-errors (disjoint-with? col-1 col-2))) isas-2))
                     isas-1)
               ;; [Clyc] 2026-12-30: a number or string that the definition
               ;; of one of the other term's collections rejects is not that
               ;; term: 2.5 is different from a term that is a
               ;; #$PositiveInteger. (The server also calls 5 different from
               ;; such a term, which does not follow; not copied.)
               (flet ((rejected? (atom isas)
                        (and (or (numberp atom) (stringp atom))
                             (some (lambda (col)
                                     (ignore-errors (defns-reject? col atom)))
                                   isas))))
                 (or (rejected? obj1 isas-2) (rejected? obj2 isas-1))))
           t))))

;; (defun asserted-different? (obj1 obj2) ...) -- active declareFunction, no body
;; (defun find-different-assertion (obj1 obj2) ...) -- active declareFunction, no body
;; (defun different-by-disjointness? (obj1 obj2) ...) -- active declareFunction, no body
;; (defun different-by-disjointness?-rep-unrep (obj1 obj2) ...) -- active declareFunction, no body

(defun why-different (objects)
  (let ((justification nil)
        (failure? nil))
    (do ((object (first objects) (first other-objects))
         (other-objects (rest objects) (rest other-objects)))
        ((or failure? (null other-objects))
         (fast-delete-duplicates justification #'equal))
      (unless failure?
        (dolist (other-object other-objects)
          (when failure? (return))
          (let ((binary-justification (why-different-binary object other-object)))
            (if binary-justification
                (setf justification (nconc justification binary-justification))
                (progn
                  (setf justification nil)
                  (setf failure? t)))))))))

(defun why-different-binary (obj1 obj2)
  (cond
    ((term-unify obj1 obj2) nil)
    ((rewrite-equal? obj1 obj2) nil) ; [Clyc] see REWRITE-EQUAL-TERMS
    ((and (subl-strict-atomic-term-p obj1)
          (subl-strict-atomic-term-p obj2))
     (let ((support (make-hl-support :opaque (make-binary-formula #$different obj1 obj2))))
       (list support)))
    ((and (unique-names-assumption-applicable-to-term? obj1)
          (unique-names-assumption-applicable-to-term? obj2))
     (let ((support (make-hl-support :opaque (make-binary-formula #$different obj1 obj2))))
       (list support)))
    ;; missing-larkc 29997 (likely asserted-different?) and 30003 (likely
    ;; why-asserted-different): not reconstructed.
    ;; [Clyc] was missing-larkc 29999 and 30004 (different-by-disjointness?
    ;; and its justification). RECONSTRUCTED from the server's answers for
    ;; terms exempt from the unique names assumption: (#$different
    ;; #$ThePrototypicalUnitOfFlowRate #$Centime-France) is true and
    ;; (#$different #$TheContactLocationType #$ICareCard) is not; the first
    ;; pair are instances of disjoint collections (answers test sampandn).
    ((different-by-disjointness? obj1 obj2)
     (list (make-hl-support :opaque (make-binary-formula #$different obj1 obj2))))
    (t nil)))

;; (defun why-asserted-different (obj1 obj2) ...) -- active declareFunction, no body
;; (defun why-different-by-disjointness (obj1 obj2) ...) -- active declareFunction, no body
;; (defun why-different-by-disjointness-rep-unrep (obj1 obj2) ...) -- active declareFunction, no body

(defun unique-names-assumption-applicable-to-term? (v-term)
  "[Cyc] Return whether the Unique Names Assumption applies to TERM."
  (if (valid-constant? #$TermExemptFromUniqueNamesAssumption)
      ;; missing-larkc 7013 — likely isa? check whether v-term is an instance
      ;; of #$TermExemptFromUniqueNamesAssumption; UNA applies if NOT exempt
      ;; [Clyc] RECONSTRUCTED as the comment above describes.
      ;; The KB's exempt terms are quoted instances (#$TheContactLocationType,
      ;; the #$ThePrototypical... constants): the server does not say
      ;; (#$different #$TheContactLocationType #$ICareCard) (answers test
      ;; sampandn).
      (not (and (fort-p v-term)
                (or (isa? v-term #$TermExemptFromUniqueNamesAssumption)
                    (ignore-errors (quoted-isa? v-term #$TermExemptFromUniqueNamesAssumption)))))
      (not (inference-indeterminate-term? v-term))))

(defun unique-names-assumption-applicable-to-all-args? (formula)
  "[Cyc] Return t iff the UNA is applicable to all arguments of FORMULA."
  (let ((failure? nil))
    (dolist (arg (formula-args formula :ignore))
      (when failure? (return))
      (unless (unique-names-assumption-applicable-to-term? arg)
        (setf failure? t)))
    (not failure?)))

(defun unique-names-assumption-applicable-to-all-args-except? (formula argnum)
  "[Cyc] Return t iff the UNA is applicable to all arguments of FORMULA except the ARGNUMth argument.
The UNA may or may not be applicable to the ARGNUMth argument; this function is agnostic."
  (let ((failure? nil)
        (n 0))
    (dolist (arg (formula-args formula :ignore))
      (when failure? (return))
      (incf n)
      (unless (or (eql n argnum)
                  (unique-names-assumption-applicable-to-term? arg))
        (setf failure? t)))
    (not failure?)))

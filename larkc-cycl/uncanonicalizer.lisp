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

;; TODO - nothing else in the java accesses this at all?  Imports, but not actually accesses vars etc

(in-package :clyc)

;; Macro (declare section)

;; Reconstructed from Internal Constants:
;;   $list0 = arglist (CNF &BODY BODY)
;;   $sym1$CLET, $list2 = ((*UNUNIQUIFIED-EL-VARS* (NEW-DICTIONARY))),
;;   $sym3$CDOLIST, $sym4$VAR, $sym5$CLAUSE-VARIABLES,
;;   $list6 = ((REMEMBER-UNUNIQUIFIED-EL-VAR VAR VAR))
(defmacro remembering-ununiquified-el-vars (cnf &body body)
  `(let ((*ununiquified-el-vars* (make-hash-table)))
     (dolist (var (clause-variables ,cnf))
       (remember-ununiquified-el-var var var))
     ,@body))

;; Variables (init section)

(defparameter *ununiquified-el-vars* nil
  "[Cyc] A dictionary of the variables in the formula being uncanonicalized.  May change as variables are ununiquified.")

(defparameter *cache-el-formula?* nil
  "[Cyc] should the uncanonicalizer cache the el formula it computes for each assertion?")

(deflexical *potentially-interestingly-uncanonicalizable-tense-terms*
    (list #$IntervalEndedByFn #$IntervalStartedByFn)
  "[Cyc] extend this as necessary")

(defparameter *retain-leading-universals* nil
  "[Cyc] variables whose leading universal quantification should be retained?")

(defparameter *vars-to-universalize* nil
  "[Cyc] A list of all variables that are universally quantified")

(defparameter *universal-vars-to-skolem* nil
  "[Cyc] A hash table to store free-variables and the skolem functions that reference them")

(defparameter *uncanonicalizer-dnf-threshold* 5
  "[Cyc] max number of conjuncts that will be attempted to put in dnf during uncanonicalization")

(deflexical *default-skolem-vars* '(?X ?Y ?Z ?A ?B ?C ?D ?E)
  "[Cyc] A list of variables to use for zero-arity skolems")

;; Functions (declare section) — ALL commented out in Java, no bodies

;; assertion-el-formula-memoized is a state-dependent memoized function (defun-memoized pattern).
;; The body (assertion-el-formula-memoized-internal) is stripped, so the group is stubs:
;;   assertion-el-formula-memoized-internal (1 0) — the actual computation (stripped)
;;   assertion-el-formula-memoized (1 0) — the memoized wrapper (stripped)
;; Both have commented declareFunction, no body.

;; [Clyc] Had no body in LarKC. A simple version, not the uncanonicalizer: the
;; assertion's formula with its EL variable names put back and every NART
;; written out as its formula. A rule comes back in clausal shape, not as the
;; #$implies it was asserted as.
;; [Clyc] NEW. The canonicalizer turns a function term with a variable into
;; a variable and a (#$termOfUnit ?V TERM) literal. The server's EL formula
;; has the term back in place: (#$implies (#$termOfUnit ?F (#$StringOfLengthFn
;; ?N)) (#$defnIff ?F ...)) reads (#$defnIff (#$StringOfLengthFn ?N) ...)
;; (forms test sampas).
(defun clyc-el-unreify-term-of-unit (formula)
  (if (and (consp formula) (eq (first formula) #$implies)
           (proper-list-p formula) (= 3 (length formula)))
      (let* ((antecedent (second formula))
             (literals (if (and (consp antecedent) (eq (first antecedent) #$and)
                                (proper-list-p antecedent))
                           (copy-list (rest antecedent))
                           (list antecedent)))
             (consequent (third formula))
             (changed? nil))
        (flet ((var? (object) (or (variable-p object) (and (symbolp object) object (el-var? object)))))
          (loop
            (let ((tou (find-if (lambda (literal)
                                  (and (consp literal) (eq (first literal) #$termOfUnit)
                                       (proper-list-p literal) (= 3 (length literal))
                                       (var? (second literal))
                                       (consp (third literal))
                                       ;; not (?FUNC ?X): the server leaves
                                       ;; a term with a variable function
                                       (not (var? (first (third literal))))
                                       (not (tree-find (second literal) (third literal)))
                                       (or (tree-find (second literal) consequent)
                                           (some (lambda (other)
                                                   (and (not (eq other literal))
                                                        (tree-find (second literal) other)))
                                                 literals))))
                                literals)))
              (unless tou (return))
              (setf changed? t
                    literals (subst (third tou) (second tou) (remove tou literals))
                    consequent (subst (third tou) (second tou) consequent))))
          ;; The same for (#$evaluate ?V TERM), which the canonicalizer makes
          ;; of an evaluatable function term: the server puts the term back
          ;; when ?V is used by another condition that is not itself such a
          ;; literal, and not when it is used only by the conclusion
          ;; ((#$argIsa ?P ?PLUSFN ?C) (#$evaluate ?PLUSFN (#$PlusFn ?N 1))
          ;; reads (#$argIsa ?P (#$PlusFn ?N 1) ?C); forms test sampas2).
          (flet ((defining? (literal)
                   (and (consp literal)
                        (member (first literal) (list #$evaluate #$termOfUnit))
                        (proper-list-p literal) (= 3 (length literal)))))
            (dolist (ev (remove-if-not (lambda (literal)
                                         (and (consp literal) (eq (first literal) #$evaluate)
                                              (proper-list-p literal) (= 3 (length literal))
                                              (var? (second literal))
                                              (consp (third literal))
                                              (not (var? (first (third literal))))
                                              (not (tree-find (second literal) (third literal)))
                                              (not (tree-find (second literal) consequent))
                                              (some (lambda (other)
                                                      (and (not (eq other literal))
                                                           (not (defining? other))
                                                           (tree-find (second literal) other)))
                                                    literals)))
                                       literals))
              (let ((now (find (second ev) literals
                               :test (lambda (var literal)
                                       (and (consp literal) (eq (first literal) #$evaluate)
                                            (eq (second literal) var))))))
                (when now
                  ;; The conditions that get the term come after the others,
                  ;; and the #$evaluate literals that stay come last, as
                  ;; the server has them: (Q ?X ?N) (P ?X ?M) (#$evaluate ?N
                  ;; (#$PlusFn ?M 2)) reads (P ?X ?M) (Q ?X (#$PlusFn ?M 2))
                  ;; (probes 2026-12-27, eleven rules; forms test sampas2).
                  (let* ((others (remove now literals))
                         (with-variable (remove-if-not (lambda (literal)
                                                         (tree-find (second now) literal))
                                                       others))
                         (without-variable (remove-if (lambda (literal)
                                                        (tree-find (second now) literal))
                                                      others)))
                    (flet ((evaluate? (literal)
                             (and (consp literal) (eq (first literal) #$evaluate))))
                      (setf changed? t
                            literals (append (remove-if #'evaluate? without-variable)
                                             (subst (third now) (second now) with-variable)
                                             (remove-if-not #'evaluate? without-variable))))))))))
        (cond ((not changed?) formula)
              ((null literals) consequent)
              ((null (rest literals)) (list #$implies (first literals) consequent))
              (t (list #$implies (cons #$and literals) consequent))))
      formula))

;; [Clyc] NEW, 2026-12-27. The server gives a rule it stored with a skolem
;; function back with the existential it was asserted with (steps test skfn).
;; Each assertion a sentence became gives the whole sentence, there and here.
;; A rule keeps the name of its existential variable. A fact has no variable
;; names stored, and the server names the variables of its existentials anew:
;; (#$thereExists ?Z (Q A ?Z)) reads back with ?X, and
;; (#$thereExists ?V (#$thereExists ?W (Q ?V ?W))) as
;; (#$thereExists ?X (#$thereExists ?Y (Q ?Y ?X))). ASSUMPTION from that one
;; case of two: names go from the innermost quantifier outwards, and a row of
;; quantifiers at the top comes back in the opposite order.
;; A rule keeps its names, and a row of existentials comes back in the
;; opposite order there too: (#$thereExists ?Y (#$thereExists ?Z (R ?Y ?Z)))
;; in a conclusion reads back as (#$thereExists ?Z (#$thereExists ?Y ...))
;; (steps test elrt2).
(defun clyc-reverse-existential-rows (sentence)
  (cond ((atom sentence) sentence)
        ((and (eq (car sentence) #$thereExists)
              (proper-list-p sentence)
              (= (length sentence) 3))
         (let ((row nil)
               (body sentence))
           (loop while (and (consp body)
                            (eq (car body) #$thereExists)
                            (proper-list-p body)
                            (= (length body) 3))
                 do (push (second body) row)
                    (setf body (third body)))
           (setf body (clyc-reverse-existential-rows body))
           (dolist (variable (reverse row))
             (setf body (list #$thereExists variable body)))
           body))
        (t (cons (clyc-reverse-existential-rows (car sentence))
                 (clyc-reverse-existential-rows (cdr sentence))))))

(defun clyc-default-existential-names (sentence)
  (let ((variables nil))
    (labels ((walk (x)
               (when (consp x)
                 (when (and (eq (car x) #$thereExists)
                            (consp (cdr x))
                            (symbolp (second x)))
                   (pushnew (second x) variables))
                 (loop for rest on x
                       while (consp rest)
                       do (walk (car rest))))))
      (walk sentence))
    (let ((renamed (sublis (loop for variable in variables
                                 for i from 0
                                 collect (cons variable
                                               (or (nth i '(?X ?Y ?Z ?W ?V ?U))
                                                   (intern (format nil "?VAR~d" i) :clyc))))
                           sentence))
          (prefix nil))
      (loop while (and (consp renamed)
                       (eq (car renamed) #$thereExists)
                       (= (length renamed) 3))
            do (push (second renamed) prefix)
               (setf renamed (third renamed)))
      (dolist (variable (reverse prefix))
        (setf renamed (list #$thereExists variable renamed)))
      renamed)))

;; Done for what this image skolemized, from the table SKOLEM-ASSERT keeps.
;; [Clyc] 2026-12-27: two things the server's read-back of a skolemized
;; sentence shows that the sentence as asserted may not (steps test elrt4):
;; (#$not (#$not S)) is S, and a rule whose whole condition says that
;; nothing is so, (#$implies (#$not (#$thereExists ?Y S)) T) or (#$implies
;; (#$forAll ?Y (#$not S)) T), reads (#$or T (#$thereExists ?Y S)).
(defun clyc-el-plain-existential-form (sentence)
  (labels ((plain (s)
             (cond ((or (atom s) (not (proper-list-p s))) s)
                   ((and (eq (car s) #$not) (= 2 (length s))
                         (consp (second s)) (proper-list-p (second s))
                         (eq (car (second s)) #$not) (= 2 (length (second s))))
                    (plain (second (second s))))
                   ((member (car s) (list #$not #$and #$or #$implies))
                    (cons (car s) (mapcar #'plain (cdr s))))
                   ((and (member (car s) (list #$thereExists #$forAll)) (= 3 (length s)))
                    (list (car s) (second s) (plain (third s))))
                   (t s))))
    (let ((s (plain sentence)))
      (if (and (consp s) (proper-list-p s) (eq (car s) #$implies) (= 3 (length s)))
          (let* ((condition (second s))
                 (existential
                   (cond ((and (consp condition) (proper-list-p condition)
                               (eq (car condition) #$not) (= 2 (length condition))
                               (consp (second condition)) (proper-list-p (second condition))
                               (eq (car (second condition)) #$thereExists)
                               (= 3 (length (second condition))))
                          (second condition))
                         ((and (consp condition) (proper-list-p condition)
                               (eq (car condition) #$forAll) (= 3 (length condition))
                               (consp (third condition)) (proper-list-p (third condition))
                               (eq (car (third condition)) #$not) (= 2 (length (third condition))))
                          (list #$thereExists (second condition) (second (third condition)))))))
            (if existential
                (list #$or (third s) existential)
                s))
          s))))

(defun clyc-assertion-sentence-before-skolemizing (assertion)
  (when (and (boundp '*skolem-assert-table*)
             (hash-table-p (symbol-value '*skolem-assert-table*))
             (plusp (hash-table-count (symbol-value '*skolem-assert-table*))))
    (maphash (lambda (key entry)
               (when (and (member assertion (third entry) :test #'eq)
                          (eq (first key) (assertion-mt assertion)))
                 (return-from clyc-assertion-sentence-before-skolemizing
                   (let ((original (copy-tree (second key))))
                     ;; a #$trueSentence around the whole is not read back
                     (loop while (and (consp original)
                                      (eq (car original) #$trueSentence)
                                      (consp (cdr original))
                                      (null (cddr original))
                                      (consp (second original)))
                           do (setf original (second original)))
                     (setf original (clyc-el-plain-existential-form original))
                     (if (gaf-assertion? assertion)
                         (clyc-default-existential-names original)
                         (clyc-reverse-existential-rows original))))))
             (symbol-value '*skolem-assert-table*))
    nil))

(defun assertion-el-formula (assertion)
  (let ((original (clyc-assertion-sentence-before-skolemizing assertion)))
    (when original
      (return-from assertion-el-formula original)))
  (let ((formula (copy-tree (assertion-formula assertion)))
        (names (assertion-el-variables assertion)))
    (when names
      (setf formula
            (transform formula #'variable-p
                       (lambda (var)
                         (or (nth (variable-id var) names) var)))))
    (let ((result (or (clyc-el-formula-without-true-sentence assertion names)
                      (clyc-el-unreify-term-of-unit (nart-expand formula)))))
      (clyc-el-assertion-arguments
       (if names
           (clyc-el-order-commutative-arguments result)
           result)))))

;;; [Clyc] NEW, 2026-12-27. An assertion that is an argument reads as
;;; (#$ist MT SENTENCE), as on the server (steps test elrt3).
(defun clyc-el-assertion-arguments (formula)
  (cond ((assertion-p formula)
         (if (valid-assertion? formula)
             (list #$ist (assertion-mt formula) (assertion-el-formula formula))
             formula))
        ((atom formula) formula)
        ((tree-find-if #'assertion-p formula)
         (cons (clyc-el-assertion-arguments (car formula))
               (clyc-el-assertion-arguments (cdr formula))))
        (t formula)))

;;; [Clyc] NEW, 2026-12-27. With the names of its variables put in, the server
;;; sorts the arguments of a commutative literal again: the stored
;;; (#$different ?var0 ?var1) of a rule whose variables are ?LOW and ?HIGH
;;; reads (#$different ?HIGH ?LOW), and (#$multiplicationUnits (#$PerFn ?UOM1
;;; ?UOM2) ?UOM2 ?UOM1) reads with ?UOM2 first (forms test sampas2).
(defun clyc-el-order-commutative-arguments (formula)
  (cond ((atom formula) formula)
        ((not (proper-list-p formula)) formula)
        ((member (car formula) (list #$and #$or #$not #$implies #$equiv #$xor))
         (cons (car formula) (mapcar #'clyc-el-order-commutative-arguments (cdr formula))))
        ((and (member (car formula) (list #$forAll #$thereExists)) (= (length formula) 3))
         (list (first formula) (second formula)
               (clyc-el-order-commutative-arguments (third formula))))
        ((and (fort-p (car formula))
              (expression-find-if #'el-var? formula)
              (or (ignore-errors (commutative-relation-p (car formula)))
                  (ignore-errors (partially-commutative-relation-p (car formula)))))
         (or (ignore-errors (canonicalize-literal-commutative-args formula))
             formula))
        (t formula)))

;;; [Clyc] NEW, 2026-12-27 (the stripped REMOVE-TRUESENTENCE-REFS). A rule
;;; keeps a #$trueSentence literal as it was asserted, and the server reads
;;; the rule back without it. What it showed for a condition
;;; (#$trueSentence X), fourteen rules asked (steps test elrt2):
;;;   X a literal or an implication: X is a condition;
;;;   X a conjunction: each member is taken by these same rules;
;;;   X = (#$not A): A is a conclusion;
;;;   X = (#$or A B): (#$and (#$not A) (#$not B)) is a conclusion;
;;;   X = (#$thereExists ?V B): (#$forAll ?V (#$not B)) is a conclusion,
;;;     and (#$forAll ?V B) gives (#$thereExists ?V (#$not B));
;;;   X = (#$thereExistAtMost 3 ?V B): (#$thereExistAtLeast 4 ?V B) is a
;;;     conclusion, and (#$thereExistAtLeast 3 ...) gives (#$thereExistAtMost 2 ...).
;;; A conclusion (#$trueSentence X) is X; of (#$implies A B) A is a condition
;;; and B a conclusion, and the members of an #$or are conclusions each. With conditions and conclusions the
;;; rule is an #$implies, with conclusions only an #$or of them, and with
;;; conditions only an #$or of their negations.
(defun clyc-true-sentence-literal? (literal)
  (and (consp literal)
       (eq (car literal) #$trueSentence)
       (consp (cdr literal))
       (null (cddr literal))
       (consp (second literal))))

(defun clyc-el-negation (sentence)
  (if (and (consp sentence) (eq (car sentence) #$not) (consp (cdr sentence)) (null (cddr sentence)))
      (second sentence)
      (list #$not sentence)))

;; [Clyc] NEW 2026-12-27. The negation of the sentence inside a
;; (#$trueSentence (#$forAll ?Y S)) condition, as the server writes it when a
;; rule is read back (24 rules asked, scratch probes p30 and p31): an #$and
;; becomes the #$or of the negations, written as an #$implies when some are
;; positive; an #$or becomes the #$and of the negations; a quantifier becomes
;; the other one; and an #$implies is taken clause by clause, a clause with
;; both kinds of literal as (#$not (#$implies ...)), so that (#$implies (#$or
;; U S) P) gives (#$or (#$not (#$implies S P)) (#$not (#$implies U P))) and
;; (#$implies U (#$not P)) gives (#$and U P).
(defun clyc-el-several (operator sentences)
  (if (rest sentences) (cons operator sentences) (first sentences)))

(defun clyc-el-propositional-clauses (sentence positive?)
  "The clauses of SENTENCE (of its negation when POSITIVE? is NIL), each a
list of (SIGN . ATOM), #$and, #$or, #$not and #$implies being taken apart."
  (flet ((cross (clause-lists)
           (let ((result (list nil)))
             (dolist (clauses clause-lists result)
               (setf result (loop for left in result
                                  append (loop for right in clauses
                                               collect (append left right))))))))
    (let ((op (and (consp sentence) (proper-list-p sentence) (car sentence))))
      (cond ((and (eq op #$not) (= 2 (length sentence)))
             (clyc-el-propositional-clauses (second sentence) (not positive?)))
            ((and (member op (list #$and #$or)) (cdr sentence))
             (let ((parts (mapcar (lambda (part) (clyc-el-propositional-clauses part positive?))
                                  (cdr sentence))))
               (if (eq (eq op #$and) (and positive? t))
                   (apply #'append parts)
                   (cross parts))))
            ((and (eq op #$implies) (= 3 (length sentence)))
             (let ((parts (list (clyc-el-propositional-clauses (second sentence) (not positive?))
                                (clyc-el-propositional-clauses (third sentence) positive?))))
               (if positive?
                   (cross parts)
                   (apply #'append parts))))
            (t (list (list (cons (and positive? t) sentence))))))))

(defun clyc-el-negation-in (sentence)
  (let ((op (and (consp sentence) (proper-list-p sentence) (car sentence))))
    (cond ((null op) (list #$not sentence))
          ((and (eq op #$not) (= 2 (length sentence)))
           (second sentence))
          ((and (eq op #$trueSentence) (= 2 (length sentence)) (consp (second sentence)))
           (clyc-el-negation-in (second sentence)))
          ((and (eq op #$and) (cdr sentence))
           (let* ((parts (mapcar #'clyc-el-negation-in (cdr sentence)))
                  (negated (remove-if-not (lambda (part)
                                            (and (consp part) (eq (car part) #$not)
                                                 (consp (cdr part)) (null (cddr part))))
                                          parts))
                  (plain (set-difference parts negated :test #'eq)))
             (if (and negated plain)
                 (list #$implies
                       (clyc-el-several #$and (mapcar #'second negated))
                       (clyc-el-several #$or (remove-if-not (lambda (part) (member part plain :test #'eq))
                                                            parts)))
                 (clyc-el-several #$or parts))))
          ((and (eq op #$or) (cdr sentence))
           (clyc-el-several #$and (mapcar #'clyc-el-negation-in (cdr sentence))))
          ((and (eq op #$implies) (= 3 (length sentence)))
           (clyc-el-several
            #$or
            (mapcar (lambda (clause)
                      (let ((negative (mapcar #'cdr (remove-if #'car clause)))
                            (positive (mapcar #'cdr (remove-if-not #'car clause))))
                        (cond ((and negative positive)
                               (list #$not (list #$implies
                                                 (clyc-el-several #$and negative)
                                                 (clyc-el-several #$or positive))))
                              (negative (clyc-el-several #$and negative))
                              (t (clyc-el-several
                                  #$and (mapcar (lambda (atom) (list #$not atom)) positive))))))
                    (clyc-el-propositional-clauses sentence t))))
          ((and (eq op #$thereExists) (= 3 (length sentence)))
           (list #$forAll (second sentence) (clyc-el-negation-in (third sentence))))
          ((and (eq op #$forAll) (= 3 (length sentence)))
           (list #$thereExists (second sentence) (clyc-el-negation-in (third sentence))))
          (t (list #$not sentence)))))

(defvar *clyc-el-formula-keeps-true-sentence?* nil
  "Bound to T where a rule is looked up by its formula: a sentence without
the #$trueSentence does not find the rule that has it (the server; steps test
bexfam).")

(defun clyc-el-formula-without-true-sentence (assertion names)
  "The EL formula of ASSERTION, a rule with a #$trueSentence literal, without
the #$trueSentence; NIL for any other assertion."
  (when (and (not *clyc-el-formula-keeps-true-sentence?*)
             (not (gaf-assertion? assertion))
             (let ((cnf (assertion-cnf assertion)))
               (and (some (lambda (literal)
                            (and (consp literal) (eq (car literal) #$trueSentence)))
                          (append (neg-lits cnf) (pos-lits cnf)))
                    (notany (lambda (literal) (and (consp literal) (eq (car literal) #$termOfUnit)))
                            (neg-lits cnf)))))
    (let* ((cnf (copy-tree (assertion-cnf assertion)))
           (cnf (if names
                    (transform cnf #'variable-p
                               (lambda (var) (or (nth (variable-id var) names) var)))
                    cnf))
           (cnf (nart-expand cnf))
           (conditions nil)
           (conclusions nil)
           ;; With a condition (#$trueSentence ?F), or (#$isa ?X ?COL) with
           ;; the collection a variable, the server gives no #$implies but
           ;; the #$or of the negated conditions and the conclusions, as
           ;; the stored rules of #$relationAllExistsMax and
           ;; #$interArgDifferent read (forms tests sampas, sampas2; nine
           ;; rules asked to find which part does it).
           (as-disjunction?
             (flet ((var? (object)
                      (or (variable-p object)
                          (and (symbolp object) object (el-var? object)))))
               (some (lambda (literal)
                       (and (consp literal)
                            (proper-list-p literal)
                            (or (and (eq (car literal) #$trueSentence)
                                     (= (length literal) 2)
                                     (var? (second literal)))
                                (and (eq (car literal) #$isa)
                                     (= (length literal) 3)
                                     (var? (third literal))))))
                     (neg-lits cnf)))))
      (flet ((open-up (literal)
               (loop while (clyc-true-sentence-literal? literal)
                     do (setf literal (second literal)))
               literal))
        (labels ((condition (inner)
                   (cond ((atom inner) (push inner conditions))
                         ((eq (car inner) #$and)
                          (mapc #'condition (cdr inner)))
                         ((and (eq (car inner) #$not) (consp (cdr inner)) (null (cddr inner)))
                          (push (second inner) conclusions))
                         ((eq (car inner) #$or)
                          (push (cons #$and (mapcar #'clyc-el-negation-in (cdr inner))) conclusions))
                         ((and (eq (car inner) #$thereExists) (proper-list-p inner) (= (length inner) 3))
                          (push (list #$forAll (second inner) (clyc-el-negation-in (third inner)))
                                conclusions))
                         ((and (eq (car inner) #$forAll) (proper-list-p inner) (= (length inner) 3))
                          (push (list #$thereExists (second inner) (clyc-el-negation-in (third inner)))
                                conclusions))
                         ((and (eq (car inner) #$thereExistAtMost) (proper-list-p inner)
                               (= (length inner) 4) (integerp (second inner)))
                          (push (list #$thereExistAtLeast (1+ (second inner)) (third inner) (fourth inner))
                                conclusions))
                         ((and (eq (car inner) #$thereExistAtLeast) (proper-list-p inner)
                               (= (length inner) 4) (integerp (second inner)) (plusp (second inner)))
                          (push (list #$thereExistAtMost (1- (second inner)) (third inner) (fourth inner))
                                conclusions))
                         (t (push inner conditions))))
                 (conclusion (inner)
                   (cond ((and (consp inner) (eq (car inner) #$implies)
                               (proper-list-p inner) (= (length inner) 3))
                          (push (second inner) conditions)
                          (push (third inner) conclusions))
                         ((and (consp inner) (eq (car inner) #$or) (proper-list-p inner) (cdr inner))
                          (dolist (member (cdr inner)) (push member conclusions)))
                         (t (push inner conclusions)))))
          (dolist (literal (neg-lits cnf))
            (if (clyc-true-sentence-literal? literal)
                (condition (open-up literal))
                (push literal conditions)))
          (dolist (literal (pos-lits cnf))
            (if (clyc-true-sentence-literal? literal)
                (conclusion (open-up literal))
                (push literal conclusions)))))
      (setf conditions (nreverse conditions)
            conclusions (nreverse conclusions))
      (flet ((several (operator sentences)
               (if (rest sentences) (cons operator sentences) (first sentences))))
        ;; an #$evaluate condition goes back into the conditions that use
        ;; its variable, as in any other rule
        (when (and conditions conclusions)
          (let ((implication (clyc-el-unreify-term-of-unit
                              (list #$implies
                                    (several #$and conditions)
                                    (several #$or conclusions)))))
            (when (and (consp implication) (eq (car implication) #$implies)
                       (proper-list-p implication) (= (length implication) 3))
              (setf conditions (if (rest conditions)
                                   (let ((antecedent (second implication)))
                                     (if (and (consp antecedent) (eq (car antecedent) #$and))
                                         (cdr antecedent)
                                         (list antecedent)))
                                   (list (second implication)))
                    conclusions (if (rest conclusions)
                                    (cdr (third implication))
                                    (list (third implication)))))))
        (cond (as-disjunction?
               (several #$or (append (mapcar #'clyc-el-negation conditions) conclusions)))
              ((and conditions conclusions)
               (list #$implies (several #$and conditions) (several #$or conclusions)))
              (conditions
               (several #$or (mapcar #'clyc-el-negation conditions)))
              (t
               (several #$or conclusions)))))))
;; (defun assertion-elmt (assertion) ...) -- no body, commented declareFunction
;; (defun assertion-el-ist-formula (assertion) ...) -- no body, commented declareFunction
;; (defun interesting-uncanonicalizations? (assertion) ...) -- no body, commented declareFunction
;; (defun fast-fi-not-el-term? (term) ...) -- no body, commented declareFunction
;; (defun potentially-interestingly-uncanonicalizable-tense-term? (term) ...) -- no body, commented declareFunction

;; cached-assertion-el-formula-int is a globally-cached function (defun-cached pattern).
;; The body (cached-assertion-el-formula-int-internal) is stripped, so the entire group is stubs:
;;   *cached-assertion-el-formula-int-caching-state* — deflexical, caching state variable
;;   clear-cached-assertion-el-formula-int (0 0) — clears the caching state
;;   remove-cached-assertion-el-formula-int (1 0) — removes a single entry
;;   cached-assertion-el-formula-int-internal (1 0) — the actual computation (stripped)
;;   cached-assertion-el-formula-int (1 0) — the cached wrapper
;; All have commented declareFunction, no body.

;; (defun assertion-el-formula-int (assertion) ...) -- no body, commented declareFunction
;; (defun unwrap-el-formulas-of-assertions-destructive (formula) ...) -- no body, commented declareFunction
;; (defun new-assertion-el-formula-int (assertion) ...) -- no body, commented declareFunction
;; (defun cnf-el-formula (cnf &optional mt direction) ...) -- no body, commented declareFunction
;; (defun cnfs-el-formula (cnfs &optional mt direction) ...) -- no body, commented declareFunction
;; (defun hl-dnfs-to-hl-cnfs (dnfs) ...) -- no body, commented declareFunction
;; (defun hl-cnfs-to-hl-dnfs (cnfs) ...) -- no body, commented declareFunction
;; (defun dnfs-el-formula (dnfs &optional mt direction) ...) -- no body, commented declareFunction
;; (defun el-cnfs-to-el-implication (neg-cnfs pos-cnfs) ...) -- no body, commented declareFunction
;; (defun remove-index-lits-from-cnfs (cnfs index-lits) ...) -- no body, commented declareFunction
;; (defun cnf-intermediate-el-formula (cnf) ...) -- no body, commented declareFunction
;; (defun el-version (formula &optional mt) ...) -- no body, commented declareFunction
;; (defun el-explicitify-implicit-meta-literals (formula) ...) -- no body, commented declareFunction
;; (defun el-pragmatic-requirements (formula) ...) -- no body, commented declareFunction
;; (defun el-pragmatic-requirement (formula) ...) -- no body, commented declareFunction
;; (defun el-exceptions (formula) ...) -- no body, commented declareFunction
;; (defun el-except-for (formula) ...) -- no body, commented declareFunction
;; (defun el-except-when (formula) ...) -- no body, commented declareFunction
;; (defun unpackage-cnf-clauses (clauses) ...) -- no body, commented declareFunction
;; (defun remove-truesentence-refs (formula) ...) -- no body, commented declareFunction
;; (defun true-sentence-vars (formula) ...) -- no body, commented declareFunction
;; (defun undo-variables (formula) ...) -- no body, commented declareFunction
;; (defun unremove-universals (formula) ...) -- no body, commented declareFunction
;; (defun unremove-universals-int (formula) ...) -- no body, commented declareFunction
;; (defun inter-formula-terms (formula-a formula-b &optional test key) ...) -- no body, commented declareFunction
;; (defun inter-formula-skolems (formula-a formula-b) ...) -- no body, commented declareFunction
;; (defun some-tree-find (item tree &optional test key) ...) -- no body, commented declareFunction
;; (defun unremove-existentials-and-refd-universals (formula skolems) ...) -- no body, commented declareFunction
;; (defun undo-skolem-mt (formula mt) ...) -- no body, commented declareFunction
;; (defun base-kb-ist-sentence? (sentence) ...) -- no body, commented declareFunction
;; (defun segregate-skolems (skolems) ...) -- no body, commented declareFunction
;; (defun undo-existentials-and-refd-universals (formula &optional skolems) ...) -- no body, commented declareFunction
;; (defun init-existentialize-formula (formula var) ...) -- no body, commented declareFunction
;; (defun existentialize-formula (formula var) ...) -- no body, commented declareFunction
;; (defun implications-in (formula) ...) -- no body, commented declareFunction
;; (defun undo-implications (formula) ...) -- no body, commented declareFunction
;; (defun implicatable-disjunction? (formula) ...) -- no body, commented declareFunction
;; (defun implicatable-conjunction? (formula) ...) -- no body, commented declareFunction
;; (defun uncanon-dnf-1 (formula) ...) -- no body, commented declareFunction
;; (defun naut-formula? (formula) ...) -- no body, commented declareFunction
;; (defun ists-out (formula) ...) -- no body, commented declareFunction
;; (defun simplifiable-ist-expression? (expression) ...) -- no body, commented declareFunction
;; (defun simplify-ist-expression (expression) ...) -- no body, commented declareFunction
;; (defun remove-leading-universals (formula) ...) -- no body, commented declareFunction
;; (defun sentence-free-vars-not-bound-to-skolems (sentence &optional skolems) ...) -- no body, commented declareFunction
;; (defun add-universal-var-placeholder (formula) ...) -- no body, commented declareFunction
;; (defun check-for-universal-var-placeholder (formula) ...) -- no body, commented declareFunction
;; (defun remove-universal-var-placeholder (formula) ...) -- no body, commented declareFunction
;; (defun skolem-fn-arg-vars (skolem) ...) -- no body, commented declareFunction
;; (defun formula-unreified-skolems (formula) ...) -- no body, commented declareFunction
;; (defun universal-vars-to-skolem-table (formula &optional table) ...) -- no body, commented declareFunction
;; (defun remove-skolem-from-universal-vars-to-skolem (skolem) ...) -- no body, commented declareFunction
;; (defun num-args-of-skolem-fn (skolem-fn) ...) -- no body, commented declareFunction
;; (defun order-skolems-inner-to-outer (skolems) ...) -- no body, commented declareFunction
;; (defun nsubst-hl-vars (cnfs vars) ...) -- no body, commented declareFunction
;; (defun unreify-cnfs-nats (cnfs &optional mt direction) ...) -- no body, commented declareFunction
;; (defun gather-skolem-constants (formula &optional skolems) ...) -- no body, commented declareFunction
;; (defun unreify-cnfs-terms (cnfs &optional mt direction) ...) -- no body, commented declareFunction
;; (defun unreify-cnfs-assertions (cnfs &optional mt) ...) -- no body, commented declareFunction
;; (defun wrapped-assertion-el-formula-wrt-mt (assertion) ...) -- no body, commented declareFunction
;; (defun subst-index-in (formula index) ...) -- no body, commented declareFunction
;; (defun unreify-cnfs-skolem (cnfs skolem vars) ...) -- no body, commented declareFunction
;; (defun expression-subst-skolem (skolem var formula &optional mt) ...) -- no body, commented declareFunction
;; (defun sk-fn-arg-wrt (skolem arg &optional mt direction) ...) -- no body, commented declareFunction
;; (defun sk-var-wrt (skolem arg &optional mt direction) ...) -- no body, commented declareFunction
;; (defun skolem-uniquify (formula) ...) -- no body, commented declareFunction
;; (defun ununiquify-el-var (var) ...) -- no body, commented declareFunction
;; (defun remember-ununiquified-el-var (var value) ...) -- no body, commented declareFunction
;; (defun ununiquification-conflict? (var value) ...) -- no body, commented declareFunction
;; (defun skolem-el-cnfs-from-assertions (skolem assertions mt) ...) -- no body, commented declareFunction
;; (defun possibly-make-ist-sentence (mt assertion sentence) ...) -- no body, commented declareFunction
;; (defun assertions-in-same-mt? (assertions) ...) -- no body, commented declareFunction
;; (defun el-cnfs (assertion &optional mt direction) ...) -- no body, commented declareFunction
;; (defun repair-assertion-vars (formula) ...) -- no body, commented declareFunction
;; (defun index-lits-to-remove (cnf) ...) -- no body, commented declareFunction
;; (defun tou-lits-to-remove (cnf) ...) -- no body, commented declareFunction
;; (defun evaluate-lits-to-remove (cnf) ...) -- no body, commented declareFunction
;; (defun variable-should-not-be-substituted-during-uncze? (var cnf) ...) -- no body, commented declareFunction
;; (defun equals-lits-to-remove (cnf) ...) -- no body, commented declareFunction
;; (defun uncanonicalize-recursive-query (formula) ...) -- no body, commented declareFunction
;; (defun uncanonicalize-recursive-query-vars (formula) ...) -- no body, commented declareFunction

;; Setup section

(note-memoized-function 'assertion-el-formula-memoized)

(register-cyc-api-function 'assertion-el-formula '(assertion)
  "Return the EL formula for ASSERTION.  Does uncanonicalization, and converts HL terms to EL."
  '((assertion assertion-p))
  '(listp))

(register-cyc-api-function 'assertion-el-ist-formula '(assertion)
  "Return the el formula in #$ist format for ASSERTION."
  '((assertion assertion-p))
  '(consp))

(note-globally-cached-function 'cached-assertion-el-formula-int)

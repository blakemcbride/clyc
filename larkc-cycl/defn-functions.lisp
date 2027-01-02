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

;;; [Clyc] Defn functions: the functions the KB names in #$defnIff,
;;; #$defnSufficient, #$defnNecessary and their quoted forms, which decide
;;; whether a term is an instance of a collection that has no explicit
;;; instances (strings, numbers, kinds of CycL expression). LarKC shipped the
;;; names of most of them without bodies. Everything in this file is NEW,
;;; written from each function's name and the comment of its collection in the
;;; OpenCyc 4.0 KB. The KB names 148 such functions; those not defined here or
;;; elsewhere are reported in *NON-VIABLE-DEFNS* when the type checker meets
;;; one. A defn function takes one object and returns true when it is admitted.

(defmacro define-defn-with-mt (name (object) &body body)
  "Like DEFINE-DEFN, for the four defn functions that take a second, optional
argument on the OpenCyc 4.0 server (self-check arity; asked with a
microtheory and with NIL, the answers are the same)."
  `(unless (fboundp ',name)
     (defun ,name (,object &optional mt) (declare (ignore mt)) ,@body)))

(defmacro define-defn (name (object) &body body)
  "Define the defn function NAME unless the system has defined it already."
  `(unless (fboundp ',name)
     (defun ,name (,object) ,@body)))

(defun defn-closed? (object)
  "True when OBJECT has no EL or HL variable anywhere in it."
  (not (tree-find-if #'cyc-var? object)))

(defun defn-digit-string? (object &optional length)
  (and (stringp object)
       (plusp (length object))
       (or (null length) (= length (length object)))
       (every #'digit-char-p object)))

;; [Clyc] 2026-12-29: fourteen of the functions below were set by the
;; server's own answers (forms-test.sh defnfns: each of the 61 deciding
;; functions of the quoted argument types, called on 23 kinds of object).
;; What they had wrong: a keyword passed as an assertible sentence or
;; expression; any atom passed as a CycL atomic term (the server takes
;; constants, strings, numbers, keywords and variables) or as a SubL atomic
;; term (strings and numbers only); a constant passed as a SubL atom; strings
;; and numbers as indexed terms; a NART was no formula; a function term given
;; as a list was not "reified" though it has its NART.

;;; CycL expressions

(define-defn cycl-expression? (object) (cycl-expression-p object))
(define-defn cycl-closed-expression? (object) (and (cycl-expression-p object) (defn-closed? object)))
(define-defn cycl-open-expression? (object) (and (cycl-expression-p object) (not (defn-closed? object))))
(define-defn cycl-expression-askable? (object) (cycl-expression-p object))
(define-defn cycl-expression-assertible? (object) (and (cycl-expression-p object) (not (keywordp object))))
(define-defn cyc-ground-term (object)
  (and (defn-closed? object)
       ;; not a bare list such as (1 2), which is no term
       (not (and (consp object) (atom (car object)) (not (fort-p (car object)))))))

(define-defn cycl-formula? (object)
  (or (nart-p object) (assertion-p object)
      (and (consp object) (eq (car object) #$Quote))
      (and (cycl-formula-p object) t)))
(define-defn cycl-closed-formula? (object)
  (or (nart-p object) (assertion-p object)
      (and (consp object) (eq (car object) #$Quote) (defn-closed? object))
      (and (cycl-formula-p object) (defn-closed? object))))
(define-defn cycl-open-formula? (object) (and (cycl-formula-p object) (not (defn-closed? object))))
(define-defn cycl-unbound-relation-formula-p (object)
  (and (el-formula-p object) (cyc-var? (formula-arg0 object)) t))

(define-defn cycl-sentence? (object) (and (cycl-sentence-p object) t))
(define-defn cycl-closed-sentence? (object) (and (cycl-sentence-p object) (defn-closed? object)))
(define-defn cycl-open-sentence? (object) (and (cycl-sentence-p object) (not (defn-closed? object))))
;; [Clyc] 2026-12-29 (sweep binneg, probe of 21 sentences in #$BaseKB): on the
;; server a sentence in a place typed #$CycLSentence-Assertible or
;; #$CycLPropositionalSentence must itself be well formed where it is
;; checked: (#$biases A (#$isa #$Dog #$PlanetMars)), (#$beliefs A ...),
;; (#$knownSentence ...), (#$holdsIn T ...), (#$sentenceImplies ... ...) and
;; such a sentence under #$and or #$not or two deep are all refused, and
;; their negations affirmed. Here any sentence passed. A place typed
;; #$CycLSentence or #$CycLFormula takes an ill-formed one on the server too
;; ((#$formulaArity (#$isa #$Dog #$PlanetMars) 2)).
(defvar *clyc-defn-wff-depth* 0)

(defun clyc-defn-sentence-wff? (object)
  (or (>= *clyc-defn-wff-depth* 4)
      (let ((*clyc-defn-wff-depth* (1+ *clyc-defn-wff-depth*)))
        (handler-case (and (el-wff? object *mt*) t)
          (error () t)))))

;; An open sentence passes as propositional on the server ((#$biases A (#$isa
;; #$Dog ?Y)) is well formed); it was required closed here.
(define-defn cycl-propositional-sentence? (object)
  (and (not (keywordp object)) (cycl-sentence-p object) (clyc-defn-sentence-wff? object)))
(define-defn cycl-sentence-askable? (object) (and (cycl-sentence-p object) t))
(define-defn cycl-sentence-assertible? (object)
  (and (not (keywordp object)) (cycl-sentence-p object) (clyc-defn-sentence-wff? object)))
(define-defn cycl-atomic-sentence? (object) (and (cycl-atomic-sentence-p object) t))
(define-defn cycl-closed-atomic-sentence? (object)
  (and (cycl-atomic-sentence-p object) (defn-closed? object)))

;;; Terms

(define-defn cycl-non-atomic-term? (object) (and (cycl-nat-p object) t))
(define-defn cycl-closed-non-atomic-term? (object) (and (cycl-nat-p object) (defn-closed? object)))
(define-defn cycl-open-non-atomic-term? (object) (and (cycl-nat-p object) (not (defn-closed? object))))
(define-defn cycl-non-atomic-term-askable? (object) (and (cycl-nat-p object) t))
(define-defn cycl-non-atomic-term-assertible? (object) (and (cycl-nat-p object) t))
(define-defn cycl-non-atomic-reified-term? (object)
  (or (nart-p object)
      ;; a function term that has its NART, given as a list
      (and (consp object) (ignore-errors (find-nart object)) t)))
(define-defn cycl-reifiable-non-atomic-term? (object)
  (or (nart-p object)
      (and (possibly-naut-p object) (reifiable-naut? object) t)))

(define-defn cycl-denotational-term? (object) (and (cycl-denotational-term-p object) t))
(define-defn cycl-closed-denotational-term? (object)
  (and (cycl-denotational-term-p object) (defn-closed? object)))
(define-defn cycl-open-denotational-term? (object)
  (and (cycl-denotational-term-p object) (not (defn-closed? object))))
(define-defn cycl-reified-denotational-term? (object)
  (or (and (fort-p object) t)
      (and (consp object) (ignore-errors (find-nart object)) t)))
(define-defn cycl-reifiable-denotational-term? (object)
  (or (and (fort-p object) t)
      (and (possibly-naut-p object) (reifiable-naut? object) t)))

(define-defn cycl-represented-term? (object) (and (cycl-represented-term-p object) t))
(define-defn cycl-represented-atomic-term-p (object)
  (or (constant-p object) (keywordp object) (and (cyc-var? object) t)))
(define-defn cycl-atomic-term-p (object)
  (or (constant-p object) (stringp object) (numberp object) (keywordp object)
      (and (cyc-var? object) t)))
(define-defn cycl-closed-atomic-term-p (object)
  (or (constant-p object) (stringp object) (numberp object)))
;; A closed function term that can be reified counts: it is indexed once it
;; has its NART, and the type check runs before that.
(define-defn cycl-indexed-term? (object)
  (or (and (indexed-term-p object) (not (stringp object)) (not (numberp object)) t)
      (and (possibly-naut-p object) (reifiable-naut? object) t)))
(define-defn cycl-var-list? (object)
  (and (listp object) (every #'cyc-var? object)))

;;; Assertions

;; [Clyc] 2026-12-29 (sweep binneg): where an assertion is wanted the server
;; takes a sentence that is asserted in view ((#$assertionConfidence (#$isa
;; #$Dog #$BiologicalSpecies) X) is well formed, with (#$isa #$Dog #$Planet)
;; it is not).
(define-defn cycl-assertion? (object)
  (or (assertion-p object)
      (and (consp object)
           (fboundp 'gaf-assertions-with-formula)
           (handler-case (and (funcall 'gaf-assertions-with-formula object) t)
             (error () nil)))))
;; [Clyc] 2026-12-29 (defnall): on the server this is a test of a sentence,
;; not of an assertion: a closed list whose first element is a predicate. It
;; takes (#$isa #$Dog), (#$isa "a" 1) and (#$trueSentence ...), refuses a
;; negation, a conjunction, a function term and an assertion object.
(define-defn gaf? (object)
  (and (consp object)
       (fort-p (car object))
       (ignore-errors (predicate? (car object)))
       (defn-closed? object)
       t))
(define-defn cycl-gaf-assertion? (object) (and (assertion-p object) (gaf-assertion? object) t))
(define-defn cycl-atomic-assertion? (object) (and (assertion-p object) (gaf-assertion? object) t))
(define-defn cycl-rule-assertion? (object) (and (assertion-p object) (rule-assertion? object) t))
(define-defn cycl-asserted-assertion? (object)
  (and (assertion-p object) (asserted-assertion? object) t))
(define-defn cycl-deduced-assertion? (object)
  (and (assertion-p object) (not (asserted-assertion? object))))

;;; Microtheories

;; [Clyc] 2026-12-29 (defnall): a microtheory constant or NART, or a function
;; term whose function gives microtheories ((#$ContextOfPCWFn X)); not any
;; constant, and not an (#$MtSpace ...) term.
(define-defn monad-cycl-mt? (object)
  (cond ((fort-p object) (and (ignore-errors (isa-mt? object)) t))
        ((and (consp object) (fort-p (car object)) (not (eq (car object) #$MtSpace)))
         (and (some (lambda (col)
                      (and (fort-p col)
                           (or (eq col #$Microtheory)
                               (ignore-errors (genl? col #$Microtheory #$EverythingPSC)))))
                    (ignore-errors (result-isa (car object) #$EverythingPSC)))
              t))
        (t nil)))
(define-defn temporal-dimension-mt-p (object)
  (and (possibly-naut-p object)
       (member (naut-functor object) *temporal-dimension-functions*)
       t))

;;; SubL objects

(define-defn cyc-subl-expression (object) (declare (ignore object)) t)
(define-defn cyc-subl-escape (object) (and (subl-escape-p object) t))
(define-defn cyc-system-term-p (object) (or (stringp object) (numberp object)))
(define-defn cyc-system-atom (object) (and (atom object) (not (fort-p object))))
(define-defn cyc-system-character-p (object) (characterp object))
(define-defn cyc-system-real-number-p (object) (realp object))
(define-defn cyc-system-float (object) (floatp object))
(define-defn cyc-system-non-variable-symbol-p (object)
  (and (symbolp object) (not (cyc-var? object))))
(define-defn subl-non-variable-non-keyword-symbol-p (object)
  (and (symbolp object) (not (keywordp object)) (not (cyc-var? object))))

;;; Strings

(define-defn cycl-string-p (object) (stringp object))
(define-defn cycl-string-w/o-control-chars? (object)
  (and (stringp object) (every #'graphic-char-p object)))
(define-defn cycl-string-w/o-control-chars (object)
  (and (stringp object) (every #'graphic-char-p object)))
(define-defn cyc-ascii-string-p (object)
  (and (stringp object) (every (lambda (c) (< (char-code c) 128)) object)))
(define-defn cyc-unicode-denoting-ascii-string-p (object)
  (and (stringp object) (every (lambda (c) (< (char-code c) 128)) object)))
(define-defn cyc-guid-string-p (object) (and (guid-string-p object) t))
(define-defn hl-external-id-string-p (object)
  (and (stringp object)
       (or (zerop (length object))
           (and (ignore-errors (find-object-by-hl-external-id-string object)) t))))
(define-defn cyc-numeral-string (object) (and (stringp object) (every #'digit-char-p object)))
(define-defn cyc-numeric-string-necessary (object)
  (and (stringp object) (some #'digit-char-p object) t))
(define-defn cyc-number-string (object)
  (and (stringp object)
       (plusp (length object))
       (let ((value (ignore-errors
                     (let ((*read-eval* nil))
                       (when (every (lambda (c) (or (digit-char-p c) (find c "+-.eE/")))
                                    object)
                         (read-from-string object))))))
         (numberp value))))
(define-defn cyc-zip-code-five-digit (object) (defn-digit-string? object 5))
(define-defn cyc-zip-code-nine-digit (object)
  (and (stringp object)
       (= 10 (length object))
       (char= #\- (char object 5))
       (defn-digit-string? (subseq object 0 5))
       (defn-digit-string? (subseq object 6))))
(define-defn cyc-ip4-address (object)
  (and (stringp object)
       (let ((parts (loop with start = 0
                           for dot = (position #\. object :start start)
                           collect (subseq object start dot)
                           while dot
                           do (setf start (1+ dot)))))
         (and (= 4 (length parts))
              (every (lambda (part)
                       (and (defn-digit-string? part)
                            (<= (length part) 3)
                            (<= 0 (parse-integer part) 255)))
                     parts)))))
(define-defn cyc-ip4-network-address (object) (cyc-ip4-address object))
;; [Clyc] 2026-12-29 (defnall and a probe): the server takes "ftp://x.y",
;; "mailto:a@b.c", "file:///x", "https://a.b/c?d=e" and "http://a b", and
;; refuses "http:/x", "www.a.b", "HTTP://A.B", "http://", "a://b" and a
;; plain string.
(define-defn url-p (object)
  (and (stringp object)
       (some (lambda (prefix)
               (and (> (length object) (length prefix))
                    (string= prefix object :end2 (length prefix))))
             '("http://" "https://" "ftp://" "file://" "mailto:" "gopher://" "telnet://" "news:"))
       t))
(define-defn uri-p (object) (stringp object))
(define-defn cyc-c-program-identifier (object)
  (and (stringp object)
       (plusp (length object))
       (not (digit-char-p (char object 0)))
       (every (lambda (c) (or (alphanumericp c) (char= c #\_))) object)))

;;; Numbers. These admit plain numbers only; a quantity with a unit, such as
;;; (#$Meter 5), is not handled.

(define-defn cyc-real-number (object) (realp object))
;; The server counts a float too: (#$isa 2.5 #$RationalNumber) holds there
;; (steps-test.sh typscen).
(define-defn cyc-rational-number (object) (realp object))
(define-defn cyc-positive-number (object) (and (realp object) (plusp object)))
(define-defn cyc-negative-number (object) (and (realp object) (minusp object)))
(define-defn cyc-non-negative-number (object) (and (realp object) (not (minusp object))))
(define-defn cyc-non-positive-number (object) (and (realp object) (not (plusp object))))
(define-defn cyc-nonzero-number (object) (and (realp object) (not (zerop object))))
(define-defn cyc-non-positive-integer (object) (and (integerp object) (not (plusp object))))
(define-defn cyc-even-number (object) (and (integerp object) (evenp object)))
(define-defn cyc-odd-number (object) (and (integerp object) (oddp object)))
(define-defn cyc-prime-number? (object)
  (and (integerp object)
       (> object 1)
       (loop for d from 2 to (isqrt object)
             never (zerop (mod object d)))))
(define-defn cyc-real-0-1 (object) (and (realp object) (<= 0 object 1)))
(define-defn cyc-real-0-100 (object) (and (realp object) (<= 0 object 100)))
(define-defn cyc-real-minus-1-to-plus-1 (object) (and (realp object) (<= -1 object 1)))
(define-defn cyc-real-1-infinity (object) (and (realp object) (<= 1 object)))
;; [Clyc] 2026-12-29: the server answers NIL for 0, 1, "0", "1", #$True, T
;; and fifty other objects (defnall); no object it takes was found.
(define-defn cyc-bit-datatype (object) (declare (ignore object)) nil)
(define-defn cyc-1-byte-integer (object) (and (integerp object) (<= (- (expt 2 7)) object (1- (expt 2 8)))))
(define-defn cyc-2-byte-integer (object) (and (integerp object) (<= (- (expt 2 15)) object (1- (expt 2 16)))))
(define-defn cyc-4-byte-integer (object) (and (integerp object) (<= (- (expt 2 31)) object (1- (expt 2 32)))))
(define-defn cyc-8-byte-integer (object) (and (integerp object) (<= (- (expt 2 63)) object (1- (expt 2 63)))))
(define-defn cyc-scientific-number-p (object)
  (and (possibly-naut-p object)
       (eq (naut-functor object) #$ScientificNumberFn)
       t))
(define-defn cyc-extended-number-p (object)
  (or (realp object) (cyc-scientific-number-p object)))

;;; Defns that test against the collection itself: the collection is a
;;; function term such as (#$IntegerFromToFn 0 10) and the function reads its
;;; arguments from *DEFN-COLLECTION*, which the type checker binds.

(defun defn-collection-formula ()
  "The collection now being tested for, as a formula when it is a function term."
  (let ((collection *defn-collection*))
    (if (nart-p collection) (nart-hl-formula collection) collection)))

(defun defn-collection-args (functor)
  "The arguments of the collection being tested for when it is a term of FUNCTOR."
  (let ((formula (defn-collection-formula)))
    (and (consp formula) (eq (first formula) functor) (rest formula))))

(defun defn-el-list-items (object)
  "The items of OBJECT if it is a #$TheList term or the empty list, else :NONE."
  (cond ((eq object #$TheEmptyList) nil)
        ((and (consp object) (eq (first object) #$TheList) (listp (cdr (last object)))) (rest object))
        (t :none)))

(defun defn-instance? (object collection)
  "Whether OBJECT is an instance of COLLECTION, by assertion or by a defn."
  (let ((collection (if (and (consp collection) (find-nart collection)) (find-nart collection) collection)))
    (and (fort-p collection)
         (or (and (indexed-term-p object) (isa-in-any-mt? object collection))
             ;; a check of another term: its own history tables, since the
             ;; checker remembers what each function said about the term in hand
             (with-new-defn-space
               (let ((*defn-collection* collection))
                 (ignore-errors (defns-admit? collection object #$EverythingPSC)))))
         t)))

(define-defn cyc-integer-range (object)
  (let ((bounds (defn-collection-args #$IntegerFromToFn)))
    (and (integerp object) (= 2 (length bounds)) (every #'realp bounds)
         (<= (first bounds) object (second bounds)))))

(define-defn cyc-number-range (object)
  (let ((bounds (defn-collection-args #$IntervalOnNumberLineFromFn)))
    (and (realp object) (= 2 (length bounds)) (every #'realp bounds)
         (<= (first bounds) object (second bounds)))))

(define-defn cyc-string-is-length (object)
  (let ((n (first (defn-collection-args #$StringOfLengthFn))))
    (and (stringp object) (integerp n) (= (length object) n))))

(define-defn cyc-string-is-maximum-length (object)
  (let ((n (first (defn-collection-args #$StringOfMaximumLengthFn))))
    (and (stringp object) (integerp n) (<= (length object) n))))

(define-defn cyc-string-is-minimum-length (object)
  (let ((n (first (defn-collection-args #$StringOfMinimumLengthFn))))
    (and (stringp object) (integerp n) (>= (length object) n))))

(define-defn cyc-list-is-length (object)
  (let ((n (first (defn-collection-args #$ListOfLengthFn)))
        (items (defn-el-list-items object)))
    (and (listp items) (integerp n) (= (length items) n))))

(define-defn cyc-list-is-maximum-length (object)
  (let ((n (first (defn-collection-args #$ListOfMaximumLengthFn)))
        (items (defn-el-list-items object)))
    (and (listp items) (integerp n) (<= (length items) n))))

(define-defn cyc-list-is-minimum-length (object)
  (let ((n (first (defn-collection-args #$ListOfMinimumLengthFn)))
        (items (defn-el-list-items object)))
    (and (listp items) (integerp n) (>= (length items) n))))

(define-defn cyc-list-of-type-sufficient (object)
  ;; (an empty list is a list of any type)
  (when (or (eq object #$TheEmptyList) (equal object (list #$TheList)))
    (return-from cyc-list-of-type-sufficient t))
  (let ((type (first (defn-collection-args #$ListOfTypeFn)))
        (items (defn-el-list-items object)))
    (or (and (listp items)
             (cond (type (every (lambda (item) (defn-instance? item type)) items))
                   ;; the same function is named for #$List itself
                   (t (eq (defn-collection-formula) #$List))))
        ;; [Clyc] a sentence used as a term is a #$List on the server, and
        ;; so an #$Individual: (#$isa (#$isa #$Dog #$Collection) #$List).
        ;; A function term is not; it has its function's result types.
        (and (null type)
             (eq (defn-collection-formula) #$List)
             (consp object)
             (listp (cdr (last object)))
             (fort-p (first object))
             (ignore-errors (isa? (first object) #$Predicate #$EverythingPSC))))))

;; [Clyc] 2026-12-31 (defnsweep1 to 3): the empty set is a set of any type.
;; The server says (#$isa (#$TheSet) #$PointSet), a collection that has this
;; test and is no (#$SetOfTypeFn ...) term, and denies (#$TheSet 1 2) there.
(define-defn cyc-set-of-type-sufficient (object)
  (let ((type (first (defn-collection-args #$SetOfTypeFn))))
    (and (consp object) (eq (first object) #$TheSet) (listp (cdr (last object)))
         (if type
             (every (lambda (item) (defn-instance? item type)) (rest object))
             (null (rest object))))))

(define-defn cyc-set-of-type-necessary (object)
  (let ((type (first (defn-collection-args #$SetOfTypeFn))))
    (or (null type)
        (not (and (consp object) (eq (first object) #$TheSet)))
        (every (lambda (item) (defn-instance? item type)) (rest object)))))

(define-defn cyc-list-without-repetition (object)
  (let ((items (defn-el-list-items object)))
    (and (listp items)
         (= (length items) (length (remove-duplicates items :test #'equal))))))

(define-defn cyc-list-of-lists (object)
  (and (consp object) (listp (cdr (last object))) (every #'listp object)))

(define-defn cyc-list-of-2-real-numbers (object)
  (let ((items (defn-el-list-items object)))
    (and (listp items) (= 2 (length items)) (every #'realp items))))

(define-defn cyc-list-of-3-real-numbers (object)
  (let ((items (defn-el-list-items object)))
    (and (listp items) (= 3 (length items)) (every #'realp items))))

(define-defn cyc-day-of-week-defn (object)
  "Whether OBJECT is a calendar day that falls on the day of the week being tested for."
  (let ((date (catch :unevaluatable (parse-date object))))
    (and (consp date)
         (= 3 (length date))
         (eq (defn-collection-formula)
             (nth (date-day-of-week date) (date-day-of-week-constants))))))

(defun defn-quantity-bounds (object)
  "The minimum and maximum of the number or quantity OBJECT, or NIL."
  ;; [Clyc] 2027-01-02 (forms test defnall): for these type tests only an
  ;; instance of #$UnitOfMeasure is a unit, though the arithmetic takes any
  ;; constant (arithmetic.lisp, which loads later: hence PROGV)
  (let ((result (progv '(*units-must-be-declared?*) '(t)
                  (catch :unevaluatable
                    (multiple-value-bind (unit low high) (parse-quantity object)
                      (declare (ignore unit))
                      (list low high))))))
    (and (consp result) result)))

(define-defn-with-mt ibqe? (object)
  (and (defn-quantity-bounds object) t))

(define-defn-with-mt scalar-point-value? (object)
  (let ((bounds (defn-quantity-bounds object)))
    (and bounds (= (first bounds) (second bounds)))))

(define-defn-with-mt positive-scalar-interval? (object)
  (let ((bounds (defn-quantity-bounds object)))
    (and bounds (plusp (first bounds)))))

(define-defn-with-mt non-negative-scalar-interval? (object)
  (let ((bounds (defn-quantity-bounds object)))
    (and bounds (>= (first bounds) 0))))

(define-defn cyc-naics-code (object)
  "A string of two to six digits. A number is not a code, as on the server."
  (and (stringp object) (<= 2 (length object) 6) (every #'digit-char-p object)))

(define-defn cyc-subl-tv-p (object) (and (tv-p object) t))
(define-defn cyc-subl-query-property-p (object) (and (query-property-p object) t))
(define-defn cyc-subl-hl-support-module-p (object) (and (hl-support-module-p object) t))
(define-defn cyc-subl-asserted-argument-token-p (object) (and (asserted-argument-token-p object) t))

;; The checker remembers each function's answer for the term in hand. These
;; give a different answer for each collection, so they must not be remembered.
(dolist (defn '(cyc-integer-range cyc-number-range cyc-string-is-length
                cyc-string-is-maximum-length cyc-string-is-minimum-length
                cyc-list-is-length cyc-list-is-maximum-length cyc-list-is-minimum-length
                cyc-list-of-type-sufficient cyc-set-of-type-sufficient
                cyc-set-of-type-necessary cyc-day-of-week-defn))
  (pushnew defn *at-collection-specific-defns*))

;;; A term that is not a FORT (a number, a string, a list, a formula) is an
;;; instance of a collection when a collection under it has a test that admits
;;; the term: 5 is an #$Individual because it is an #$Integer. The ported
;;; walk down from the collection does not find this for a collection with
;;; very many specs, and the server says yes. So the question is turned
;;; round: the few hundred collections that have a test are tried on the
;;; term, and those that admit it are looked for under the collection.

(defvar *defn-collections* nil
  "Every collection with a #$defnIff or #$defnSufficient assertion, or :UNBUILT.")

(defvar *defn-collections-of-term* (make-hash-table :test #'equal)
  "For a term that is not a FORT, the collections whose own test admits it.")

(defun defn-collections ()
  (or *defn-collections*
      (setf *defn-collections*
            (let ((*relevant-mt-function* #'relevant-mt-is-everything)
                  (*mt* #$EverythingPSC))
              (remove-duplicates
               (remove-if-not #'fort-p
                              (append (pred-refs #$defnIff 1)
                                      (pred-refs #$defnSufficient 1))))))))

(defun clear-defn-collections ()
  "Forget which collections have tests; call after a #$defnIff or
#$defnSufficient assertion is added or removed."
  (setf *defn-collections* nil)
  (clrhash *defn-collections-of-term*)
  nil)

(defun defn-collections-admitting (term)
  "The collections whose own #$defnIff or #$defnSufficient test admits TERM."
  (multiple-value-bind (cached found?) (gethash term *defn-collections-of-term*)
    (if found?
        cached
        (progn
          (when (> (hash-table-count *defn-collections-of-term*) 5000)
            (clrhash *defn-collections-of-term*))
          (setf (gethash term *defn-collections-of-term*)
                (let ((*relevant-mt-function* #'relevant-mt-is-everything)
                      (*mt* #$EverythingPSC))
                  (remove-if-not
                   (lambda (collection)
                     (ignore-errors
                      (with-new-defn-space
                        (let ((*defn-collection* collection))
                          (or (eq :admitted (defining-defns-admits? collection term #$EverythingPSC nil))
                              (suf-defn-admits? collection term #$EverythingPSC nil))))))
                   (defn-collections))))))))

(defun defns-admit-via-spec? (collection term mt)
  "Whether a collection under COLLECTION has a test of its own that admits TERM."
  (and (some (lambda (admitting)
               (or (eq admitting collection)
                   (genl? admitting collection mt)))
             ;; [Clyc] 2026-12-29: without noting violations. Each test
             ;; tried here that did not admit the term was noted, so
             ;; WHY-NOT-WFF gave some 170 :iff-defn-rejects for collections
             ;; that had nothing to do with the sentence.
             (progv '(*noting-at-violations?*) '(nil)
               (defn-collections-admitting term)))
       t))

;;; [Clyc] The hooks that keep the defn tables in step with the KB. LarKC has
;;; their names (the KB gives them as the #$afterAdding and #$afterRemoving
;;; functions of #$defnIff, #$defnSufficient, #$defnNecessary, their quoted
;;; twins and #$resultIsa) but no bodies, so a defn asserted after start-up
;;; was never used. RECONSTRUCTED from the tables as the dump fills them:
;;;   *iff-defns*            collection -> its #$defnIff assertion
;;;   *suf-defns*            collection -> its #$defnSufficient assertions
;;;   *nec-defns*            collection -> its #$defnNecessary assertions
;;;   *suf-defn-cache*       collection -> the iff and sufficient assertions
;;;                          of the collection and of every spec of it
;;;   *has-suf-defn-cache*   collection -> how many those are
;;;   *suf-function-cache*   collection -> the #$resultIsa assertions that
;;;                          name it or a spec of it
;;; and the same again for the quoted predicates. The OpenCyc 4.0 server
;;; uses a new #$defnIff at once: (#$isa 5 C) is true as soon as
;;; (#$defnIff C (#$SubLQuoteFn integerp)) is asserted, and no longer when it
;;; is removed.

(defun defn-hook-tables (quoted?)
  "The iff, suf, nec, spec-list and count tables, made if need be."
  (macrolet ((table (var) `(or ,var (setf ,var (make-hash-table)))))
    (if quoted?
        (values (table *quoted-iff-defns*) (table *quoted-suf-defns*) (table *quoted-nec-defns*)
                (table *suf-quoted-defn-cache*) (table *has-quoted-suf-defn-cache*))
        (values (table *iff-defns*) (table *suf-defns*) (table *nec-defns*)
                (table *suf-defn-cache*) (table *has-suf-defn-cache*)))))

(defun defn-hook-collection-and-genls (col)
  (let ((*mt* #$EverythingPSC)
        (*relevant-mt-function* #'relevant-mt-is-everything))
    (if (fort-p col)
        (adjoin col (ignore-errors (all-genls col)))
        (list col))))

(defun defn-hook-note-sufficient (col assertion quoted? add?)
  "Put ASSERTION on, or take it off, the lists of COL and all its genls."
  (multiple-value-bind (iff suf nec lists counts) (defn-hook-tables quoted?)
    (declare (ignore iff suf nec))
    (dolist (genl (defn-hook-collection-and-genls col))
      (let ((list (if add?
                      (adjoin assertion (gethash genl lists))
                      (remove assertion (gethash genl lists)))))
        (if list
            (setf (gethash genl lists) list
                  (gethash genl counts) (length list))
            (progn (remhash genl lists) (remhash genl counts))))))
  (when (fboundp 'clear-defn-space) (funcall 'clear-defn-space))
  nil)

(defun defn-hook-purge (assertion)
  "Take ASSERTION, which is no longer readable, out of every table."
  (dolist (table (list *iff-defns* *quoted-iff-defns*))
    (when table
      (maphash (lambda (col value) (when (eq value assertion) (remhash col table))) table)))
  (dolist (table (list *suf-defns* *quoted-suf-defns* *nec-defns* *quoted-nec-defns*
                       *suf-defn-cache* *suf-quoted-defn-cache*
                       *suf-function-cache* *suf-quoted-function-cache*))
    (when table
      (maphash (lambda (col value)
                 (when (and (listp value) (member assertion value))
                   (let ((rest (remove assertion value)))
                     (if rest (setf (gethash col table) rest) (remhash col table))
                     (cond ((eq table *suf-defn-cache*)
                            (if rest (setf (gethash col *has-suf-defn-cache*) (length rest))
                                (remhash col *has-suf-defn-cache*)))
                           ((eq table *suf-quoted-defn-cache*)
                            (if rest (setf (gethash col *has-quoted-suf-defn-cache*) (length rest))
                                (remhash col *has-quoted-suf-defn-cache*)))))))
               table)))
  nil)

(defun defn-hook (assertion kind quoted? add?)
  ;; a hook that runs after its assertion is gone (a term was killed)
  (when (and (not add?) (assertion-p assertion)
             (not (ignore-errors (and (valid-assertion? assertion) (gaf-assertion? assertion)))))
    (return-from defn-hook (defn-hook-purge assertion)))
  (when (and (assertion-p assertion) (gaf-assertion? assertion))
    (let ((col (gaf-arg assertion 1)))
      (multiple-value-bind (iff suf nec) (defn-hook-tables quoted?)
        (ecase kind
          (:iff (if add?
                    (setf (gethash col iff) assertion)
                    (when (eq (gethash col iff) assertion) (remhash col iff)))
           (defn-hook-note-sufficient col assertion quoted? add?))
          (:suf (if add?
                    (pushnew assertion (gethash col suf))
                    (unless (setf (gethash col suf) (remove assertion (gethash col suf)))
                      (remhash col suf)))
           (defn-hook-note-sufficient col assertion quoted? add?))
          (:nec (if add?
                    (pushnew assertion (gethash col nec))
                    (unless (setf (gethash col nec) (remove assertion (gethash col nec)))
                      (remhash col nec)))
           (when (fboundp 'clear-defn-space) (funcall 'clear-defn-space)))))))
  nil)

(defun add-iff-defn (argument assertion) (declare (ignore argument)) (defn-hook assertion :iff nil t))
(defun remove-iff-defn (argument assertion) (declare (ignore argument)) (defn-hook assertion :iff nil nil))
(defun add-suf-defn (argument assertion) (declare (ignore argument)) (defn-hook assertion :suf nil t))
(defun remove-suf-defn (argument assertion) (declare (ignore argument)) (defn-hook assertion :suf nil nil))
(defun add-nec-defn (argument assertion) (declare (ignore argument)) (defn-hook assertion :nec nil t))
(defun remove-nec-defn (argument assertion) (declare (ignore argument)) (defn-hook assertion :nec nil nil))
(defun add-iff-quoted-defn (argument assertion) (declare (ignore argument)) (defn-hook assertion :iff t t))
(defun remove-iff-quoted-defn (argument assertion) (declare (ignore argument)) (defn-hook assertion :iff t nil))
(defun add-suf-quoted-defn (argument assertion) (declare (ignore argument)) (defn-hook assertion :suf t t))
(defun remove-suf-quoted-defn (argument assertion) (declare (ignore argument)) (defn-hook assertion :suf t nil))
(defun add-nec-quoted-defn (argument assertion) (declare (ignore argument)) (defn-hook assertion :nec t t))
(defun remove-nec-quoted-defn (argument assertion) (declare (ignore argument)) (defn-hook assertion :nec t nil))

(defun suf-function-hook (assertion quoted? add?)
  (when (and (not add?) (assertion-p assertion)
             (not (ignore-errors (and (valid-assertion? assertion) (gaf-assertion? assertion)))))
    (return-from suf-function-hook (defn-hook-purge assertion)))
  (when (and (assertion-p assertion) (gaf-assertion? assertion))
    (let ((table (if quoted?
                     (or *suf-quoted-function-cache* (setf *suf-quoted-function-cache* (make-hash-table)))
                     (or *suf-function-cache* (setf *suf-function-cache* (make-hash-table))))))
      (dolist (genl (defn-hook-collection-and-genls (gaf-arg assertion 2)))
        (if add?
            (pushnew assertion (gethash genl table))
            (unless (setf (gethash genl table) (remove assertion (gethash genl table)))
              (remhash genl table))))))
  nil)

(defun add-suf-function (argument assertion) (declare (ignore argument)) (suf-function-hook assertion nil t))
(defun remove-suf-function (argument assertion) (declare (ignore argument)) (suf-function-hook assertion nil nil))
(defun add-suf-quoted-function (argument assertion) (declare (ignore argument)) (suf-function-hook assertion t t))
(defun remove-suf-quoted-function (argument assertion) (declare (ignore argument)) (suf-function-hook assertion t nil))

(defun defn-hook-purge-if-defn (assertion)
  (when (and (gaf-assertion? assertion)
             (member (gaf-arg assertion 0)
                     (list #$defnIff #$defnSufficient #$defnNecessary
                           #$quotedDefnIff #$quotedDefnSufficient #$quotedDefnNecessary
                           #$resultIsa #$resultQuotedIsa #$evaluationResultQuotedIsa)))
    (defn-hook-purge assertion))
  nil)

;;; [Clyc] NEW 2026-12-29: six deciding functions the KB names that had no
;;; definition here (forms test defnsrv). A collection whose function is not
;;; defined is skipped by the type check, so any term passed for it.

(defun clyc-defn-sentence-predicate (object)
  "The predicate of OBJECT, a sentence or an assertion with one atomic sentence."
  (cond ((assertion-p object)
         (and (ignore-errors (gaf-assertion? object))
              (gaf-predicate object)))
        ((and (consp object) (fort-p (car object))) (car object))
        (t nil)))

;; On the server T for the assertions (#$reformulatorEquals ...) and
;; (#$reformulatorEquiv ...) and for the first as a sentence, NIL for an
;; #$isa fact and for the 48 objects of the test.
(define-defn cycl-reformulator-rule? (object)
  (let ((pred (clyc-defn-sentence-predicate object)))
    (and pred
         (ignore-errors (isa? pred #$CycLReformulationRulePredicate #$EverythingPSC))
         t)))

;; By the same reading; OpenCyc 4.0 has no fact of an #$NLSemanticPredicate
;; to ask the server with.
(define-defn cycl-nl-semantic-assertion? (object)
  (and (assertion-p object)
       (let ((pred (clyc-defn-sentence-predicate object)))
         (and pred
              (ignore-errors (isa? pred #$NLSemanticPredicate #$EverythingPSC))
              t))))

;; These answer NIL on the server for every object tried, strings, keywords
;; and lists among them (their subjects are not in OpenCyc).
;; (three optional arguments on the server; self-check arity)
(unless (fboundp 'gen-template-recipe-p)
  (defun gen-template-recipe-p (object &optional a b c) (declare (ignore object a b c)) nil))
(define-defn cyc-typicality-reference-set-property? (object) (declare (ignore object)) nil)
(define-defn doctor-me-id? (object) (declare (ignore object)) nil)
(define-defn cyc-subl-kct-metric-identifier-p (object) (declare (ignore object)) nil)

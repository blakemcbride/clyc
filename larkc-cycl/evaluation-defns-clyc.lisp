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

;;; [Clyc] More #$evaluationDefn functions. NEW, like arithmetic.lisp, whose
;;; conventions these follow: arguments come spread or as one list, a list is
;;; (#$TheList ...), a set is (#$TheSet ...), and a function that cannot
;;; evaluate its arguments throws :UNEVALUATABLE. Each was checked against the
;;; OpenCyc 4.0 server (tools/tests/answers-test.sh evaluate); where the server's result
;;; is not what one would guess, a comment says so. Numbers and quantities
;;; are in arithmetic.lisp and dates in date-defns-clyc.lisp; the
;;; natural-language functions are not written.

(defmacro define-evaluation-function (name lambda-list &body body)
  "Define NAME to take its arguments spread or as one list and bind them to
LAMBDA-LIST; a wrong number or kind of argument is unevaluatable."
  ;; Only a function of variable arity is called with one list of arguments.
  ;; One of fixed arity gets them spread, and a lone argument that is itself a
  ;; list (a formula, a #$TheList) must not be taken for the argument list.
  (let ((args (gensym "ARGS")))
    `(defun ,name (&rest ,args)
       (handler-case
           (destructuring-bind ,lambda-list
               ,(cond ((eq (first lambda-list) '&rest)
                       `(arithmetic-args ,args))
                      ;; A relation with no stored arity is called with one
                      ;; list even when its function takes a fixed number.
                      (t `(evaluation-spread-args ,args
                                                  ,(or (position-if (lambda (x) (member x '(&optional &rest)))
                                                                    lambda-list)
                                                       (length lambda-list)))))
             ,@body)
         (error () (throw-unevaluatable))))))

(defun evaluation-spread-args (args required)
  "ARGS as given to a function with REQUIRED required parameters: unwrapped when
they arrived as one list of arguments and not as one argument that is a list."
  (let ((only (and (= 1 (length args)) (first args))))
    (if (and (consp only)
             (listp (cdr (last only)))
             (if (= required 1)
                 (and (= 1 (length only)) (not (fort-p (first only))))
                 (and (/= required 1) (>= (length only) required) (not (fort-p (first only))))))
        only
        args)))

(defun evaluation-number (object)
  (if (realp object) object (throw-unevaluatable)))

(defun evaluation-string (object)
  (if (stringp object) object (throw-unevaluatable)))

(defun evaluation-set-items (object)
  ;; [Clyc] 2027-01-02 (forms test fncnt): each element once
  (cond ((and (consp object) (eq (car object) #$TheSet))
         (remove-duplicates (cdr object) :test #'equal :from-end t))
        ((eq object #$TheEmptySet) nil)   ; [Clyc] 2026-12-29
        (t (throw-unevaluatable))))

(defun evaluation-make-set (items)
  (cons #$TheSet (remove-duplicates items :test #'equal :from-end t)))

;; [Clyc] 2027-01-02 (forms test lstcnt, and 12 direct probes): the set the
;; server gives for a union, an intersection, a difference or the extent of
;; an explicit set has each element once, in the canonicalizer's order
;; (constants, reified terms, numbers, strings, other terms):
;; (#$SetOrCollectionIntersection2Fn (#$TheSet 3 #$Dog "b" 1 #$Cat "a") ...)
;; is (#$TheSet #$Dog #$Cat 1 3 "a" "b").
(defun evaluation-make-sorted-set (items)
  (let ((items (remove-duplicates items :test #'equal :from-end t)))
    (cons #$TheSet
          (or (ignore-errors (stable-sort (copy-list items) #'canon-term-<))
              items))))

(defun evaluation-make-list (items)
  ;; [Clyc] 2026-12-30 (forms test evdirect): a list with nothing in it is
  ;; #$TheEmptyList on the server, by name and through the evaluator
  ;; ((#$RestOfListFn (#$TheList 1)), (#$ReverseListFn (#$TheList)),
  ;; (#$JoinListsFn (#$TheList) (#$TheList))).
  (if items (cons #$TheList items) #$TheEmptyList))

;;; Numbers

(defun sqrt-of-number (x)
  (when (minusp x) (throw-unevaluatable))
  ;; [Clyc] the whole root of an integer is an integer, of a float a float
  ;; (the server: 4 for 16, 2.0 for 4.0)
  (let ((root (sqrt (coerce x 'double-float))))
    (if (and (integerp x) (= root (ffloor root)))
        (truncate root)
        (arithmetic-result root))))

;; [Clyc] 2027-01-02 (forms test mathcnt): also of a range without a unit,
;; end by end ((#$Unity 2 8) gives (#$Unity 1.4142135623730951
;; 2.8284271247461903), (#$Unity 16) gives 4); with a unit there is no value
;; ((#$Meter 16)).
(define-evaluation-function cyc-sqrt (x)
  (if (not (consp x))
      (sqrt-of-number (evaluation-number x))
      (multiple-value-bind (unit low high) (parse-quantity x)
        (when unit (throw-unevaluatable))
        (make-quantity nil (sqrt-of-number low) (sqrt-of-number high) t))))

;; [Clyc] 2027-01-02 (mathcnt): also of a quantity, as on the server: of
;; (#$Meter 4) it is ((#$PerFn #$Unity #$Meter) 0.25), of ((#$PerFn #$Meter
;; #$SecondsDuration) 4) it is ((#$PerFn #$SecondsDuration #$Meter) 0.25), of
;; a range the ends change places, and a range that holds 0 has none. It had
;; no value for anything but a plain number.
(define-evaluation-function cyc-inverse (x)
  (if (not (consp x))
      (arithmetic-result (/ 1 (evaluation-number x)))
      (multiple-value-bind (unit low high) (parse-quantity x)
        (when (<= low 0 high) (throw-unevaluatable))
        (make-quantity (cond ((null unit) nil)
                             ((and (consp unit) (eq (first unit) #$PerFn) (= 3 (length unit)))
                              (list #$PerFn (third unit) (second unit)))
                             (t (list #$PerFn #$Unity unit)))
                       (arithmetic-result (/ 1 high))
                       (arithmetic-result (/ 1 low))))))

;; [Clyc] 2026-12-30 (evalall): with two numbers a range,
;; (#$Percent 3 7) = (#$Unity 0.03 0.07).
(define-evaluation-function cyc-percent (&rest numbers)
  (destructuring-bind (x &optional (y nil y?)) numbers
    ;; [Clyc] 2027-01-02 (mathcnt): tidied, (#$Percent 44.3) is 0.443 on
    ;; the server and not 0.44299999999999995
    (if y?
        (list #$Unity
              (clean-float (arithmetic-result (/ (evaluation-number x) 100)))
              (clean-float (arithmetic-result (/ (evaluation-number y) 100))))
        (clean-float (arithmetic-result (/ (evaluation-number x) 100))))))

(define-evaluation-function cyc-residue (x y)
  (arithmetic-result (rem (evaluation-number x) (evaluation-number y))))

(define-evaluation-function cyc-greatest-common-divisor (&rest numbers)
  (unless (every #'integerp numbers) (throw-unevaluatable))
  (apply #'gcd numbers))

(define-evaluation-function cyc-least-common-multiple (&rest numbers)
  (unless (every #'integerp numbers) (throw-unevaluatable))
  (apply #'lcm numbers))

(define-evaluation-function cyc-random-integer (n)
  (unless (and (integerp n) (plusp n)) (throw-unevaluatable))
  (random n))

;;; Strings

(define-evaluation-function cyc-string-upcase (s) (string-upcase (evaluation-string s)))
(define-evaluation-function cyc-string-downcase (s) (string-downcase (evaluation-string s)))

(define-evaluation-function cyc-trim-whitespace (s)
  (string-trim '(#\Space #\Tab #\Newline #\Return) (evaluation-string s)))

(define-evaluation-function cyc-string-concat (&rest strings)
  (apply #'concatenate 'string (mapcar #'evaluation-string strings)))

(define-evaluation-function cyc-substring (string start &optional end)
  (let ((string (evaluation-string string)))
    (subseq string start end)))

(define-evaluation-function cyc-string-to-integer (s)
  (let ((value (parse-integer (evaluation-string s) :junk-allowed nil)))
    value))

(define-evaluation-function cyc-string-to-real-number (s)
  (let* ((*read-eval* nil)
         (*read-default-float-format* 'double-float)
         ;; [Clyc] 2027-01-02 (fncnt): blanks around the number and commas
         ;; in it are passed over, as on the server ("1,000" is 1000,
         ;; "  7" is 7)
         (s (remove #\, (string-trim " " (evaluation-string s)))))
    (unless (every (lambda (c) (or (digit-char-p c) (find c "+-.eEdD/"))) s)
      (throw-unevaluatable))
    (let ((value (read-from-string s)))
      (if (realp value) (arithmetic-result value) (throw-unevaluatable)))))

(define-evaluation-function cyc-real-number-to-string (x)
  (princ-to-string (evaluation-number x)))

(define-evaluation-function cyc-replace-substring (string old new)
  (let ((string (evaluation-string string))
        (old (evaluation-string old))
        (new (evaluation-string new)))
    (when (zerop (length old)) (throw-unevaluatable))
    (with-output-to-string (out)
      (loop with start = 0
            for position = (search old string :start2 start)
            do (write-string string out :start start :end (or position (length string)))
            while position
            do (write-string new out)
               (setf start (+ position (length old)))))))

(define-evaluation-function cyc-pre-remove (string prefix)
  (let ((string (evaluation-string string))
        (prefix (evaluation-string prefix)))
    (if (and (<= (length prefix) (length string))
             (string= prefix string :end2 (length prefix)))
        (subseq string (length prefix))
        string)))

(define-evaluation-function cyc-post-remove (string suffix)
  (let ((string (evaluation-string string))
        (suffix (evaluation-string suffix)))
    (if (and (<= (length suffix) (length string))
             (string= suffix string :start2 (- (length string) (length suffix))))
        (subseq string 0 (- (length string) (length suffix)))
        string)))

;; [Clyc] 2027-01-02 (forms test strcnt): the function has two arguments, the
;; string and a list of separator strings; with one it had no value in a
;; query. As the server does it (probed): the string is cut at every place
;; one of the separators stands, empty pieces are kept ("one  two" at " "
;; gives "one" "" "two"; " a b " gives "" "a" "b" ""), no separators give
;; the string whole, and a second argument that is no list (a string, a
;; (#$TheSet ...)) or a separator that is no string gives no value.
(define-evaluation-function cyc-string-tokenize (string separators)
  (let ((string (evaluation-string string))
        (separators (cond ((eq separators #$TheEmptyList) nil)
                          ((and (consp separators) (eq (first separators) #$TheList))
                           (rest separators))
                          (t (throw-unevaluatable)))))
    (unless (every (lambda (separator) (and (stringp separator) (plusp (length separator))))
                   separators)
      (throw-unevaluatable))
    (evaluation-make-list
     (loop with tokens = nil
           with start = 0
           with position = 0
           while (< position (length string))
           do (let ((separator (find-if (lambda (separator)
                                          (let ((end (+ position (length separator))))
                                            (and (<= end (length string))
                                                 (string= separator string :start2 position :end2 end))))
                                        separators)))
                (cond (separator
                       (push (subseq string start position) tokens)
                       (setf position (+ position (length separator))
                             start position))
                      (t (incf position))))
           finally (return (nreverse (cons (subseq string start) tokens)))))))

(define-evaluation-function cyc-substring-predicate (sub string)
  (and (search (evaluation-string sub) (evaluation-string string)) t))

(define-evaluation-function cyc-substring-case-insensitive-predicate (sub string)
  (and (search (evaluation-string sub) (evaluation-string string) :test #'char-equal) t))

(define-evaluation-function cyc-prefix-substring (sub string)
  (let ((sub (evaluation-string sub)) (string (evaluation-string string)))
    (and (<= (length sub) (length string))
         (string= sub string :end2 (length sub)))))

(define-evaluation-function cyc-suffix-substring (sub string)
  (let ((sub (evaluation-string sub)) (string (evaluation-string string)))
    (and (<= (length sub) (length string))
         (string= sub string :start2 (- (length string) (length sub))))))

(define-evaluation-function cyc-string-precedes (a b)
  (and (string< (evaluation-string a) (evaluation-string b)) t))

(define-evaluation-function cyc-string-precedes-case-insensitive (a b)
  (and (string-lessp (evaluation-string a) (evaluation-string b)) t))

;;; Lists

(define-evaluation-function cyc-list-rest (list)
  (let ((items (arithmetic-el-list-items list)))
    (if items (evaluation-make-list (rest items)) (throw-unevaluatable))))

(define-evaluation-function cyc-list-reverse (list)
  (evaluation-make-list (reverse (arithmetic-el-list-items list))))

;; [Clyc] 2027-01-02 (lstcnt): of an item that stands more than once the last
;; stays, and nothing is put in order, as on the server: (#$TheList 1 5 2
;; #$Cat 13 5) gives (#$TheSet 1 2 #$Cat 13 5).
(define-evaluation-function cyc-list-member-set (list)
  ;; CL's REMOVE-DUPLICATES, which keeps the last; the one of this package
  ;; keeps the first, as SubL's does
  (cons #$TheSet (cl:remove-duplicates (copy-list (arithmetic-el-list-items list)) :test #'equal)))

;; Positions count from 1 and the end is included, as on the server:
;; (#$SublistFromToFn (#$TheList 1 2 3 4) 1 3) is (#$TheList 1 2 3).
(define-evaluation-function cyc-list-subseq (list start end)
  ;; [Clyc] 2027-01-02 (lstcnt): an end before the start has no value on the
  ;; server ((#$SublistFromToFn (#$TheList (#$Meter 3) -4) 2 1)); it gave
  ;; the empty list.
  (when (< end start) (throw-unevaluatable))
  (evaluation-make-list (subseq (arithmetic-el-list-items list) (1- start) end)))

(define-evaluation-function cyc-position (item list)
  (let ((position (position item (arithmetic-el-list-items list) :test #'equal)))
    (if position (1+ position) (throw-unevaluatable))))

(define-evaluation-function cyc-list-search (sublist list)
  (let ((sub (arithmetic-el-list-items sublist))
        (items (arithmetic-el-list-items list)))
    (evaluation-make-list
     (loop for start from 0 to (- (length items) (length sub))
           when (equal sub (subseq items start (+ start (length sub))))
             collect (1+ start)))))

;; ASSUMPTION for this and the next: the list comes first and the sublist
;; second. The server says (#$subLists (#$TheList 2 3) (#$TheList 1 2 3)) is
;; not true, which fits that order and not the other.
(define-evaluation-function cyc-sublist? (list sublist)
  (and (search (arithmetic-el-list-items sublist) (arithmetic-el-list-items list) :test #'equal) t))

(define-evaluation-function cyc-initial-sublist? (list sublist)
  (let ((sub (arithmetic-el-list-items sublist))
        (items (arithmetic-el-list-items list)))
    (and (<= (length sub) (length items))
         (equal sub (subseq items 0 (length sub))))))

;;; Sets

(define-evaluation-function cyc-set-union (&rest sets)
  (evaluation-make-sorted-set (loop for set in sets append (evaluation-set-items set))))

;; [Clyc] 2026-12-29 (answers test emptyset): when nothing is left the
;; server's value is #$TheEmptySet, not (#$TheSet).
(defun evaluation-make-set-or-empty (items)
  (if items (evaluation-make-sorted-set items) #$TheEmptySet))

(define-evaluation-function cyc-set-intersection (a b)
  (let ((b-items (evaluation-set-items b)))
    (evaluation-make-set-or-empty (remove-if-not (lambda (item) (member item b-items :test #'equal))
                                                 (evaluation-set-items a)))))

(define-evaluation-function cyc-set-difference (a b)
  (let ((b-items (evaluation-set-items b)))
    (evaluation-make-set-or-empty (remove-if (lambda (item) (member item b-items :test #'equal))
                                             (evaluation-set-items a)))))

;; The server returns the set itself for an explicit set, and the elements
;; found for a set given by a condition.
(define-evaluation-function cyc-set-extent (set)
  (let ((set (nart-expand set)))
    (cond ((and (consp set) (member (car set) (list #$TheSetOf #$TheCollectionOf)))
           (evaluation-make-set (the-set-of-elements-by-query set *mt*)))
          ;; [Clyc] 2026-12-30 (evalall 382 and 211): the extent of a
          ;; collection is its instances, as on the server
          ((clyc-evaluation-collection? set)
           (evaluation-make-set (clyc-evaluation-collection-instances set)))
          (t (evaluation-make-sorted-set (copy-list (evaluation-set-items set)))))))

(defun clyc-evaluation-collection? (object)
  (and (fort-p object) (ignore-errors (isa? object #$Collection #$InferencePSC)) t))

(defun clyc-evaluation-collection-instances (collection)
  ;; (those seen from the microtheory of the evaluation: the server gives
  ;; #$ThePrototypicalDog for #$Dog, not the dogs of other microtheories)
  (ignore-errors (all-instances collection)))

;;; Formulas

(define-evaluation-function cyc-relation-arg (n formula)
  ;; [Clyc] 2027-01-02 (fncnt): of a reified term too ((#$FormulaArgFn 0
  ;; (#$JuvenileFn #$PlanetMars)) is #$JuvenileFn)
  (let ((formula (nart-expand formula)))
    (unless (and (integerp n) (consp formula) (<= 0 n) (< n (length formula)))
      (throw-unevaluatable))
    (nth n formula)))

(define-evaluation-function cyc-relation-args-list (formula)
  (let ((formula (nart-expand formula)))
    (unless (consp formula) (throw-unevaluatable))
    (evaluation-make-list (copy-list (cdr formula)))))

(define-evaluation-function cyc-relation-arg-set (formula)
  (let ((formula (nart-expand formula)))
    (unless (consp formula) (throw-unevaluatable))
    (evaluation-make-set (copy-list (cdr formula)))))

(define-evaluation-function cyc-make-formula (operator args)
  ;; [Clyc] 2027-01-02 (fncnt): no value when the relation takes another
  ;; number of arguments ((#$MakeFormulaFn #$isa (#$TheList (#$TheList 1
  ;; 2))) and with an empty list)
  (let ((items (copy-list (arithmetic-el-list-items args))))
    (when (and (fort-p operator)
               (let ((arity (ignore-errors (arity operator))))
                 (and (integerp arity)
                      (not (ignore-errors (variable-arity? operator)))
                      (/= arity (length items)))))
      (throw-unevaluatable))
    (cons operator items)))

(define-evaluation-function cyc-substitute-formula (new old formula)
  ;; [Clyc] 2027-01-02 (forms test fncnt): a function term is found whether
  ;; it stands reified or written out; the canonicalizer reifies the one
  ;; given as OLD and leaves the one inside a quotation
  (subst new old (nart-expand formula)
         :test (lambda (a b) (or (equal a b) (equal (nart-expand a) (nart-expand b))))))

;; The server's argument order: (#$SubstituteFormulaArgFn 2 #$Thing <formula>).
(define-evaluation-function cyc-substitute-formula-arg (n new formula)
  (let ((formula (copy-list (nart-expand formula))))
    (unless (integerp n) (throw-unevaluatable))
    ;; [Clyc] 2026-12-29 (sweep quat, answers test substfam): a place the
    ;; formula does not have leaves it as it is on the server (5, -1); it
    ;; was not evaluatable here.
    (when (and (<= 0 n) (< n (length formula)))
      (setf (nth n formula) new))
    formula))

;; CYC-DIFFERENT is in evaluation-defns.lisp.

;; [Clyc] #$differentSymbols has no fixed arity, so its arguments come as one
;; list; (#$differentSymbols #$Dog #$Dog) was true.
(define-evaluation-function cyc-different-symbols (&rest items)
  (when (and (null (rest items)) (listp (first items)))
    (setf items (first items)))
  (loop for (item . rest) on items
        never (member item rest :test #'equal)))

;; [Clyc] NEW 2026-12-29. One of the three #$evaluationDefn functions the KB
;; names for #$conceptTaggingIrrelevantTerm; LarKC has none of them. From the
;; server's answers for 30 terms of every kind (answers test ctagfam): true
;; of a term made with #$InstanceNamedFn or #$InstanceNamedFn-Ternary, false
;; of everything else, so that an assert of
;; (#$conceptTaggingIrrelevantTerm #$Dog) is refused as an evaluatable
;; sentence that is false (assertcount-test.sh asrtsweep3, evalasrt).
(defun concept-tagging-irrelevant-term? (term)
  (let ((formula (if (nart-p term) (nart-hl-formula term) term)))
    (and (consp formula)
         (member (car formula) (list #$InstanceNamedFn #$InstanceNamedFn-Ternary))
         t)))

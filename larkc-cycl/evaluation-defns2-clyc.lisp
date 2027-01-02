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

;;; [Clyc] A second file of functions the KB names with #$evaluationDefn and
;;; that LarKC did not ship. NEW. Each was asked of the OpenCyc 4.0 server
;;; (tools/tests/answers-test.sh evaluate2) and written to give the same
;;; value; where the server's own function gives nothing although the KB's
;;; comment says what it should do, this one does what the comment says, and
;;; a note says so.

(defun evaluation-apply (function &rest arguments)
  "The value of the evaluatable FUNCTION on ARGUMENTS, or a throw to :UNEVALUATABLE."
  (multiple-value-bind (value valid?) (cyc-evaluate (cons function arguments))
    (if valid? value (throw-unevaluatable))))

(defun evaluation-holds? (predicate arg1 arg2)
  "Whether (PREDICATE ARG1 ARG2) is true. Numbers are compared directly."
  (cond ((and (realp arg1) (realp arg2) (eq predicate #$greaterThan)) (> arg1 arg2))
        ((and (realp arg1) (realp arg2) (eq predicate #$lessThan)) (< arg1 arg2))
        ((and (realp arg1) (realp arg2) (eq predicate #$greaterThanOrEqualTo)) (>= arg1 arg2))
        ((and (realp arg1) (realp arg2) (eq predicate #$lessThanOrEqualTo)) (<= arg1 arg2))
        (t (and (new-cyc-query (list predicate arg1 arg2) #$EverythingPSC) t))))

(defun evaluation-el-list (items)
  (if items (cons #$TheList items) #$TheEmptyList))

(defun evaluation-list-items (object)
  (if (eq object #$TheEmptyList) nil (arithmetic-el-list-items object)))

;;; Strings

(defun map-words (function string)
  "STRING with each run of non-space characters replaced by FUNCTION of it."
  (with-output-to-string (out)
    (let ((start 0) (length (length string)))
      (loop while (< start length)
            do (let ((end (or (position #\Space string :start start) length)))
                 (when (> end start)
                   (write-string (funcall function (subseq string start end)) out))
                 (when (< end length) (write-char #\Space out))
                 (setf start (1+ end)))))))

;; The KB's comment says small words (of, the) are left alone. The server
;; capitalizes every word, having no lexicon to tell which are small.
(define-evaluation-function cyc-capitalize-smart (string)
  (map-words (lambda (word) (concatenate 'string (string (char-upcase (char word 0))) (subseq word 1)))
             (evaluation-string string)))

(define-evaluation-function cyc-recapitalize-smart (string)
  (map-words (lambda (word)
               (concatenate 'string (string (char-upcase (char word 0))) (string-downcase (subseq word 1))))
             (evaluation-string string)))

(defun url-encode-string (string)
  "Letters, digits and - _ . = stay; every other character becomes %HH."
  (with-output-to-string (out)
    (loop for char across string
          do (if (or (and (alphanumericp char) (< (char-code char) 128))
                     (find char "-_.="))
                 (write-char char out)
                 (format out "%~:@(~2,'0x~)" (char-code char))))))

(define-evaluation-function cyc-http-url-encode (string)
  (url-encode-string (evaluation-string string)))

(define-evaluation-function cyc-html-url-encode (string)
  (url-encode-string (evaluation-string string)))

(define-evaluation-function cyc-http-url-decode (string)
  (let ((string (evaluation-string string)))
    (with-output-to-string (out)
      (let ((i 0) (length (length string)))
        (loop while (< i length)
              do (let ((char (char string i)))
                   (cond ((char= char #\+) (write-char #\Space out) (incf i))
                         ;; [Clyc] 2027-01-02 (fncnt): a % that is not
                         ;; followed by two hex digits leaves no value
                         ;; ("%zz")
                         ((and (char= char #\%) (<= (+ i 3) length)
                               (not (and (digit-char-p (char string (+ i 1)) 16)
                                         (digit-char-p (char string (+ i 2)) 16))))
                          (throw-unevaluatable))
                         ((and (char= char #\%) (<= (+ i 3) length)
                               (parse-integer string :start (1+ i) :end (+ i 3) :radix 16 :junk-allowed t))
                          (write-char (code-char (parse-integer string :start (1+ i) :end (+ i 3) :radix 16)) out)
                          (incf i 3))
                         (t (write-char char out) (incf i)))))))))

(define-evaluation-function cyc-remove-html-tags (string)
  (let ((string (evaluation-string string)) (in-tag? nil))
    (with-output-to-string (out)
      (loop for char across string
            do (cond ((char= char #\<) (setf in-tag? t))
                     ((char= char #\>) (setf in-tag? nil))
                     ((not in-tag?) (write-char char out)))))))

(defun stringify-term (object out)
  (let ((object (if (nart-p object) (nart-hl-formula object) object)))
    (cond ((stringp object) (write-string object out))
          ((constant-p object) (write-string (constant-name object) out))
          ((consp object)
           (write-char #\( out)
           (loop for (item . rest) on object
                 do (if (stringp item) (prin1 item out) (stringify-term item out))
                    (when rest (write-char #\Space out)))
           (write-char #\) out))
          (t (let ((*print-pretty* nil)) (princ object out))))))

;; A string is itself; anything else is as it prints, constants with their
;; #$: the server gives "#$Dog" for #$Dog.
(define-evaluation-function cyc-stringify-fn (object)
  (if (stringp object)
      object
      ;; [Clyc] 2027-01-02 (fncnt): a reified term as the server prints it,
      ;; "#<(#$JuvenileFn #$Dog)>"
      (let ((*print-pretty* nil) (*package* (find-package :clyc)))
        (if (nart-p object)
            (format nil "#<~a>" (prin1-to-string (nart-expand object)))
            (prin1-to-string (nart-expand object))))))

;; The server gives nothing for this function. Written from the KB's comment.
(define-evaluation-function hex-int-from-string (string)
  (parse-integer (evaluation-string string) :radix 16))

;; The two below give nothing on the server, even for the plainest case.
;; Written from their names and from the case-sensitive pair.
(define-evaluation-function cyc-prefix-substring-case-insensitive (sub string)
  (let ((sub (evaluation-string sub)) (string (evaluation-string string)))
    (and (<= (length sub) (length string))
         (string-equal sub string :end2 (length sub)))))

(define-evaluation-function cyc-suffix-substring-case-insensitive (sub string)
  (let ((sub (evaluation-string sub)) (string (evaluation-string string)))
    (and (<= (length sub) (length string))
         (string-equal sub string :start2 (- (length string) (length sub))))))

(define-evaluation-function cyc-subword-predicate (sub string)
  "Whether SUB occurs in STRING with white space or an end of the string on each side."
  (let ((sub (evaluation-string sub)) (string (evaluation-string string)))
    (and (plusp (length sub))
         (loop for start = 0 then (1+ position)
               ;; [Clyc] 2027-01-02 (forms test strcnt): without regard to
               ;; case, as on the server: "doherty" is a subword of
               ;; "Shannen Doherty" (13 such questions)
               for position = (search sub string :start2 start :test #'char-equal)
               while position
               thereis (and (or (zerop position)
                                (char= #\Space (char string (1- position))))
                            (or (= (+ position (length sub)) (length string))
                                (char= #\Space (char string (+ position (length sub))))))))))

;;; Lists and sets

(define-evaluation-function cyc-list-second (list)
  (let ((items (arithmetic-el-list-items list)))
    (if (cdr items) (second items) (throw-unevaluatable))))

(defun evaluation-term< (a b)
  "An order for the items of a set: numbers by value and before everything
else, the rest by how they print."
  (cond ((and (realp a) (realp b)) (< a b))
        ((realp a) t)
        ((realp b) nil)
        (t (string< (with-output-to-string (out) (stringify-term a out))
                    (with-output-to-string (out) (stringify-term b out))))))

;; The server gives (#$TheList 1 2 3) for (#$TheSet 3 1 2).
(define-evaluation-function cyc-set-element-list (set)
  ;; (a collection gives its instances, as CYC-SET-EXTENT does)
  (when (clyc-evaluation-collection? set)
    (return-from cyc-set-element-list
      (evaluation-el-list (clyc-evaluation-collection-instances set))))
  ;; [Clyc] 2027-01-02 (lstcnt): the elements as they stand, each once. The
  ;; server does not put them in order here: asked by name it gives 15
  ;; constants, 12 strings and 10 numbers back as written. In a query the
  ;; canonicalizer has put the set in order before this is called, which is
  ;; why (#$TheSet 3 1 2) gives (#$TheList 1 2 3) there.
  (evaluation-el-list (remove-duplicates (copy-list (evaluation-set-items set))
                                         :test #'equal :from-end t)))

(define-evaluation-function cyc-sort-set-via-bin-pred-fn (set predicate)
  (evaluation-el-list
   (stable-sort (sort (copy-list (evaluation-set-items set)) #'evaluation-term<)
                (lambda (a b) (evaluation-holds? predicate a b)))))

(defun evaluation-sort-by (items predicate function)
  (mapcar #'car
          (stable-sort (mapcar (lambda (item) (cons item (evaluation-apply function item))) items)
                       (lambda (a b) (evaluation-holds? predicate a b))
                       :key #'cdr)))

;; The server gives #$TheEmptyList for every #$SortFn expression tried and
;; nothing for #$ExtremeMemberFn and the two map functions. These four do
;; what the KB's comments describe.
(define-evaluation-function cyc-sort (set predicate function)
  (evaluation-el-list
   (evaluation-sort-by (sort (copy-list (evaluation-set-items set)) #'evaluation-term<)
                       predicate function)))

(define-evaluation-function cyc-extreme-member (list predicate function)
  (let ((sorted (evaluation-sort-by (copy-list (evaluation-list-items list)) predicate function)))
    (if sorted (first sorted) (throw-unevaluatable))))

(define-evaluation-function cyc-map-function-over-list (function list)
  (evaluation-el-list
   (mapcar (lambda (item) (evaluation-apply function item)) (evaluation-list-items list))))

(define-evaluation-function cyc-map-function-over-set (function set)
  (evaluation-make-set
   (sort (mapcar (lambda (item) (evaluation-apply function item)) (evaluation-set-items set))
         #'evaluation-term<)))

;; The function gets the item first and the running result second:
;; with #$DifferenceFn, the list 2 4 6 8 and the seed 1 the server gives 5.
(define-evaluation-function cyc-apply-function-recursively (list seed function)
  (let ((result seed))
    (dolist (item (evaluation-list-items list))
      (setf result (evaluation-apply function item result)))
    result))

(define-evaluation-function cyc-n-random-integers (n max)
  (let ((pool (loop for i from 0 below max collect i))
        (result nil))
    (loop repeat (min n max)
          do (let ((pick (nth (random (length pool)) pool)))
               (push pick result)
               (setf pool (remove pick pool))))
    (evaluation-el-list (nreverse result))))

(define-evaluation-function el-list-to-subl-list (list)
  (copy-list (evaluation-list-items list)))

;;; Formulas and terms

(define-evaluation-function cyc-relation-expression-arity (formula)
  (let ((formula (nart-expand formula)))
    (if (consp formula) (length (cdr formula)) (throw-unevaluatable))))

(define-evaluation-function cyc-quoted-relation-expression-arity (formula)
  (let* ((formula (nart-expand formula))
         (formula (if (and (consp formula) (eq (first formula) #$Quote)) (second formula) formula)))
    (if (consp formula) (length (cdr formula)) (throw-unevaluatable))))

(defun substitute-at-arg-position (formula position new)
  (if (null position)
      new
      (let ((n (first position)))
        ;; [Clyc] 2027-01-02 (fncnt): a place past the end changes
        ;; nothing, as on the server
        (when (and (consp formula) (integerp n) (>= n (length formula)))
          (return-from substitute-at-arg-position formula))
        (unless (and (consp formula) (integerp n) (< -1 n (length formula)))
          (throw-unevaluatable))
        (append (subseq formula 0 n)
                (list (substitute-at-arg-position (nth n formula) (rest position) new))
                (nthcdr (1+ n) formula)))))

(define-evaluation-function cyc-substitute-formula-arg-position (arg-position new formula)
  (substitute-at-arg-position (nart-expand formula) (evaluation-list-items arg-position) new))

(define-evaluation-function cyc-substitute-from-list (expression pairs)
  (let ((result (nart-expand expression)))
    (dolist (pair (evaluation-list-items pairs))
      (destructuring-bind (new old) (evaluation-list-items pair)
        (setf result (subst new old result :test #'equal))))
    result))

(define-evaluation-function cyc-el-variable-fn (constant)
  (if (constant-p constant)
      (intern (concatenate 'string "?" (string-upcase (constant-name constant))) :clyc)
      (throw-unevaluatable)))

(define-evaluation-function cycl-to-el-fn (object)
  (cond ((assertion-p object) (assertion-el-formula object))
        (t (nart-expand object))))

;; For #$definingTimeUnit, whose assertions all have the direction :code,
;; the server gives the empty list; assertions of that direction are left out.
(define-evaluation-function cyc-relation-tuples (predicate)
  (evaluation-el-list
   (loop for assertion in (gather-predicate-extent-index predicate)
         unless (eq :code (assertion-direction assertion))
           collect (evaluation-el-list (copy-list (rest (gaf-formula assertion)))))))

(define-evaluation-function cyc-collection-denoting-unary-function-for (collection)
  (let ((functions (with-every-mt-relevant (pred-values collection #$resultGenl 2 1))))
    (if (and functions (null (cdr functions)))
        (first functions)
        (throw-unevaluatable))))

(define-evaluation-function cyc-individual-denoting-unary-function-for (collection)
  (let ((functions (remove-if-not (lambda (function)
                                    (and (fort-p function)
                                         (isa-in-any-mt? function #$IndividualDenotingFunction)))
                                  (with-every-mt-relevant (pred-values collection #$resultIsa 2 1)))))
    (if (and functions (null (cdr functions)))
        (first functions)
        (throw-unevaluatable))))

(define-evaluation-function generate-phrase-defn (object)
  (or (generate-phrase object) (throw-unevaluatable)))

(define-evaluation-function generate-names-for-term (term)
  ;; [Clyc] 2027-01-02 (evalall): a number has no names to ask for; the
  ;; server does not evaluate (#$NamesForTermFn 3).
  (when (numberp term) (throw-unevaluatable))
  (evaluation-el-list
   (remove-duplicates
    (remove-if-not #'stringp
                   (with-every-mt-relevant
                     (loop for predicate in (adjoin #$termStrings (all-spec-predicates #$termStrings))
                           when (fort-p predicate)
                             ;; [Clyc] 2026-12-30: in the order the index
                             ;; holds them, as the server gives them
                             ;; (`pred-values` gives the reverse of it;
                             ;; evaluate2, the names of #$Dog)
                             append (reverse (pred-values term predicate 1 2)))))
    :test #'equal :from-end t)))

(defun wff-assertive? (&rest arguments)
  "Whether the well-formedness checker makes assertions of its own to admit a sentence. It does not."
  (declare (ignore arguments))
  nil)

;;; Chains through a hierarchy

(defun specialization-lists (items below?)
  "Every maximal chain among ITEMS, most specific first. BELOW? says whether
its first argument is properly under its second."
  (flet ((covers (item)
           (let ((above (remove-if-not (lambda (other) (funcall below? item other)) items)))
             (remove-if (lambda (candidate)
                          (some (lambda (other) (funcall below? other candidate)) above))
                        above))))
    (let ((result nil))
      (labels ((walk (item path)
                 (let ((next (covers item)))
                   (if next
                       (dolist (up next) (walk up (cons item path)))
                       (push (reverse (cons item path)) result)))))
        (dolist (item items)
          (unless (some (lambda (other) (funcall below? other item)) items)
            (walk item nil))))
      (nreverse result))))

(define-evaluation-function cyc-collection-subsumption-paths (set)
  (let ((items (evaluation-set-items set)))
    (evaluation-make-set
     (mapcar #'evaluation-el-list
             (specialization-lists items
                                   (lambda (a b)
                                     (and (not (equal a b))
                                          (with-every-mt-relevant (genl? a b))
                                          (not (with-every-mt-relevant (genl? b a))))))))))

(define-evaluation-function cyc-predicate-subsumption-paths (set)
  (let ((items (evaluation-set-items set)))
    (evaluation-make-set
     (mapcar #'evaluation-el-list
             (specialization-lists items
                                   (lambda (a b)
                                     (and (not (equal a b))
                                          (with-every-mt-relevant (genl-predicate? a b))
                                          (not (with-every-mt-relevant (genl-predicate? b a))))))))))

(define-evaluation-function cyc-provable-via-defns (sentence)
  (let ((sentence (nart-expand sentence)))
    (unless (and (consp sentence) (= 3 (length sentence)) (fort-p (third sentence)))
      (throw-unevaluatable))
    ;; Without the shortcut that admits a term merely asserted to be an
    ;; instance: (#$isa #$Dog #$Collection) is not provable this way.
    (cond ((eq (first sentence) #$isa)
           (let ((*permitting-denotational-terms-admitted-by-defn-via-isa?* nil))
             (and (defns-admit? (third sentence) (second sentence) #$EverythingPSC) t)))
          ((eq (first sentence) #$quotedIsa)
           (let ((*permitting-denotational-terms-admitted-by-defn-via-isa?* nil))
             (and (quoted-defns-admit? (third sentence) (second sentence) #$EverythingPSC) t)))
          (t (throw-unevaluatable)))))

(define-evaluation-function cyc-kb-orthogonal (col1 col2)
  (and (fort-p col1) (fort-p col2)
       (not (genl? col1 col2))
       (not (genl? col2 col1))
       (not (disjoint-with? col1 col2))))

;;; Numbers

(defun round-to-power-of-ten (number power)
  "NUMBER to the nearest multiple of ten to the POWER, a half going to the even side."
  (let* ((unit (expt 10 power))
         (rounded (* unit (round (rational number) unit))))
    (if (and (floatp number) (not (integerp rounded)))
        (coerce rounded 'double-float)
        rounded)))

(define-evaluation-function cyc-round-closest-to-nth-decimal (quantity places)
  (multiple-value-bind (unit low high) (parse-quantity quantity)
    ;; [Clyc] 2026-12-30 (evalall 364): a whole number comes back as a float
    ;; on the server once the number times ten to the PLACES reaches 2^24
    ;; ((... 3 6) is 3, (... 3 7) is 3.0, (... 1234 4) is 1234, (... 1234 5)
    ;; is 1234.0; 75 cases asked).
    ;; [Clyc] 2027-01-02 (forms test mathcnt, 24 probes): to tens or
    ;; hundreds the result is a decimal (41 to -1 is 40.0, 5 to -1 is 0.0);
    ;; a decimal number is first multiplied by ten to the PLACES and that
    ;; product tidied before the half goes to the even side, so 2.675 to 2
    ;; places is 2.68 (267.5, not 267.49999999999997) and 1.005 is 1; and a
    ;; whole result of 2^24 or more is a decimal.
    (flet ((decimal (number)
             (let ((rounded (if (and (floatp number) (integerp places) (plusp places))
                                (let ((value (/ (round (rational (clean-float (* number (expt 10 places)))))
                                                (expt 10 places))))
                                  (if (integerp value) value (coerce value 'double-float)))
                                (round-to-power-of-ten number (- places)))))
               (cond ((and (integerp places) (plusp places) (integerp number) (integerp rounded)
                           (>= (abs (* number (expt 10 places))) (expt 2 24)))
                      (coerce rounded 'double-float))
                     ((and (integerp places) (minusp places))
                      (coerce rounded 'double-float))
                     ((and (integerp rounded) (>= (abs rounded) (expt 2 24)))
                      (coerce rounded 'double-float))
                     (t rounded)))))
      (make-quantity unit (decimal low) (decimal high)))))

(defun round-to-significant-digits (number digits)
  (if (zerop number)
      number
      (let ((magnitude (floor (log (abs (rational number)) 10))))
        ;; LOG of a rational can be a hair off at an exact power of ten
        (when (>= (abs (rational number)) (expt 10 (1+ magnitude))) (incf magnitude))
        (when (< (abs (rational number)) (expt 10 magnitude)) (decf magnitude))
        (round-to-power-of-ten number (- magnitude (1- digits))))))

(define-evaluation-function cyc-significant-digits (digits quantity)
  ;; 2026-12-29: the number of digits is a positive integer (#$arg1Isa); the
  ;; server gives nothing for (#$SignificantDigitsFn 123.456 2), Clyc gave 2.0
  ;; (answers test evalfns3)
  (unless (and (integerp digits) (plusp digits)) (throw-unevaluatable))
  ;; [Clyc] 2027-01-02 (mathcnt): more digits than a number can hold leave
  ;; it as it is ((#$SignificantDigitsFn 123456789 6) is 6); it had no value
  (when (> digits 300) (return-from cyc-significant-digits quantity))
  (multiple-value-bind (unit low high) (parse-quantity quantity)
    (make-quantity unit
                   (round-to-significant-digits low digits)
                   (round-to-significant-digits high digits))))

;; The result keeps its floats: (#$ToleranceFn (#$Mile 100) 0.01) is (#$Mile 99.0 101.0).
(define-evaluation-function cyc-tolerance (quantity fraction)
  (multiple-value-bind (unit low high) (parse-quantity quantity)
    ;; [Clyc] 2027-01-02 (mathcnt, 9 probes): the fraction of the middle of
    ;; the quantity is taken off its low end and added to its high end,
    ;; whatever the signs ((... -10 2) is (#$Unity -30 10), (... 10 -2) is
    ;; (#$Unity -10 30), (... (#$Meter 2 4) 2) is (#$Meter -4 10)), and the
    ;; ends are tidied ((... 0.6 43.4) is (#$Unity -25.44 26.64)).
    (let* ((fraction (evaluation-number fraction))
           ;; each step tidied as the product and the difference are:
           ;; (... 5 0.8293) is (#$Unity 0.8535 9.1465)
           (delta (clean-float (abs (* (/ (+ low high) 2) fraction)))))
      (flet ((end (value)
               (if (floatp value) (clean-float value) (arithmetic-result value))))
        (make-quantity unit (end (- low delta)) (end (+ high delta)) t)))))

;; [Clyc] 2026-12-28: the walk over the facts is a function of its own
;; (UNIT-CONVERSION-REACHABLE), used also for absolute conversion and by the
;; units extension (clyc-units.lisp), which adds what follows from the
;; structure of a unit: prefixes and #$PerFn.
(defun unit-factor-number (number)
  "NUMBER, from a fact, as a rational. With the units extension a float stands
for the decimal it was written as (2.54 is 127/50), so that chains stay exact;
without it, as before, for its binary value."
  (if (clyc-extension-enabled? :units)
      (rationalize number)
      (rational number)))

(defun unit-conversion-neighbours (unit)
  "A list of (OTHER . STEP) from the #$unitMultiplicationFactor assertions that
mention UNIT: one UNIT is STEP OTHERs."
  (let ((result nil)
        (term (or (and (consp unit) (find-nart unit)) unit)))
    (when (indexed-term-p term)
      (with-every-mt-relevant
        ;; (factor SMALL TERM n): one TERM is n SMALL
        (dolist (assertion (gather-gaf-arg-index term 2 #$unitMultiplicationFactor))
          (let ((n (gaf-arg3 assertion)))
            (when (and (realp n) (not (zerop n)))
              (push (cons (nart-expand (gaf-arg1 assertion)) (unit-factor-number n)) result))))
        ;; (factor TERM BIG n): one TERM is 1/n BIG
        (dolist (assertion (gather-gaf-arg-index term 1 #$unitMultiplicationFactor))
          (let ((n (gaf-arg3 assertion)))
            (when (and (realp n) (not (zerop n)))
              (push (cons (nart-expand (gaf-arg2 assertion)) (/ (unit-factor-number n))) result))))))
    (nreverse result)))

(defun unit-conversion-reachable (from &optional to)
  "The units the facts connect FROM with, nearest first, as a list of
(UNIT . FACTOR): one FROM is FACTOR UNITs. With TO, stops when it is reached
and returns its factor alone, or NIL."
  (let* ((from (nart-expand from))
         (to (and to (nart-expand to)))
         (seen (list (cons from 1)))
         (frontier (list (cons from 1))))
    (when (and to (equal from to))
      (return-from unit-conversion-reachable 1))
    (loop while frontier
          do (let ((next nil))
               (loop for (unit . factor) in frontier
                     do (loop for (other . step) in (unit-conversion-neighbours unit)
                              do (unless (assoc other seen :test #'equal)
                                   (let ((entry (cons other (* factor step))))
                                     (when (and to (equal other to))
                                       (return-from unit-conversion-reachable (cdr entry)))
                                     (push entry seen)
                                     (push entry next)))))
               (setf frontier (nreverse next))))
    (if to nil (nreverse seen))))

(defun unit-conversion-factor (from to)
  "The number of TO units in one FROM unit, from #$unitMultiplicationFactor
assertions, each of which says how many of its first unit make one of its
second. NIL when the two are not connected."
  (if (equal from to)
      1
      (or (unit-conversion-reachable from to)
          ;; [Clyc] EXTENSION
          (and (clyc-extension-enabled? :units)
               (clyc-unit-structural-factor from to)))))

;; Absolute conversion: the value on the scale of TO of a point on the scale
;; of FROM. It differs from the conversion of an amount only where a
;; #$unitAbsoluteScaleOffset fact says the two scales have different zero
;; points: (#$unitAbsoluteScaleOffset U1 U2 N) says that the point V on the
;; scale of U1 is the point V*F + N on the scale of U2, F being the number of
;; U2 in one U1. OpenCyc has no such fact, and there the server's
;; #$AbsoluteQuantityConversionFn gives what #$QuantityConversionFn gives
;; (7200 seconds for two hours; forms-test.sh unitbase).
(defun unit-scale-offset (unit other step)
  "The number to add after multiplying a point on the scale of UNIT by STEP to
have it on the scale of OTHER; 0 when no fact gives one."
  (let ((unit-term (or (and (consp unit) (find-nart unit)) unit))
        (other-term (or (and (consp other) (find-nart other)) other)))
    (when (and (indexed-term-p unit-term) (indexed-term-p other-term))
      (with-every-mt-relevant
        (dolist (assertion (gather-gaf-arg-index unit-term 1 #$unitAbsoluteScaleOffset))
          (when (and (equal (nart-expand (gaf-arg2 assertion)) other) (realp (gaf-arg3 assertion)))
            (return-from unit-scale-offset (unit-factor-number (gaf-arg3 assertion)))))
        ;; the fact the other way round: V = W/STEP + N, so W = V*STEP - N*STEP
        (dolist (assertion (gather-gaf-arg-index other-term 1 #$unitAbsoluteScaleOffset))
          (when (and (equal (nart-expand (gaf-arg2 assertion)) unit) (realp (gaf-arg3 assertion)))
            (return-from unit-scale-offset (- (* (unit-factor-number (gaf-arg3 assertion)) step)))))))
    0))

(defun unit-absolute-conversion (from to)
  "Two values A and B: the point V on the scale of FROM is the point A*V + B on
the scale of TO. NIL when the two are not connected."
  (let ((from (nart-expand from))
        (to (nart-expand to)))
    (if (equal from to)
        (values 1 0)
        (let ((seen (list from))
              (frontier (list (list from 1 0))))
          (loop while frontier
                do (let ((next nil))
                     (loop for (unit a b) in frontier
                           do (loop for (other . step) in (unit-conversion-neighbours unit)
                                    do (unless (member other seen :test #'equal)
                                         (let* ((offset (unit-scale-offset unit other step))
                                                (entry (list other (* a step) (+ (* b step) offset))))
                                           (when (equal other to)
                                             (return-from unit-absolute-conversion
                                               (values (second entry) (third entry))))
                                           (push other seen)
                                           (push entry next)))))
                     (setf frontier (nreverse next))))
          ;; [Clyc] EXTENSION: what follows from the structure of the units,
          ;; for scales with the same zero point
          (let ((factor (and (clyc-extension-enabled? :units)
                             (clyc-unit-structural-factor from to))))
            (if factor (values factor 0) nil))))))

(define-evaluation-function cyc-quantity-conversion-absolute (unit quantity)
  (multiple-value-bind (from low high) (parse-quantity quantity)
    (let ((to (nart-expand unit)))
      (multiple-value-bind (a b) (unit-absolute-conversion (or from #$Unity) to)
        (unless a (throw-unevaluatable))
        (let ((to (if (eq to #$Unity) nil to)))
          (when (minusp a) (throw-unevaluatable))
          (if (and (integerp a) (integerp b))
              (make-quantity to (+ (* low a) b) (+ (* high a) b))
              (make-quantity to
                             (coerce (+ (* low a) b) 'double-float)
                             (coerce (+ (* high a) b) 'double-float)
                             t)))))))

;; Going to a smaller unit multiplies and keeps whole numbers whole; going to
;; a larger one divides and gives a float even when it comes out whole:
;; (#$HoursDuration 2.0) for 7200 seconds, as on the server. A plain number
;; is a quantity of #$Unity.
(define-evaluation-function cyc-quantity-conversion (unit quantity)
  (multiple-value-bind (from low high) (parse-quantity quantity)
    (let* ((to (nart-expand unit))
           (factor (unit-conversion-factor (or from #$Unity) to))
           (to (if (eq to #$Unity) nil to)))
      (unless factor (throw-unevaluatable))
      (if (integerp factor)
          (make-quantity to (* low factor) (* high factor))
          ;; [Clyc] 2027-01-02 (fncnt): the number times the factor as a
          ;; decimal, as on the server: ten seconds in days is
          ;; 1.1574074074074073E-4, not the ...75E-4 of the exact division
          (let ((factor (coerce factor 'double-float)))
            (make-quantity to (* low factor) (* high factor) t))))))

;;; Numbers in scientific notation: (#$ScientificNumberFn SIGNIFICAND EXPONENT)
;;; stands for d.ddd times ten to the EXPONENT, where the d are the digits of
;;; SIGNIFICAND. Trailing zeros count: "1200" is (#$ScientificNumberFn 1200 3).

(defun parse-scientific-string (string)
  "The significand and exponent that the number string STRING stands for."
  (let* ((string (string-trim " " string))
         (negative? (and (plusp (length string)) (char= (char string 0) #\-)))
         (body (string-left-trim "+-" string))
         (marker (position-if (lambda (char) (find char "eEdD")) body))
         (mantissa (subseq body 0 marker))
         (exponent (if marker (parse-integer body :start (1+ marker)) 0))
         (point (position #\. mantissa))
         (whole (string-left-trim "0" (subseq mantissa 0 point)))
         (fraction (if point (subseq mantissa (1+ point)) "")))
    (unless (and (plusp (length (remove #\. mantissa)))
                 (every #'digit-char-p (remove #\. mantissa)))
      (throw-unevaluatable))
    (let* ((digits (if (plusp (length whole))
                       (concatenate 'string whole fraction)
                       (string-left-trim "0" fraction)))
           (shift (if (plusp (length whole))
                      (1- (length whole))
                      (- (1+ (- (length fraction) (length (string-left-trim "0" fraction))))))))
      (if (zerop (length digits))
          (values 0 0)
          (values (* (if negative? -1 1) (parse-integer digits))
                  (+ exponent shift))))))

(defun scientific-number-parts (object)
  (let ((object (nart-expand object)))
    (if (and (consp object) (eq (first object) #$ScientificNumberFn)
             (= 3 (length object)) (integerp (second object)) (integerp (third object)))
        (values (second object) (third object))
        (throw-unevaluatable))))

(defun scientific-number-string (significand exponent marker)
  (let ((digits (princ-to-string (abs significand))))
    (format nil "~a~a~a~a~a~d"
            (if (minusp significand) "-" "")
            (char digits 0)
            (if (> (length digits) 1) "." "")
            (subseq digits 1)
            marker
            exponent)))

(define-evaluation-function cyc-scientific-number-from-string (string)
  (multiple-value-bind (significand exponent) (parse-scientific-string (evaluation-string string))
    (list #$ScientificNumberFn significand exponent)))

(define-evaluation-function cyc-scientific-number-from-subl-real (number)
  (multiple-value-bind (significand exponent)
      (parse-scientific-string
       (let ((*read-default-float-format* 'double-float))
         (if (integerp (evaluation-number number))
             (princ-to-string number)
             (princ-to-string (coerce number 'double-float)))))
    (list #$ScientificNumberFn significand exponent)))

(define-evaluation-function cyc-scientific-number-significant-digit-count (number)
  (length (princ-to-string (abs (scientific-number-parts number)))))

;; The relation has no fixed arity, so the arguments come as one list: the
;; number, which is itself a list, and perhaps the exponent marker.
(defun cyc-scientific-number-to-string (&rest args)
  (let* ((args (if (and (= 1 (length args)) (consp (first args))
                        (not (eq (first (first args)) #$ScientificNumberFn)))
                   (first args)
                   args))
         (marker (if (cdr args) (second args) "e")))
    (multiple-value-bind (significand exponent) (scientific-number-parts (first args))
      (scientific-number-string significand exponent (evaluation-string marker)))))

(define-evaluation-function cyc-scientific-number-to-subl-real (number)
  (multiple-value-bind (significand exponent) (scientific-number-parts number)
    (let ((*read-eval* nil)
          (*read-default-float-format* 'double-float))
      (coerce (read-from-string (scientific-number-string significand exponent "d")) 'double-float))))

;;; Equations

(define-evaluation-function cyc-matrix-solution (matrix)
  "The solution of the linear equations whose rows are the lists of MATRIX,
each the coefficients and then the right-hand side: the numerators of the
unknowns and then their common denominator."
  (let* ((rows (mapcar (lambda (row) (mapcar #'rational (evaluation-list-items row)))
                       (evaluation-list-items matrix)))
         (n (length rows)))
    (unless (and (plusp n) (every (lambda (row) (= (length row) (1+ n))) rows))
      (throw-unevaluatable))
    (let ((m (make-array (list n (1+ n)) :initial-contents rows)))
      (dotimes (column n)
        (let ((pivot (loop for row from column below n
                           unless (zerop (aref m row column)) return row)))
          (unless pivot (throw-unevaluatable))
          (dotimes (k (1+ n)) (rotatef (aref m column k) (aref m pivot k)))
          (let ((divisor (aref m column column)))
            (dotimes (k (1+ n)) (setf (aref m column k) (/ (aref m column k) divisor))))
          (dotimes (row n)
            (unless (= row column)
              (let ((factor (aref m row column)))
                (dotimes (k (1+ n))
                  (decf (aref m row k) (* factor (aref m column k)))))))))
      (let* ((solution (loop for row below n collect (aref m row n)))
             (denominator (reduce #'lcm (mapcar #'denominator solution))))
        (evaluation-el-list (append (mapcar (lambda (x) (* x denominator)) solution)
                                    (list denominator)))))))

(define-evaluation-function cyc-quad-coeff (point1 point2 point3)
  "The coefficients a, b and c of the parabola y = ax^2 + bx + c through three points."
  (destructuring-bind ((x1 y1) (x2 y2) (x3 y3))
      (mapcar (lambda (point) (mapcar #'rational (evaluation-list-items point)))
              (list point1 point2 point3))
    (let* ((denominator (* (- x1 x2) (- x1 x3) (- x2 x3))))
      (when (zerop denominator) (throw-unevaluatable))
      (let* ((a (/ (+ (* x3 (- y2 y1)) (* x2 (- y1 y3)) (* x1 (- y3 y2))) denominator))
             (b (/ (+ (* x3 x3 (- y1 y2)) (* x2 x2 (- y3 y1)) (* x1 x1 (- y2 y3))) denominator))
             (c (/ (+ (* x2 x3 (- x2 x3) y1) (* x3 x1 (- x3 x1) y2) (* x1 x2 (- x1 x2) y3)) denominator)))
        (evaluation-el-list (mapcar #'arithmetic-result (list a b c)))))))

;;; Dates and durations

(define-evaluation-function cyc-date-to-seconds-since-1970 (date)
  (- (date-seconds (parse-date date)) (date-seconds '(1970 1 1))))

(defun duration-seconds (quantity)
  (multiple-value-bind (unit low high) (parse-quantity quantity)
    (unless (= low high) (throw-unevaluatable))
    (* low (cond ((eq unit #$SecondsDuration) 1)
                 ((eq unit #$MinutesDuration) 60)
                 ((eq unit #$HoursDuration) 3600)
                 ((eq unit #$DaysDuration) 86400)
                 (t (throw-unevaluatable))))))

(defun elapsed-template-fields (template)
  "TEMPLATE as a list of (LETTER . WIDTH) for runs of D, H, M and S and of
single other characters, which stand for themselves."
  (let ((fields nil) (i 0))
    (loop while (< i (length template))
          do (let ((char (char-upcase (char template i))))
               (if (find char "DHMS")
                   (let ((end (or (position-if-not (lambda (c) (char-equal c char)) template :start i)
                                  (length template))))
                     (push (cons char (- end i)) fields)
                     (setf i end))
                   (progn (push (char template i) fields) (incf i)))))
    (nreverse fields)))

(defun elapsed-unit-seconds (letter)
  (ecase letter (#\D 86400) (#\H 3600) (#\M 60) (#\S 1)))

;; The server answers for a template of letters only ("HHMM") and gives
;; nothing for one with other characters ("HH:MM:SS"). Here those characters
;; stand for themselves.
(define-evaluation-function cyc-time-elapsed-encode-string (template quantity)
  (let ((remaining (duration-seconds quantity))
        (fields (elapsed-template-fields (evaluation-string template))))
    (unless (and (integerp remaining) (some #'consp fields)) (throw-unevaluatable))
    (with-output-to-string (out)
      (dolist (field fields)
        (if (consp field)
            (multiple-value-bind (count rest) (floor remaining (elapsed-unit-seconds (car field)))
              (format out "~v,'0d" (cdr field) count)
              (setf remaining rest))
            (write-char field out))))))

(define-evaluation-function cyc-time-elapsed-decode-string (template string)
  (let ((string (evaluation-string string))
        (position 0)
        (total 0))
    (dolist (field (elapsed-template-fields (evaluation-string template)))
      (if (consp field)
          (let ((end (+ position (cdr field))))
            (incf total (* (elapsed-unit-seconds (car field))
                           (parse-integer string :start position :end end)))
            (setf position end))
          (incf position)))
    (list #$SecondsDuration total)))

;;; [Clyc] A further group, fitted to the OpenCyc 4.0 server's answers
;;; (tools/tests/evaluate3-queries.txt).

(define-evaluation-function cyc-strings-to-phrase (list)
  (let ((strings (mapcar #'evaluation-string (evaluation-list-items list))))
    (unless strings (throw-unevaluatable))
    (format nil "~{~a~^ ~}" strings)))

(defun english-vowel-p (char)
  (find (char-downcase char) "aeiou"))

(defun english-add-suffix (base suffix)
  "BASE with SUFFIX, by the usual spelling rules: boxes, tried, making, running."
  (let* ((n (length base))
         (last (and (plusp n) (char base (1- n))))
         (before (and (> n 1) (char base (- n 2))))
         (consonant-y? (and last before (char-equal last #\y) (not (english-vowel-p before)))))
    (cond ((or (zerop n) (zerop (length suffix))) (concatenate 'string base suffix))
          ((string-equal suffix "s")
           (cond ((or (find (char-downcase last) "sxz")
                      (and before (member (string-downcase (subseq base (- n 2))) '("ch" "sh")
                                          :test #'string=)))
                  (concatenate 'string base "es"))
                 (consonant-y? (concatenate 'string (subseq base 0 (1- n)) "ies"))
                 (t (concatenate 'string base "s"))))
          ((and consonant-y? (not (char-equal (char suffix 0) #\i)))
           (concatenate 'string (subseq base 0 (1- n)) "i" suffix))
          ((not (english-vowel-p (char suffix 0)))
           (concatenate 'string base suffix))
          ((and (char-equal last #\e) before (not (english-vowel-p before)))
           (concatenate 'string (subseq base 0 (1- n)) suffix))
          ;; one vowel then one final consonant: the consonant is doubled
          ((and (>= n 3) (not (english-vowel-p last))
                (not (find (char-downcase last) "wxy"))
                (english-vowel-p before)
                (not (english-vowel-p (char base (- n 3))))
                (= 1 (count-if #'english-vowel-p base)))
           (concatenate 'string base (string last) suffix))
          (t (concatenate 'string base suffix)))))

(define-evaluation-function cyc-add-english-suffix (base suffix)
  (english-add-suffix (evaluation-string base) (evaluation-string suffix)))

(defun url-safe-base64 (bytes)
  "BYTES in base 64 with - and _ for + and /, without padding."
  (let ((alphabet "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_")
        (n (length bytes)))
    (with-output-to-string (out)
      (loop for i from 0 below n by 3
            do (let* ((b0 (aref bytes i))
                      (b1 (if (< (+ i 1) n) (aref bytes (+ i 1)) 0))
                      (b2 (if (< (+ i 2) n) (aref bytes (+ i 2)) 0))
                      (word (logior (ash b0 16) (ash b1 8) b2)))
                 (write-char (char alphabet (ldb (byte 6 18) word)) out)
                 (write-char (char alphabet (ldb (byte 6 12) word)) out)
                 (when (< (+ i 1) n) (write-char (char alphabet (ldb (byte 6 6) word)) out))
                 (when (< (+ i 2) n) (write-char (char alphabet (ldb (byte 6 0) word)) out)))))))

(defun compact-hl-external-id-string (object)
  "[Cyc] The externalized CFASL encoding of OBJECT as a short string; the same
on every Cyc image. This is the last part of an OpenCyc URI."
  (url-safe-base64
   (flexi-streams:with-output-to-sequence (stream)
     (let ((*terse-guid-serialization-enabled?* t))
       (cfasl-output-externalized object stream)))))

(defun opencyc-uri-for-term (v-term)
  (concatenate 'string "http://sw.opencyc.org/concept/"
               (compact-hl-external-id-string (if (consp v-term) (or (find-nart v-term) v-term) v-term))))

(define-evaluation-function open-cyc-uri-for-term (v-term) (opencyc-uri-for-term v-term))
(define-evaluation-function canonical-uri-for-term (v-term) (opencyc-uri-for-term v-term))

;; The option list (the first or last argument) is not used: the server's
;; answers with an empty list show only the bare tags.
(defun html-wrap (tag contents)
  (format nil "<~a>~{~a~}</~a>" tag (mapcar #'evaluation-string contents) tag))

(define-evaluation-function cyc-html-table-data (options content)
  (declare (ignore options))
  (html-wrap "td" (list content)))

(defun cyc-html-table-row-variable-arity (&rest args)
  (let ((args (arithmetic-args args)))
    (format nil "~a~%" (html-wrap "tr" (rest args)))))

(defun cyc-html-table-variable-arity (&rest args)
  (html-wrap "table" (rest (arithmetic-args args))))

(defun cyc-html-division-variable-arity (&rest args)
  (html-wrap "div" (rest (arithmetic-args args))))

(define-evaluation-function cyc-html-image (src options)
  (declare (ignore options))
  (format nil "<img src=\"~a\"></img>" (evaluation-string src)))

;; Not a function in the mathematical sense: each call for a term gives the
;; next integer. The counts live in this image only.
(defvar *next-integer-in-sequence* (make-hash-table :test #'equal))

(defun next-integer-in-sequence (v-term start)
  (let ((next (gethash v-term *next-integer-in-sequence* start)))
    (setf (gethash v-term *next-integer-in-sequence*) (1+ next))
    next))

(define-evaluation-function cyc-next-integer-in-sequence (v-term)
  (next-integer-in-sequence v-term 0))

;; [Clyc] 2026-12-30 (evalall, evaluate3): a sequence that has not reached
;; the start yet jumps to it, one that has goes on: after
;; (#$NextIntegerInSequenceFn 3) = 0, (#$NextIntegerInSequenceStartingAtFn 3
;; 7) is 7 and asked again 8.
(define-evaluation-function cyc-next-integer-in-sequence-starting-at (v-term start)
  (unless (integerp start) (throw-unevaluatable))
  (let ((next (max start (gethash v-term *next-integer-in-sequence* start))))
    (setf (gethash v-term *next-integer-in-sequence*) (1+ next))
    next))

;;; [Clyc] NEW: more functions the KB names with #$evaluationDefn that had no
;;; definition; the 4.0 server has them. Answers compared in the forms test
;;; evalfn.

(define-evaluation-function cyc-map-function-over-list-until (function list test)
  ;; The results up to and including that of the first item for which
  ;; (TEST item) holds. When none does, the server gives the whole list of
  ;; results (the KB comment says no value).
  (let ((results nil))
    (dolist (item (evaluation-list-items list))
      (push (evaluation-apply function item) results)
      (when (new-cyc-query (list test item) #$EverythingPSC) (return)))
    (evaluation-el-list (nreverse results))))

(define-evaluation-function cyc-map-function-over-list-until-result (function list test)
  ;; The same with the test made on the result; here no value when none passes.
  (let ((results nil))
    (dolist (item (evaluation-list-items list) (throw-unevaluatable))
      (let ((value (evaluation-apply function item)))
        (push value results)
        (when (new-cyc-query (list test value) #$EverythingPSC)
          (return (evaluation-el-list (nreverse results))))))))

(define-evaluation-function cyc-map-function-with-args-over-lists
    (function const-indices const-args var-indices var-arg-lists)
  ;; FUNCTION applied once for each position of the lists in VAR-ARG-LISTS;
  ;; argument number (nth k VAR-INDICES) comes from the k-th list, argument
  ;; number (nth j CONST-INDICES) is always (nth j CONST-ARGS).
  (let* ((const-indices (evaluation-list-items const-indices))
         (const-args (evaluation-list-items const-args))
         (var-indices (evaluation-list-items var-indices))
         (var-lists (mapcar #'evaluation-list-items (evaluation-list-items var-arg-lists)))
         (count (+ (length const-indices) (length var-indices))))
    (unless (and (= (length const-indices) (length const-args))
                 (= (length var-indices) (length var-lists))
                 var-lists
                 (every (lambda (l) (= (length l) (length (first var-lists)))) var-lists)
                 (equal (sort (append (copy-list const-indices) (copy-list var-indices)) #'<)
                        (loop for i below count collect i)))
      (throw-unevaluatable))
    (evaluation-el-list
     (loop for i below (length (first var-lists))
           collect (let ((args (make-list count)))
                     (loop for index in const-indices for arg in const-args
                           do (setf (nth index args) arg))
                     (loop for index in var-indices for l in var-lists
                           do (setf (nth index args) (nth i l)))
                     (apply #'evaluation-apply function args))))))

(define-evaluation-function cyc-term-similarity-metric (thing-1 thing-2)
  ;; The generalizations two things share over all the generalizations of
  ;; either, where a generalization is anything in ALL-GENLS or ALL-ISA.
  ;; This gives the server's numbers exactly (141/154 for #$Dog and #$Cat).
  (if (equal thing-1 thing-2)
      1
      (flet ((generalizations (thing)
               (union (ignore-errors (all-genls thing #$EverythingPSC))
                      (ignore-errors (all-isa thing #$EverythingPSC)))))
        (let* ((g1 (generalizations thing-1))
               (g2 (generalizations thing-2))
               (all (length (union g1 g2))))
          (if (zerop all)
              0 ; [Clyc] 2026-12-30: things with no generalizations at all (two numbers) have nothing in common
              ;; [Clyc] 2026-12-30 (evalall): nothing in common is 0
              (let ((common (length (intersection g1 g2))))
                (if (zerop common) 0 (float (/ common all) 1d0))))))))

(define-evaluation-function cyc-contextual-url (local-url base-uri)
  ;; As the server does it: a local URL that starts with a slash is put
  ;; after the whole base, any other is given back unchanged.
  (let ((local (evaluation-string local-url))
        (base (evaluation-string base-uri)))
    (list #$URLFn (if (and (plusp (length local)) (char= (char local 0) #\/))
                      (concatenate 'string base local)
                      local))))

(defun bilateral-form-of-sentence (sentence function)
  ;; [Clyc] 2027-01-02 (evalall): a number is no sentence; the server does
  ;; not evaluate (#$BilateralFormOfSentence-Left 3).
  (when (numberp sentence) (throw-unevaluatable))
  (labels ((walk (x)
             (cond ((consp x) (cons (walk (car x)) (walk (cdr x))))
                   ((and (fort-p x)
                         (ignore-errors (isa? x #$SymmetricAnatomicalPartType #$EverythingPSC)))
                    (list function x))
                   (t x))))
    (walk sentence)))

(defun cyc-bilateral-form-of-sentence-left (sentence)
  (bilateral-form-of-sentence sentence #$LeftObjectOfPairFn))

(defun cyc-bilateral-form-of-sentence-right (sentence)
  (bilateral-form-of-sentence sentence #$RightObjectOfPairFn))

;; The #$defnIff of #$CycLCanonicalizerDirective: a sentence (or assertion)
;; whose predicate is a #$CanonicalizerDirectivePredicate.
(defun cycl-canonicalizer-directive? (object)
  (let ((sentence (if (assertion-p object) (ignore-errors (assertion-el-formula object)) object)))
    (and (consp sentence)
         (fort-p (first sentence))
         (ignore-errors (isa? (first sentence) #$CanonicalizerDirectivePredicate #$EverythingPSC))
         t)))

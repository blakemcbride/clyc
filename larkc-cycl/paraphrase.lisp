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

;;; [Clyc] English for CycL terms and sentences. NEW: Cyc's paraphrase code
;;; (the pph- files) and its lexicon were not in the LarKC release, and the
;;; OpenCyc KB has no lexicon either. What the KB does have is a name for most
;;; terms (#$prettyString-Canonical, #$prettyString) and about 200 format
;;; templates (#$genFormat). GENERATE-PHRASE uses those, and plain rules where
;;; there is no template:
;;;   (#$isa #$PlanetMars #$Planet)        "Mars is a planet"
;;;   (#$bordersOn #$France #$Germany)     "France borders on Germany"
;;;   (#$comment #$Dog "A dog.")           "dog has this comment: A dog."
;;; The result is readable, not grammatical: nothing is inflected, so a
;;; collection is named in the singular wherever it appears. The OpenCyc 4.0
;;; server, with the same data, gives "#$isa holds of The Coordination Set
;;; Mars planet" for the first of these.

(defun paraphrase-split-name (name)
  "The words of NAME, a constant's name: split at hyphens, underscores and
changes of case."
  (let ((words nil) (word (make-string-output-stream)) (previous nil))
    (flet ((end-word ()
             (let ((text (get-output-stream-string word)))
               (when (plusp (length text)) (push text words)))))
      (loop for c across name
            do (cond ((find c "-_") (end-word))
                     ((and previous (upper-case-p c) (or (lower-case-p previous) (digit-char-p previous)))
                      (end-word)
                      (write-char c word))
                     (t (write-char c word)))
               (setf previous c))
      (end-word))
    (nreverse words)))

(defun paraphrase-name-words (constant)
  "A phrase made from CONSTANT's name: a predicate's or function's words in
lower case, the others as they are."
  (let* ((name (constant-name constant))
         (words (paraphrase-split-name name))
         (lower? (and (plusp (length name)) (lower-case-p (char name 0)))))
    (when (and (cdr words) (string= "Fn" (car (last words))))
      (setf words (butlast words) lower? t))
    (format nil "~{~a~^ ~}" (if lower? (mapcar #'string-downcase words) words))))

(defun paraphrase-kb-string (term)
  "The KB's name for TERM, if it gives one."
  (let ((*mt* #$EverythingPSC)
        (*relevant-mt-function* #'relevant-mt-is-everything))
    (or (find-if #'stringp (ignore-errors (pred-values term #$prettyString-Canonical 1 2)))
        (find-if #'stringp (ignore-errors (pred-values term #$prettyString 1 2))))))

(defun paraphrase-english-mt? (mt)
  "Whether MT holds English templates; the KB has German ones as well."
  (or (eq mt #$EnglishParaphraseMt)
      (and (constant-p mt)
           (not (search "German" (constant-name mt)))
           (ignore-errors (genl-mt? mt #$EnglishParaphraseMt)))))

(defun paraphrase-template (relation)
  "The format string and argument list of an English #$genFormat for RELATION."
  (when (fort-p relation)
    (let ((*mt* #$EverythingPSC)
          (*relevant-mt-function* #'relevant-mt-is-everything))
      (dolist (assertion (ignore-errors (gather-gaf-arg-index relation 1 #$genFormat)))
        (when (paraphrase-english-mt? (assertion-mt assertion))
          (let ((formula (gaf-formula assertion)))
            (when (stringp (third formula))
              (return (values (third formula) (nart-expand (fourth formula)))))))))))

(defun paraphrase-ordinal (n)
  (if (integerp n)
      (format nil "~d~a" n
              (if (<= 11 (mod n 100) 13)
                  "th"
                  (case (mod n 10) (1 "st") (2 "nd") (3 "rd") (t "th"))))
      (paraphrase-term n)))

(defun paraphrase-join (phrases)
  "PHRASES as a list in English: a, b and c."
  (format nil "~{~#[~;~a~;~a and ~a~:;~@{~a~#[~;, and ~:;, ~]~}~]~}" phrases))

(defun paraphrase-template-items (argument-list args)
  "The strings to put into a template, from its ARGUMENT-LIST and the
relation's ARGS. An entry is an argument's number, a list of a number and
options, or a pair of strings, of which the first is used when the first
numeric argument is 1 and the second otherwise."
  (let ((entries (if (and (consp argument-list) (eq (car argument-list) #$TheList))
                     (cdr argument-list)
                     nil))
        (singular? (eql 1 (find-if #'numberp args))))
    (flet ((arg (n) (and (integerp n) (<= 1 n (length args)) (nth (1- n) args))))
      (if (null entries)
          (mapcar #'paraphrase-term args)
          (mapcar (lambda (entry)
                    (let ((entry (if (and (consp entry) (eq (car entry) #$TheList))
                                     (cdr entry)
                                     entry)))
                      (cond ((integerp entry) (paraphrase-term (arg entry)))
                            ((and (consp entry) (stringp (first entry)))
                             (if singular? (first entry) (or (second entry) "")))
                            ((and (consp entry) (integerp (first entry)))
                             (let ((n (first entry)) (options (rest entry)))
                               (cond ((member :and options)
                                      (paraphrase-join (mapcar #'paraphrase-term (nthcdr (1- n) args))))
                                     ((member :ordinal options) (paraphrase-ordinal (arg n)))
                                     ((member :plural options)
                                      (concatenate 'string (paraphrase-term (arg n)) "s"))
                                     (t (paraphrase-term (arg n))))))
                            (t ""))))
                  entries)))))

(defun paraphrase-fill-template (template items)
  "TEMPLATE with each ~a or ~s replaced by the next of ITEMS."
  (with-output-to-string (out)
    (let ((i 0) (n (length template)))
      (loop while (< i n)
            do (let ((c (char template i)))
                 (cond ((and (char= c #\~) (< (1+ i) n))
                        (let ((directive (char-downcase (char template (1+ i)))))
                          (case directive
                            (#\a (write-string (or (pop items) "") out))
                            (#\s (write-string (or (pop items) "") out))
                            (#\~ (write-char #\~ out))
                            (t nil)))
                        (incf i 2))
                       (t (write-char c out) (incf i))))))))

(defun paraphrase-date (term)
  "English for a date term such as (#$DayFn 3 (#$MonthFn #$March (#$YearFn 2001)))."
  (let ((date (catch :unevaluatable (parse-date term))))
    (when (consp date)
      (destructuring-bind (year &optional month day hour minute second) date
        (let ((month-name (and month (paraphrase-name-words (nth (1- month) (date-month-constants))))))
          (format nil "~@[~a, ~]~a"
                  (and hour (format nil "~2,'0d:~2,'0d~@[:~2,'0d~]" hour (or minute 0) second))
                  (cond (day (format nil "~a ~d, ~d" month-name day year))
                        (month (format nil "~a ~d" month-name year))
                        (t (format nil "~d" year)))))))))

(defun paraphrase-article (phrase)
  (if (and (plusp (length phrase)) (find (char-downcase (char phrase 0)) "aeiou"))
      "an"
      "a"))

(defun paraphrase-variable-name (symbol)
  (string-left-trim "?" (symbol-name symbol)))

(defun paraphrase-predicate-name? (constant)
  "Whether CONSTANT is named as predicates are, with a small first letter."
  (let ((name (constant-name constant)))
    (and (stringp name) (plusp (length name)) (lower-case-p (char name 0)))))

(defun paraphrase-term (term)
  "English for TERM, which may be a sentence."
  (let ((term (if (nart-p term) (nart-el-formula term) term)))
    (cond ((stringp term) term)
          ((numberp term) (let ((*read-default-float-format* 'double-float)) (princ-to-string term)))
          ;; A predicate named as a term keeps its own name: the KB's strings
          ;; for predicates are nouns ("site" for #$objectFoundInLocation).
          ((constant-p term)
           (if (paraphrase-predicate-name? term)
               (constant-name term)
               (or (paraphrase-kb-string term) (paraphrase-name-words term))))
          ((keywordp term) (string-downcase (symbol-name term)))
          ((symbolp term) (paraphrase-variable-name term))
          ((assertion-p term) (paraphrase-term (assertion-el-formula term)))
          ((consp term) (paraphrase-formula (nart-expand term)))
          (t (let ((*print-pretty* nil)) (princ-to-string term))))))

(defun paraphrase-formula (formula)
  (let ((operator (first formula))
        (args (if (listp (cdr (last formula))) (rest formula) nil)))
    (or (and (fort-p operator) (paraphrase-date formula))
        (cond
          ((eq operator #$and) (paraphrase-join (mapcar #'paraphrase-term args)))
          ((eq operator #$or) (format nil "~{~a~^ or ~}" (mapcar #'paraphrase-term args)))
          ((and (eq operator #$not) (= 1 (length args)))
           (format nil "it is not the case that ~a" (paraphrase-term (first args))))
          ((and (eq operator #$thereExists) (= 2 (length args)))
           (format nil "there is some ~a such that ~a"
                   (paraphrase-term (first args)) (paraphrase-term (second args))))
          ((and (eq operator #$ist) (= 2 (length args)))
           (format nil "in ~a, ~a" (paraphrase-term (first args)) (paraphrase-term (second args))))
          ((and (eq operator #$isa) (= 2 (length args)))
           (let ((collection (paraphrase-term (second args))))
             (format nil "~a is ~a ~a" (paraphrase-term (first args))
                     (paraphrase-article collection) collection)))
          ((and (eq operator #$genls) (= 2 (length args)))
           (let ((collection (paraphrase-term (second args))))
             (format nil "every ~a is ~a ~a" (paraphrase-term (first args))
                     (paraphrase-article collection) collection)))
          ((member operator (list #$TheList #$TheSet))
           (format nil "the ~a of ~a" (if (eq operator #$TheSet) "set" "list")
                   (if args (paraphrase-join (mapcar #'paraphrase-term args)) "nothing")))
          (t nil))
        (multiple-value-bind (template argument-list) (paraphrase-template operator)
          (and template
               (paraphrase-fill-template template
                                         (paraphrase-template-items argument-list args))))
        (paraphrase-default operator args))))

(defun paraphrase-default (operator args)
  "English for a formula with no template."
  (let ((words (cond ((and (constant-p operator) (paraphrase-predicate-name? operator))
                      (paraphrase-name-words operator))
                     (t (paraphrase-term operator))))
        (phrases (mapcar #'paraphrase-term args)))
    (cond ((and (fort-p operator) (ignore-errors (predicate? operator)))
           (case (length args)
             (2 (format nil "~a ~a ~a" (first phrases) words (second phrases)))
             (t (format nil "~a holds of ~a" words (paraphrase-join phrases)))))
          ;; a function, or a unit of measure: (#$Meter 3) is "3 meter"
          ((and (fort-p operator) (every #'numberp args) args)
           (format nil "~{~a~^ to ~} ~a" phrases words))
          ;; "group of" is the KB's own string for #$GroupFn
          ((and args (> (length words) 3) (string-equal " of" words :start2 (- (length words) 3)))
           (format nil "~a ~a" words (paraphrase-join phrases)))
          (args (format nil "~a of ~a" words (paraphrase-join phrases)))
          (t words))))

(defun generate-phrase (object)
  "English for OBJECT: a term, a sentence or an assertion."
  (paraphrase-term object))

(defun generate-sentence (object)
  "GENERATE-PHRASE with a capital letter and a full stop."
  (let ((phrase (generate-phrase object)))
    (if (plusp (length phrase))
        (format nil "~a~a~:[.~;~]" (char-upcase (char phrase 0)) (subseq phrase 1)
                (find (char phrase (1- (length phrase))) ".!?"))
        phrase)))

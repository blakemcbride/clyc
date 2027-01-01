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
  "The KB's name for TERM, if it gives one. Of several the one asserted last
is taken, as the server does (2026-12-27: \"Bart Simpson\", not \"Bartman\")."
  (let ((*mt* #$EverythingPSC)
        (*relevant-mt-function* #'relevant-mt-is-everything))
    (flet ((latest (predicate)
             (let ((best nil))
               (dolist (assertion (ignore-errors (gather-gaf-arg-index term 1 predicate)))
                 (when (and (stringp (gaf-arg2 assertion))
                            (or (null best) (> (assertion-id assertion) (assertion-id best))))
                   (setf best assertion)))
               (and best (gaf-arg2 best)))))
      (or (latest #$prettyString-Canonical)
          (latest #$prettyString)))))

;;; [Clyc] NEW 2026-12-27: the name the server makes for a constant the KB
;;; gives no string. Worked out from its answers for 1,700 such constants
;;; (notes/modules.md, "English"); all of them come out the same.
(defun paraphrase-server-name-words (name)
  "The words of NAME as the server splits it: before a digit that follows
something else, before a capital that follows something else, and before the
last capital of a run when a small letter other than s follows it (\"UML
Signal\", but \"IDIssued\" and \"NADPAs\"). Hyphens go, underscores and
colons stay on the word before them."
  (let ((words nil) (word (make-string-output-stream)) (length (length name)))
    (flet ((end-word ()
             (let ((text (get-output-stream-string word)))
               (when (plusp (length text)) (push text words)))))
      (dotimes (i length)
        (let ((c (char name i))
              (previous (and (plusp i) (char name (1- i))))
              (next (and (< (1+ i) length) (char name (1+ i)))))
          (when (and previous
                     (or (and (digit-char-p c) (not (digit-char-p previous)))
                         (and (upper-case-p c) (not (upper-case-p previous)))
                         (and (upper-case-p c) (upper-case-p previous)
                              next (lower-case-p next) (char/= next #\s))))
            (end-word))
          (unless (char= c #\-) (write-char c word))))
      (end-word))
    (nreverse words)))

(defun paraphrase-single-words-with-hyphens? (name)
  "Whether NAME is single words joined by hyphens, each after the first with a
capital (\"Spider-Man-Movie\", \"blocks-Military\"): the server leaves such a
name as it is."
  (let ((pieces (split-sequence-on-hyphen name)))
    (and (cdr pieces)
         (every (lambda (piece) (and (plusp (length piece)) (alpha-char-p (char piece 0))
                                     (every #'lower-case-p (subseq piece 1))))
                pieces)
         (every (lambda (piece) (upper-case-p (char piece 0))) (cdr pieces)))))

(defun split-sequence-on-hyphen (name)
  (loop with start = 0
        for position = (position #\- name :start start)
        collect (subseq name start position)
        while position
        do (setf start (1+ position))))

(defun paraphrase-collection-word (word first-or-last?)
  "WORD as the server writes it in the name of a collection: in small letters,
unless it is an acronym (all capitals, or capitals and a final s) or a single
capital at either end of the name."
  (let ((letters (remove-if-not #'alpha-char-p word)))
    (cond ((and (= 1 (length word)) (upper-case-p (char word 0)))
           (if first-or-last? word (string-downcase word)))
          ((and (plusp (length letters))
                (or (every #'upper-case-p letters)
                    (and (> (length letters) 2)
                         (char= #\s (char letters (1- (length letters))))
                         (every #'upper-case-p (subseq letters 0 (1- (length letters)))))))
           word)
          (t (string-downcase word)))))

(defun paraphrase-server-name (constant)
  "The server's phrase for CONSTANT when the KB gives it no string: the words
of its name, in small letters for a collection, otherwise with the first
letter a capital."
  (let* ((name (constant-name constant))
         (collection? (ignore-errors (isa? constant #$Collection #$InferencePSC))))
    (cond ((zerop (length name)) name)
          ((paraphrase-single-words-with-hyphens? name)
           (if collection? (string-downcase name) (string-upcase name :end 1)))
          (collection?
           (let* ((words (paraphrase-server-name-words name))
                  (last (1- (length words))))
             (format nil "~{~a~^ ~}"
                     (loop for word in words for i from 0
                           collect (paraphrase-collection-word word (or (= i 0) (= i last)))))))
          (t (format nil "~{~a~^ ~}" (paraphrase-server-name-words (string-upcase name :end 1)))))))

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
              (return-from paraphrase-template
                (values (third formula) (nart-expand (fourth formula))))))))
      ;; [Clyc] 2026-12-31: none in the KB: Clyc's own (paraphrase-templates-clyc.lisp)
      (when (fboundp 'clyc-gen-template)
        (funcall 'clyc-gen-template relation)))))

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

(defvar *paraphrase-keep-predicate-names?* nil
  "[Clyc] T to write a predicate that is an argument by its CycL name.")

;; [Clyc] 2026-12-31: in a sentence made from a #$genFormat template the
;; server names a predicate as it names any constant, by its string in the
;; KB or the words of its name ("the first argument to `Subject Roles' must
;; have ...", "argument 2 of purpose is denotationally opaque"). 163 such
;; sentences of real facts were compared; with a predicate's own name kept
;; 36 were the same. Clyc's own sentences (no template) keep the name.
(defvar *paraphrase-server-predicate-names?* nil)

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
          (let ((*paraphrase-server-predicate-names?* t)) (mapcar #'paraphrase-term args))
          (mapcar (lambda (entry)
                    (let ((*paraphrase-server-predicate-names?* t))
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
                                      (if (fboundp 'clyc-plural-phrase)
                                          (funcall 'clyc-plural-phrase (paraphrase-term (arg n)))
                                          (concatenate 'string (paraphrase-term (arg n)) "s")))
                                     ;; [Clyc] 2026-12-31: with "a" or "an"
                                     ((member :a options)
                                      (let ((phrase (paraphrase-term (arg n))))
                                        (format nil "~a ~a" (paraphrase-article phrase) phrase)))
                                     (t (paraphrase-term (arg n))))))
                            (t "")))))
                  entries)))))

(defun paraphrase-fill-template (template items)
  "TEMPLATE with each ~a or ~s replaced by the next of ITEMS."
  (with-output-to-string (out)
    (let ((i 0) (n (length template)) (last-char #\Space))
      (flet ((put (string)
               (write-string string out)
               (when (plusp (length string))
                 (setf last-char (char string (1- (length string)))))))
        (loop while (< i n)
              do (let ((c (char template i)))
                   (cond ((and (char= c #\~) (< (1+ i) n))
                          (let ((directive (char-downcase (char template (1+ i)))))
                            (case directive
                              ((#\a #\s)
                               (let ((item (or (pop items) "")))
                                 (put item)
                                 ;; [Clyc] 2026-12-31: an item that writes nothing
                                 ;; leaves one space, not two, as on the server
                                 (when (and (string= item "") (char= last-char #\Space)
                                            (< (+ i 2) n) (char= (char template (+ i 2)) #\Space))
                                   (incf i))))
                              (#\~ (put "~"))
                              (t nil)))
                          (incf i 2))
                         ;; [Clyc] 2026-12-31: a line break or a run of spaces
                         ;; in a template is one space, as on the server
                         ((member c '(#\Space #\Newline #\Tab #\Return))
                          (unless (char= last-char #\Space) (put " "))
                          (incf i))
                         (t (put (string c)) (incf i)))))))))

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
  ;; [Clyc] 2026-12-31: by sound where the spelling misleads (an hour, a
  ;; university, an MRI): CLYC-INDEFINITE-ARTICLE in paraphrase-templates-clyc.lisp
  (if (fboundp 'clyc-indefinite-article)
      (funcall 'clyc-indefinite-article phrase)
      (if (and (plusp (length phrase)) (find (char-downcase (char phrase 0)) "aeiou"))
          "an"
          "a")))

(defun paraphrase-variable-name (symbol)
  (string-left-trim "?" (symbol-name symbol)))

(defun paraphrase-predicate-name? (constant)
  "Whether CONSTANT is named as predicates are, with a small first letter."
  (let ((name (constant-name constant)))
    (and (stringp name) (plusp (length name)) (lower-case-p (char name 0)))))

(declaim (special *clyc-precise-paraphrase?*))

(defun paraphrase-term (term)
  "English for TERM, which may be a sentence."
  (let* ((nart (cond ((nart-p term) term)
                     ((and (consp term) (fort-p (first term))) (ignore-errors (find-nart term)))))
         (term (if (nart-p term) (nart-el-formula term) term)))
    (cond ((stringp term) term)
          ;; a function term the KB gives a string of its own: "apple" for
          ;; (#$FruitFn #$AppleTree), as on the server
          ((and nart *clyc-precise-paraphrase?* (paraphrase-kb-string nart)))
          ((numberp term) (let ((*read-default-float-format* 'double-float)) (princ-to-string term)))
          ;; A predicate named as a term keeps its own name: the KB's strings
          ;; for predicates are nouns ("site" for #$objectFoundInLocation).
          ((constant-p term)
           ;; [Clyc] 2026-12-31, night: a predicate that is spoken about is
           ;; named as the server names it everywhere, by its string or the
           ;; words of its name ("Works In Environment is a predicate ..."),
           ;; not only inside a template. *PARAPHRASE-KEEP-PREDICATE-NAMES?*
           ;; gives the CycL name back ("worksInEnvironment").
           (if (and *paraphrase-keep-predicate-names?*
                    (paraphrase-predicate-name? term)
                    (not *paraphrase-server-predicate-names?*)
                    (ignore-errors (predicate? term)))
               (constant-name term)
               ;; [Clyc] 2026-12-31: a function named by itself has a gap in
               ;; its string ("inhibition of ______"): written "inhibition of ..."
               (let ((string (or (paraphrase-kb-string term) (paraphrase-server-name term))))
                 (loop for position = (and (stringp string) (search "______" string))
                       while position
                       do (setf string (concatenate 'string (subseq string 0 position) "..."
                                                    (subseq string (+ position 6)))))
                 string)))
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
          ;; [Clyc] 2026-12-31: a collection whose phrase begins with "the"
          ;; takes no article ("is an instance of the union of ...")
          ((and (eq operator #$isa) (= 2 (length args)))
           (let ((collection (paraphrase-term (second args))))
             (if (and (> (length collection) 4) (string-equal "the " collection :end2 4))
                 (format nil "~a is an instance of ~a" (paraphrase-term (first args)) collection)
                 (format nil "~a is ~a ~a" (paraphrase-term (first args))
                         (paraphrase-article collection) collection))))
          ((and (eq operator #$genls) (= 2 (length args)))
           (let ((collection (paraphrase-term (second args))))
             (if (and (> (length collection) 4) (string-equal "the " collection :end2 4))
                 (format nil "every ~a is a kind of ~a" (paraphrase-term (first args)) collection)
                 (format nil "every ~a is ~a ~a" (paraphrase-term (first args))
                         (paraphrase-article collection) collection))))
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
  (let ((words (cond ((and (constant-p operator)
                           (or (paraphrase-predicate-name? operator)
                               (null (paraphrase-kb-string operator))))
                      (paraphrase-name-words operator))
                     ((and (constant-p operator) (paraphrase-kb-string operator)))
                     (t (paraphrase-term operator))))
        (phrases (mapcar #'paraphrase-term args)))
    (cond ((and (fort-p operator) (ignore-errors (predicate? operator)))
           (case (length args)
             (2 (format nil "~a ~a ~a" (first phrases) words (second phrases)))
             (t (format nil "~a holds of ~a" words (paraphrase-join phrases)))))
          ;; the KB's string for the function has a gap for the argument:
          ;; "fruit of the ______" (2026-12-27; the server leaves the gap)
          ((and args (search "______" words))
           (let ((result words))
             (loop while phrases
                   for position = (search "______" result)
                   while position
                   do (setf result (concatenate 'string (subseq result 0 position) (pop phrases)
                                                (subseq result (+ position 6)))))
             (if phrases
                 (format nil "~a ~a" result (paraphrase-join phrases))
                 result)))
          ((and (eq operator #$The) (= 1 (length args)))
           (format nil "the ~a" (first phrases)))
          ((and (fort-p operator) (every #'numberp args) args)
           (format nil "~{~a~^ to ~} ~a" phrases words))
          ;; "group of" is the KB's own string for #$GroupFn
          ((and args (> (length words) 3) (string-equal " of" words :start2 (- (length words) 3)))
           (format nil "~a ~a" words (paraphrase-join phrases)))
          (args (format nil "~a of ~a" words (paraphrase-join phrases)))
          (t words))))

(defun generate-phrase (object)
  "English for OBJECT: a term, a sentence or an assertion. A constant alone
is named as the server names it, a predicate too (inside a sentence a
predicate keeps its own name)."
  (if (constant-p object)
      (or (paraphrase-kb-string object) (paraphrase-server-name object))
      (paraphrase-term object)))

(defun generate-sentence (object)
  "GENERATE-PHRASE with a capital letter and a full stop."
  (let ((phrase (generate-phrase object)))
    (if (plusp (length phrase))
        (format nil "~a~a~:[.~;~]" (char-upcase (char phrase 0)) (subseq phrase 1)
                (find (char phrase (1- (length phrase))) ".!?"))
        phrase)))

;;; [Clyc] NEW: what the OpenCyc Java client calls for a phrase
;;; (CycAccess.getGeneratedPhrase through NLFormat) and for comparing two
;;; expressions. Written from the server's answers (java-access-test.sh).

(defvar *pph-domain-mt* (list #$MtSpace #$CyclishParaphraseMt (list #$MtTimeDimFn #$Now))
  "The microtheory a paraphrase takes its facts from; the server's value.")

;; [Clyc] NEW 2026-12-30. Variables the API registers as ones a client may
;; bind and that had no value here, so that reading one, or binding it around
;; a request, signalled "unbound". The values are those the OpenCyc 4.0
;; server gives for them (asked by name). Clyc's paraphrase reads none of
;; them yet.
(defvar *pph-language-mt* (list #$MtSpace #$CyclishParaphraseMt (list #$MtTimeDimFn #$Now))
  "The microtheory a paraphrase takes its words from; the server's value.")
(defvar *pph-addressee* :unknown)
(defvar *pph-speaker* :unknown)
(defvar *pph-link-arg0?* nil)
(defvar *pph-maximize-links?* nil)
(defvar *pph-replace-bulleted-list-tags?* nil)
(defvar *pph-terse-mt-scope?* nil)
(defvar *pph-use-bulleted-lists?* nil)
(defvar *pph-use-indexical-dates?* t)
(defvar *pph-use-smart-variable-replacement?* t)
(defvar *pph-use-title-capitalization?* nil)
(defvar *paraphrase-precision* nil)
(defvar *it-verbose* t)

(defvar *lexicon-lookup-mt*
  (list #$MtSpace #$AllEnglishValidatedLexicalMicrotheoryPSC #$AnytimePSC)
  "The microtheory words are looked up in; the server's value.")

;; With precise paraphrase on (the Java client asks for it), the server gives
;; a function term the KB's own string: "apple" for (#$FruitFn #$AppleTree),
;; "horse flesh" for (#$MeatFn #$Horse), "France" for (#$TerritoryFn #$France).
;; With it off it fills the function's template, as Clyc does.
(defvar *clyc-precise-paraphrase?* nil)
(defmacro with-precise-paraphrase-on (&body body)
  `(let ((*clyc-precise-paraphrase?* t)) ,@body))
(defmacro with-precise-paraphrase-off (&body body)
  `(let ((*clyc-precise-paraphrase?* nil)) ,@body))
(defmacro omitting-hyperlinks-in-pph-html-mode (&body body) `(progn ,@body))

(defun get-language-for-code (code)
  "The language of a two-letter code. English is the only one with phrases here."
  (and (stringp code) (string-equal code "en") #$EnglishLanguage))

(defun denots-mt-for-language (language)
  ;; [Clyc] 2027-01-01 (port tests apisweep1, real2): for anything but
  ;; #$EnglishLanguage the server gives the frame with no lexicon in it,
  ;; (#$MtSpace NIL #$AnytimePSC), and for NIL an error; NIL was given.
  (when (null language)
    (error "Formula (#$languageHasRootLexicon NIL ?X) was not well formed because: NIL is not an EL formula, and is not #$True, #$False, or an EL variable."))
  (if (eq language #$EnglishLanguage)
      *lexicon-lookup-mt*
      (list #$MtSpace nil #$AnytimePSC)))

(defun generate-text-w/sentential-force (object &optional (force :default) nl-preds
                                                  language-mt domain-mt mode)
  "A phrase for OBJECT. A sentence gets one only when a force is asked for
(:declarative, :question, :imperative), as on the server."
  (declare (ignore nl-preds language-mt domain-mt mode))
  (let ((sentence? (and (consp object)
                        (let ((operator (first object)))
                          (and (fort-p operator)
                               (or (ignore-errors (predicate? operator))
                                   (member operator (list #$and #$or #$not #$implies
                                                          #$thereExists #$forAll))))))))
    (cond ((and sentence? (member force '(nil :default :none))) nil)
          ;; a predicate asked for on its own gets the KB's string for it,
          ;; "doer" for #$doneBy (inside a sentence it keeps its name)
          ((and (constant-p object) (paraphrase-predicate-name? object))
           (or (paraphrase-kb-string object) (constant-name object)))
          ((and sentence? (eq force :question))
           (format nil "Is it true that ~a?" (generate-phrase object)))
          (t (generate-phrase object)))))

(defun equals-el? (object1 object2 &optional mt clausal-form)
  "Are the two expressions the same but for the names of their variables?"
  (declare (ignore mt clausal-form))
  (labels ((rename (tree table counter)
             (cond ((el-var? tree)
                    (or (cdr (assoc tree (car table)))
                        (let ((new (intern (format nil "?V~d" (incf (car counter))) :clyc)))
                          (push (cons tree new) (car table))
                          new)))
                   ((consp tree)
                    (let ((head (rename (car tree) table counter)))
                      (cons head (rename (cdr tree) table counter))))
                   (t tree))))
    ;; [Clyc] 2026-12-30 (apizero1): also the same when they are the same
    ;; once put in canonical form, as on the server: a function term of the
    ;; KB and its formula, (#$different ?X ?Y) and (#$different ?Y ?X), a
    ;; conjunction and its conjuncts in another order.
    (flet ((plain (object) (ignore-errors (inference-answer-hl-to-el object)))
           (canonical (object)
             (and (consp object)
                  (ignore-errors (canonicalize-cycl object (or mt #$BaseKB))))))
      (let ((plain1 (or (plain object1) object1))
            (plain2 (or (plain object2) object2)))
        (and (or (equal (rename plain1 (list nil) (list 0))
                        (rename plain2 (list nil) (list 0)))
                 (let ((canonical1 (canonical plain1))
                       (canonical2 (canonical plain2)))
                   ;; (the clauses of a conjunction come in the order
                   ;; written)
                   (and (consp canonical1) (consp canonical2)
                        (= (length canonical1) (length canonical2))
                        (subsetp canonical1 canonical2 :test #'equal)
                        (subsetp canonical2 canonical1 :test #'equal))))
             t)))))

(toplevel
  (register-api-predefined-macro 'with-precise-paraphrase-off)
  (register-api-predefined-macro 'omitting-hyperlinks-in-pph-html-mode)
  (register-cyc-api-function 'generate-text-w/sentential-force
                             '(object &optional force nl-preds language-mt domain-mt mode)
                             "A phrase for OBJECT." nil '(stringp))
  (register-cyc-api-function 'get-language-for-code '(code) "The language of a two-letter code." nil '(fort-p))
  (register-cyc-api-function 'denots-mt-for-language '(language) "The microtheory a language's words are looked up in." nil '(listp))
  (register-cyc-api-function 'equals-el? '(object1 object2 &optional mt clausal-form)
                             "Whether two expressions are the same but for the names of their variables." nil '(booleanp)))

;;; [Clyc] NEW: the answers of a query as XML, as the OpenCyc Java client
;;; asks for them (CycAccess.queryResultsToXMLString). The layout is the
;;; server's: one <binding> for each answer, in it an element for each
;;; variable (its name in lower case without the question mark, in
;;; alphabetical order) with the value on a line of its own; <binding/> for a
;;; closed question that is true.
(defun query-results-to-xml-string (sentence &optional mt properties format)
  (declare (ignore format))
  (let ((answers (new-cyc-query sentence mt properties))
        (*print-pretty* nil))
    (with-output-to-string (out)
      (format out "<?xml version=\"1.0\" encoding=\"US-ASCII\" standalone=\"yes\" ?>~%<root>~%")
      (dolist (answer answers)
        (if (null answer)
            (format out "  <binding/>~%")
            (progn
              (format out "  <binding>~%")
              (dolist (binding (sort (copy-list answer) #'string<
                                     :key (lambda (b) (symbol-name (car b)))))
                (let ((name (string-downcase (string-left-trim "?" (symbol-name (car binding))))))
                  (format out "    <~a>~%    ~s~%    </~a>~%" name (cdr binding) name)))
              (format out "  </binding>~%"))))
      (format out "</root>"))))

(toplevel
  (register-cyc-api-function 'query-results-to-xml-string '(sentence mt &optional properties format)
                             "The answers of a query as an XML string." nil '(stringp)))

;; [Clyc] NEW 2026-12-29. The #$evaluationDefn of #$BestStringOfNLPhraseFn,
;; one of the 24 evaluation functions the KB names that the OpenCyc 4.0
;; server has and LarKC has not (found by asking both for FBOUNDP of all 290
;; names). From the server's answers (answers test bestfam): the string of
;; (#$TermParaphraseFn TERM) is the term's paraphrase, the string of
;; (#$BestNLPhraseOfStringFn STRING) is STRING, and no other phrase is
;; evaluated. A function term without a stored paraphrase gives nothing
;; there ((#$JuvenileFn #$Dog), (#$Meter 5)), a date does.
(defun best-string-of-nl-phrase-defn (phrase)
  (let ((formula (if (nart-p phrase) (nart-hl-formula phrase) phrase)))
    (cond ((and (consp formula)
                (eq (car formula) #$BestNLPhraseOfStringFn)
                (stringp (second formula))
                (null (cddr formula)))
           (second formula))
          ((and (consp formula)
                (eq (car formula) #$TermParaphraseFn)
                (null (cddr formula)))
           (let ((string (ignore-errors (generate-phrase (second formula)))))
             (if (and (stringp string) (plusp (length string)))
                 string
                 (throw-unevaluatable))))
          (t (throw-unevaluatable)))))

;;; -*- Mode: LISP; Package: CLYC -*-
;;;
;;; [Clyc] EXTENSION. NEW (2026-12-31); nothing here is ported. It has no
;;; group in *CLYC-EXTENSIONS*: it adds no inference module and no fact, so
;;; no answer of a query depends on it; these are functions for the Lisp
;;; prompt that the OpenCyc server does not have.
;;;
;;; English to CycL. The OpenCyc KB has no lexicon (no #$denotation, no
;;; parts of speech), and its server parses nothing. What the KB does have
;;; is the wording Clyc generates from: a string for most terms and a
;;; sentence template for each predicate that has facts (56 of the KB's own,
;;; the rest in paraphrase-templates-clyc.lisp). This file reads those
;;; templates the other way: a sentence is matched against every template,
;;; the words in each gap are looked up as terms, and the readings that are
;;; well formed are returned, one that the KB already holds first.
;;;
;;;   (parse-english "Celgene Corporation is a publicly held corporation")
;;;   (parse-english "the first argument to `Subject Roles' must have `event' as a generalization (#$genls)")
;;;   (ask-english "what is a broader term than cylinder?")
;;;
;;; It understands what GENERATE-PHRASE writes and sentences of those
;;; shapes; it is not a grammar of English. Nothing here evaluates text:
;;; a number is read by PARSE-INTEGER or with *READ-EVAL* off.

(in-package :clyc)

;;; ------------------------------------------------------------------
;;; From a phrase to terms

(defvar *english-phrase-index* nil
  "Small-letter phrase -> the constants GENERATE-PHRASE writes that way.
Made at the first use (about two seconds); ENGLISH-FORGET-INDEX drops it.")

(defvar *english-templates* nil
  "(SENTENCE-TEMPLATES . TERM-TEMPLATES), made at the first use.")

(defun english-forget-index ()
  "Drop the tables the parser made from the KB, after the KB has changed."
  (setf *english-phrase-index* nil
        *english-templates* nil
        *english-function-words* nil)
  t)

(defun english-phrase-index ()
  (or *english-phrase-index*
      (let ((table (make-hash-table :test #'equal :size 400000)))
        (do-constants (constant)
          (let ((name (constant-name constant)))
            (when (stringp name)
              (pushnew constant (gethash (string-downcase name) table))
              ;; the words of the name, also when the KB has a string
              (let ((words (ignore-errors (paraphrase-server-name constant))))
                (when (stringp words)
                  (pushnew constant (gethash (string-downcase words) table))))
              (dolist (flag '(nil t))
                (let* ((*paraphrase-server-predicate-names?* flag)
                       (phrase (ignore-errors (paraphrase-term constant))))
                  (when (stringp phrase)
                    (pushnew constant (gethash (string-downcase phrase) table))))))))
        (setf *english-phrase-index* table))))

(defun english-number (text)
  "The number TEXT writes, or NIL."
  (let ((n (length text)))
    (when (and (plusp n)
               (every (lambda (c) (or (digit-char-p c) (find c ".-"))) text)
               (some #'digit-char-p text)
               (<= (count #\. text) 1)
               (or (not (find #\- text)) (and (char= (char text 0) #\-) (= 1 (count #\- text))))
               (char/= (char text (1- n)) #\.))
      (if (find #\. text)
          (let ((*read-eval* nil) (*read-default-float-format* 'double-float))
            (ignore-errors (let ((value (read-from-string text))) (and (numberp value) value))))
          (ignore-errors (parse-integer text))))))

(defun english-variable-text? (text)
  (and (plusp (length text))
       (upper-case-p (char text 0))
       (every (lambda (c) (or (upper-case-p c) (digit-char-p c) (char= c #\-))) text)))

(defun english-symbol-text? (text)
  (and (> (length text) 1)
       (upper-case-p (char text 0))
       (some #'alpha-char-p text)
       (every (lambda (c) (or (upper-case-p c) (digit-char-p c) (find c "-?*!<>=+/&%"))) text)))

(defparameter *english-question-words*
  '("what" "who" "whom" "which" "something" "someone" "what thing" "which thing" "where" "when"))

(defvar *english-question?* nil "T while a question is read.")

(defvar *english-question-variables* nil
  "Bound while a question is read: the variables made for its question words.")

(defun english-strip-article (text)
  (let ((lower (string-downcase text)))
    (cond ((and (> (length text) 2) (string= "a " lower :end2 2)) (subseq text 2))
          ((and (> (length text) 3) (string= "an " lower :end2 3)) (subseq text 3))
          (t text))))

(defun english-singulars (phrase)
  "The phrases whose plural, as CLYC-PLURAL-PHRASE writes it, is PHRASE."
  (let* ((words (split-sequence-on-space phrase))
         (results nil))
    (loop for word in words for i from 0
          do (let* ((lower (string-downcase word))
                    (n (length lower))
                    (candidates (list word)))
               (dolist (pair *clyc-irregular-plurals*)
                 (when (string= lower (cdr pair)) (push (car pair) candidates)))
               (when (and (> n 3) (string= "ies" lower :start2 (- n 3)))
                 (push (concatenate 'string (subseq word 0 (- n 3)) "y") candidates))
               (when (and (> n 2) (string= "es" lower :start2 (- n 2)))
                 (push (subseq word 0 (- n 2)) candidates))
               (when (and (> n 1) (string= "s" lower :start2 (- n 1)))
                 (push (subseq word 0 (- n 1)) candidates))
               (dolist (candidate candidates)
                 (let ((singular (format nil "~{~a~^ ~}"
                                         (loop for w in words for j from 0
                                               collect (if (= i j) candidate w)))))
                   (when (string-equal (clyc-plural-phrase singular) phrase)
                     (pushnew singular results :test #'string-equal))))))
    results))

(defvar *english-in-rule?* nil
  "T while the two sides of an \"if ..., then ...\" are read.")

(defvar *english-function-words* nil
  "Small-letter words -> the functions PARAPHRASE-DEFAULT writes that way.")

(defun english-function-words ()
  (or *english-function-words*
      (let ((table (make-hash-table :test #'equal)))
        (do-constants (constant)
          (when (ignore-errors (function? constant))
            (let* ((string (ignore-errors (paraphrase-kb-string constant)))
                   (words (if (or (paraphrase-predicate-name? constant) (null string))
                              (ignore-errors (paraphrase-name-words constant))
                              string)))
              (when (and (stringp words) (not (search "______" words)))
                (pushnew constant (gethash (string-downcase words) table))))))
        (setf *english-function-words* table))))

(defun english-default-function-terms (text depth)
  "TEXT read as PARAPHRASE-DEFAULT writes a function term with no template:
\"words of a, b, and c\"; and the set or list of things."
  (let ((results nil))
    (flet ((arguments (rest)
             (let ((items (mapcar (lambda (item) (first (english-term-candidates item depth)))
                                  (english-split-list rest))))
               (and (notany #'null items) items))))
      (dolist (pair (list (cons "the set of " #$TheSet) (cons "the list of " #$TheList)))
        (when (english-starts? (car pair) text)
          (let ((rest (subseq text (length (car pair)))))
            (if (string-equal rest "nothing")
                (push (list (cdr pair)) results)
                (let ((items (arguments rest)))
                  (when items (push (cons (cdr pair) items) results)))))))
      (dolist (position (english-occurrences " of " text))
        (let ((rest (subseq text (+ position 4))))
          (dolist (head (list (subseq text 0 position) (subseq text 0 (+ position 3))))
            (let ((functions (gethash (string-downcase head) (english-function-words))))
              (when functions
                (let ((items (arguments rest)))
                  (when items
                    (dolist (function functions)
                      (let ((arity (ignore-errors (arity function))))
                        (when (or (null arity) (= arity (length items)))
                          (push (cons function items) results))))))))))))
    (nreverse results)))

(defvar *english-seconds* 3
  "How long one sentence may be worked on. A phrase can be cut into function
terms in very many ways; when the time is up the readings found so far stand.")

(defvar *english-deadline* nil)

(defun english-time-up? ()
  (and *english-deadline* (> (get-internal-real-time) *english-deadline*)))

(defun english-tables ()
  "Make the tables read from the KB, so that making them is not counted in
a sentence's time."
  (english-phrase-index)
  (english-templates)
  (english-function-words)
  (ignore-errors (denots-of-string "a"))
  t)

(defmacro with-english-reading (&body body)
  `(let ((*english-term-memo* (progn (english-tables) (make-hash-table :test #'equal)))
         (*english-deadline* (+ (get-internal-real-time)
                                (round (* *english-seconds* internal-time-units-per-second)))))
     ,@body))

(defvar *english-term-memo* nil
  "Bound to a table while one sentence is read: phrase and depth -> candidates.")

(defun english-function-terms (text depth)
  "The function terms TEXT may be: the ones the KB has reified if there are
any, otherwise the ones that are well formed."
  (let* ((readings (append (english-default-function-terms text depth)
                           (english-template-readings text (cdr (english-templates)) depth)))
         (reified (remove-if-not (lambda (reading) (nart-p (english-hl-term reading))) readings)))
    (or reified
        (let ((good (remove-if-not (lambda (reading)
                                     (and (not (english-time-up?))
                                          (ignore-errors (with-all-mts (el-wft? reading #$EverythingPSC)))))
                                   (english-first readings 20))))
          (subseq good 0 (min 4 (length good)))))))

(defun english-term-candidates (text depth)
  (let ((key (cons depth text)))
    (if *english-term-memo*
        (multiple-value-bind (value found?) (gethash key *english-term-memo*)
          (if found?
              value
              (setf (gethash key *english-term-memo*) (english-term-candidates-1 text depth))))
        (english-term-candidates-1 text depth))))

(defun english-term-candidates-1 (text depth)
  "What TEXT may stand for, best first: a number, a constant, a function
term, a variable, and last TEXT itself as a string."
  (let ((text (string-trim " " text))
        (results nil))
    (flet ((add (x) (pushnew x results :test #'equal)))
      (when (plusp (length text))
        (let ((number (english-number text)))
          (when number (add number)))
        (when (and *english-question?*
                   (member text *english-question-words* :test #'string-equal))
          (let ((variable (intern (format nil "?~:@(~a~)" (substitute #\- #\Space text)) :clyc)))
            (pushnew variable *english-question-variables*)
            (add variable)))
        ;; in a rule a word in capitals is a variable before it is a name
        (when (and *english-in-rule?* (english-variable-text? text))
          (add (intern (concatenate 'string "?" text) :clyc)))
        (dolist (constant (reverse (gethash (string-downcase text) (english-phrase-index))))
          (add constant))
        (dolist (term (ignore-errors (denots-of-string text)))
          (add (if (nart-p term) (nart-el-formula term) term)))
        (when (and (< depth 3) (> (length text) 2) (not (english-time-up?)))
          (dolist (formula (english-function-terms text (1+ depth)))
            (add formula)))
        (when (english-variable-text? text)
          (add (intern (concatenate 'string "?" text) :clyc)))
        ;; a Lisp symbol named in the KB: (#$SubLQuoteFn CYC-ADD)
        (when (english-symbol-text? text)
          (add (intern text :clyc)))
        (add text)))
    (nreverse results)))

;;; ------------------------------------------------------------------
;;; Templates read the other way

(defstruct (english-template (:conc-name et-))
  relation   ; the predicate or function
  segments   ; the text around the gaps: one more than there are gaps
  slots)     ; for each gap (ARGNUM . OPTION), OPTION one of NIL :a :plural :ordinal :and

(defun english-split-format (format)
  "The pieces of FORMAT around each ~a, or :unsupported."
  (let ((pieces nil) (current (make-string-output-stream)) (i 0) (n (length format)))
    (loop while (< i n)
          do (let ((c (char format i)))
               (cond ((and (char= c #\~) (< (1+ i) n))
                      (case (char-downcase (char format (1+ i)))
                        ((#\a #\s) (push (get-output-stream-string current) pieces))
                        (#\~ (write-char #\~ current))
                        (t (return-from english-split-format :unsupported)))
                      (incf i 2))
                     (t (write-char c current) (incf i)))))
    (push (get-output-stream-string current) pieces)
    (nreverse pieces)))

(defun english-entry-descriptor (entry)
  "(ARGNUM . OPTION), or (:literal STRING ...) for an entry that writes fixed text."
  (let ((entry (if (and (consp entry) (eq (car entry) #$TheList)) (cdr entry) entry)))
    (cond ((integerp entry) (cons entry nil))
          ((and (consp entry) (integerp (first entry)))
           (cons (first entry)
                 (find-if (lambda (option) (member option '(:and :ordinal :plural :a)))
                          (rest entry))))
          ((and (consp entry) (stringp (first entry)))
           (list* :literal (first entry) (if (stringp (second entry)) (list (second entry)) (list ""))))
          (t (list :literal "")))))

(defun english-compile-template (relation format argument-list)
  "The templates (one for each choice of fixed text) of RELATION's FORMAT."
  (let ((pieces (english-split-format format))
        (entries (if (and (consp argument-list) (eq (car argument-list) #$TheList))
                     (cdr argument-list)
                     nil)))
    (unless (or (eq pieces :unsupported) (null (cdr pieces)))
      (let* ((gaps (1- (length pieces)))
             (descriptors (if entries
                              (loop for i from 0 below gaps
                                    collect (if (nth i entries)
                                                (english-entry-descriptor (nth i entries))
                                                (list :literal "")))
                              (loop for i from 1 to gaps collect (cons i nil))))
             ;; a state: (SEGMENTS-REVERSED . SLOTS-REVERSED); the first of the
             ;; segments is the one still being written
             (states (list (cons (list (first pieces)) nil))))
        (loop for descriptor in descriptors
              for piece in (rest pieces)
              do (setf states
                       (if (eq (car descriptor) :literal)
                           (loop for state in states
                                 append (loop for text in (remove-duplicates (cdr descriptor) :test #'string=)
                                              collect (cons (cons (concatenate 'string (car (car state)) text piece)
                                                                  (cdr (car state)))
                                                            (cdr state))))
                           (loop for state in states
                                 collect (cons (cons piece (car state))
                                               (cons descriptor (cdr state)))))))
        (loop for state in states
              for segments = (reverse (car state))
              for slots = (reverse (cdr state))
              ;; two gaps with nothing between them cannot be told apart
              unless (or (null slots)
                         (some (lambda (segment) (zerop (length segment)))
                               (butlast (rest segments)))
                         ;; with no word of its own ("~a ~a") a template
                         ;; would fit any two words
                         (notany (lambda (segment) (find-if-not (lambda (c) (char= c #\Space)) segment))
                                 segments))
                collect (make-english-template :relation relation :segments segments :slots slots))))))

(defun english-templates ()
  "(SENTENCE-TEMPLATES . TERM-TEMPLATES): every template GENERATE-PHRASE uses."
  (or *english-templates*
      (let ((relations nil) (sentence nil) (term nil))
        (with-all-mts
          (dolist (assertion (ignore-errors (gather-predicate-extent-index #$genFormat)))
            (let ((relation (gaf-arg1 assertion)))
              (when (fort-p relation) (pushnew relation relations)))))
        (maphash (lambda (name entry)
                   (declare (ignore entry))
                   (let ((constant (find-constant name)))
                     (when constant (pushnew constant relations))))
                 *clyc-gen-templates*)
        (dolist (relation relations)
          (multiple-value-bind (format argument-list) (paraphrase-template relation)
            (when (stringp format)
              (dolist (template (english-compile-template relation format argument-list))
                (if (ignore-errors (predicate? relation))
                    (push template sentence)
                    (push template term))))))
        ;; a function whose string in the KB has gaps: "fruit of the ______"
        (do-constants (constant)
          (when (and (not (member constant relations))
                     (ignore-errors (function? constant)))
            (let ((string (ignore-errors (paraphrase-kb-string constant))))
              (when (and (stringp string) (search "______" string) (not (find #\~ string)))
                (let ((format string))
                  (loop for position = (search "______" format)
                        while position
                        do (setf format (concatenate 'string (subseq format 0 position) "~a"
                                                     (subseq format (+ position 6)))))
                  (dolist (template (english-compile-template constant format nil))
                    (push template term)))))))
        (setf *english-templates* (cons sentence term)))))

(defun english-match-segments (text segments)
  "Every way TEXT is SEGMENTS with something in each gap: lists of gap texts."
  (let ((results nil) (n (length text)))
    (labels ((walk (position rest-segments acc)
               (when (< (length results) 40)
                 (if (null (cdr rest-segments))
                     (let* ((last (car rest-segments))
                            (start (- n (length last))))
                       (when (and (> start position)
                                  (string-equal last text :start2 start))
                         (push (reverse (cons (subseq text position start) acc)) results)))
                     (let ((segment (car rest-segments)))
                       (loop for found = (search segment text :start2 (1+ position) :test #'char-equal)
                               then (search segment text :start2 (1+ found) :test #'char-equal)
                             while found
                             do (walk (+ found (length segment)) (cdr rest-segments)
                                      (cons (subseq text position found) acc))))))))
      (let ((first (car segments)))
        (when (and (<= (length first) n)
                   (string-equal first text :end2 (length first)))
          (walk (length first) (cdr segments) nil))))
    (nreverse results)))

(defun english-split-list (text)
  "The items of \"a\", \"a and b\" or \"a, b, and c\"."
  (let ((position (search ", and " text :from-end t)))
    (if position
        (append (let ((items nil) (start 0) (head (subseq text 0 position)))
                  (loop for comma = (search ", " head :start2 start)
                        do (push (subseq head start comma) items)
                           (if comma (setf start (+ comma 2)) (return)))
                  (nreverse items))
                (list (subseq text (+ position 6))))
        (let ((position (search " and " text :from-end t)))
          (if position
              (list (subseq text 0 position) (subseq text (+ position 5)))
              (list text))))))

(defun english-slot-candidates (text option depth)
  "For a gap: a list of candidates, each a list of the arguments it gives
(one, or for :and several)."
  (let ((limit 6))
    ;; the first few, and always the last: the words themselves as a string
    (flet ((some-of (list)
             (if (> (length list) limit)
                 (append (subseq list 0 (1- limit)) (last list))
                 list)))
      (case option
        (:a (mapcar #'list (some-of (english-term-candidates (english-strip-article text) depth))))
        (:plural (mapcar #'list
                         (some-of (loop for singular in (english-singulars text)
                                        append (english-term-candidates singular depth)))))
        (:ordinal (let ((number (ignore-errors (parse-integer text :junk-allowed t))))
                    (if number
                        (list (list number))
                        (mapcar #'list (some-of (english-term-candidates text depth))))))
        (:and (let ((items (mapcar (lambda (item) (first (english-term-candidates item depth)))
                                   (english-split-list text))))
                (and (notany #'null items) (list items))))
        (t (mapcar #'list (some-of (english-term-candidates text depth))))))))

(defun english-template-readings (text templates depth)
  "The formulas TEXT is, read by TEMPLATES."
  (let ((results nil))
    (dolist (template templates)
      (when (english-time-up?) (return))
      (dolist (gap-texts (english-match-segments text (et-segments template)))
        (let ((choices (loop for gap-text in gap-texts
                             for slot in (et-slots template)
                             collect (english-slot-candidates gap-text (cdr slot) depth))))
          (when (notany #'null choices)
            (let ((count 0))
              (labels ((build (rest-choices rest-slots assignment)
                         (when (< count 60)
                           (if (null rest-choices)
                               (let* ((size (loop for (position . nil) in assignment maximize position))
                                      (arguments (make-list size :initial-element :hole)))
                                 (loop for (position . value) in assignment
                                       do (setf (nth (1- position) arguments) value))
                                 ;; the template of #$termOfUnit names the term once
                                 (when (and (eq (et-relation template) #$termOfUnit) (= size 1))
                                   (setf arguments (list (first arguments) (first arguments))))
                                 (unless (member :hole arguments)
                                   (incf count)
                                   (pushnew (cons (et-relation template) arguments) results
                                            :test #'equal)))
                               (dolist (choice (car rest-choices))
                                 (let ((new assignment) (ok t)
                                       (position (car (car rest-slots))))
                                   (dolist (value choice)
                                     (let ((old (assoc position new)))
                                       (cond ((null old) (push (cons position value) new))
                                             ((not (equal (cdr old) value)) (setf ok nil))))
                                     (incf position))
                                   (when ok
                                     (build (cdr rest-choices) (cdr rest-slots) new))))))))
                (build choices (et-slots template) nil)))))))
    (nreverse results)))

;;; ------------------------------------------------------------------
;;; Sentences

(defun english-occurrences (needle text)
  (loop for position = (search needle text :test #'char-equal)
          then (search needle text :start2 (1+ position) :test #'char-equal)
        while position collect position))

(defun english-starts? (prefix text)
  (and (> (length text) (length prefix))
       (string-equal prefix text :end2 (length prefix))))

(defun english-slot-terms (text)
  "The candidates for TEXT that are terms: for #$isa and #$genls, whose
arguments are not strings of words."
  (remove-if #'stringp (english-first (english-term-candidates text 1) 6)))

(defun english-first (list n)
  (subseq list 0 (min n (length list))))

(defun english-rule-side (text depth)
  "The readings of one side of a rule: a sentence, or sentences joined by and."
  (or (english-good-readings text depth)
      (let ((items (english-split-list text)))
        (when (cdr items)
          (let ((parts (mapcar (lambda (item) (first (english-good-readings item (1+ depth)))) items)))
            (when (notany #'null parts) (list (cons #$and parts))))))))

(defun english-sentence-readings (text depth)
  "The CycL sentences TEXT may be, not yet checked."
  (let ((text (string-trim " " text))
        (results nil))
    (flet ((add (x) (pushnew x results :test #'equal)))
      (when (< depth 4)
        ;; the shapes PARAPHRASE-FORMULA writes without a template
        (when (english-starts? "it is not the case that " text)
          (dolist (inner (english-first (english-good-readings (subseq text 24) (1+ depth)) 3))
            (add (list #$not inner))))
        (when (english-starts? "if " text)
          (dolist (position (english-occurrences ", then " text))
            (let* ((*english-in-rule?* t)
                   (antecedents (english-first (english-rule-side (subseq text 3 position) (1+ depth)) 3))
                   (consequents (and antecedents
                                     (english-first (english-rule-side (subseq text (+ position 7)) (1+ depth)) 3))))
              (dolist (antecedent antecedents)
                (dolist (consequent consequents)
                  (add (list #$implies antecedent consequent)))))))
        (when (english-starts? "there is some " text)
          (let ((position (search " such that " text)))
            (when position
              (let ((variable (subseq text 14 position)))
                (when (english-variable-text? variable)
                  (dolist (inner (let ((*english-in-rule?* t))
                                   (english-first (english-good-readings (subseq text (+ position 11)) (1+ depth)) 3)))
                    (add (list #$thereExists (intern (concatenate 'string "?" variable) :clyc) inner))))))))
        (when (english-starts? "in " text)
          (dolist (position (english-occurrences ", " text))
            (let ((mts (remove-if-not (lambda (term) (and (fort-p term) (ignore-errors (mt? term))))
                                      (english-term-candidates (subseq text 3 position) 3))))
              (when mts
                (dolist (inner (english-first (english-good-readings (subseq text (+ position 2)) (1+ depth)) 3))
                  (dolist (mt mts) (add (list #$ist mt inner))))))))
        (when (english-starts? "every " text)
          (dolist (article '(" is a " " is an " " is a kind of "))
            (dolist (position (english-occurrences article text))
              (dolist (spec (english-slot-terms (subseq text 6 position)))
                (dolist (genl (english-slot-terms (subseq text (+ position (length article)))))
                  (add (list #$genls spec genl)))))))
        (dolist (article '(" is a " " is an " " is an instance of "))
          (dolist (position (english-occurrences article text))
            (dolist (instance (english-slot-terms (subseq text 0 position)))
              (dolist (collection (english-slot-terms (subseq text (+ position (length article)))))
                (add (list #$isa instance collection))))))
        ;; other common wordings of the same two: "X is not a Y", "a X is
        ;; a Y", "all Xs are Ys", "Xs are Ys"
        (dolist (article '(" is not a " " is not an "))
          (dolist (position (english-occurrences article text))
            (dolist (instance (english-slot-terms (subseq text 0 position)))
              (dolist (collection (english-slot-terms (subseq text (+ position (length article)))))
                (add (list #$not (list #$isa instance collection)))))))
        (dolist (prefix '("a " "an "))
          (when (english-starts? prefix text)
            (dolist (article '(" is a " " is an "))
              (dolist (position (english-occurrences article text))
                (when (> position (length prefix))
                  (dolist (spec (english-slot-terms (subseq text (length prefix) position)))
                    (dolist (genl (english-slot-terms (subseq text (+ position (length article)))))
                      (add (list #$genls spec genl)))))))))
        (dolist (position (english-occurrences " are " text))
          (let* ((start (if (english-starts? "all " text) 4 0))
                 (specs (and (> position start)
                             (loop for singular in (english-singulars (subseq text start position))
                                   append (english-slot-terms singular))))
                 (genls (and specs
                             (loop for singular in (english-singulars (subseq text (+ position 5)))
                                   append (english-slot-terms singular)))))
            (dolist (spec specs)
              (dolist (genl genls)
                (add (list #$genls spec genl))))))
        (dolist (formula (english-template-readings text (car (english-templates)) 1))
          (add formula))
        ;; "S and S", "S, S, and S", "S or S"
        (when (and (< depth 2) (null results))
          (let ((items (english-split-list text)))
            (when (cdr items)
              (let ((parts (mapcar (lambda (item) (first (english-good-readings item (+ depth 2)))) items)))
                (when (notany #'null parts) (add (cons #$and parts))))))
          (let ((position (search " or " text)))
            (when position
              (let ((left (first (english-good-readings (subseq text 0 position) (+ depth 2))))
                    (right (first (english-good-readings (subseq text (+ position 4)) (+ depth 2)))))
                (when (and left right) (add (list #$or left right)))))))))
    (nreverse results)))

(defun english-hl-term (term)
  "TERM with each function term that the KB has reified replaced by it."
  (cond ((and (consp term) (fort-p (car term)))
         (let ((arguments (mapcar #'english-hl-term (cdr term))))
           (or (ignore-errors (find-nart (cons (car term) arguments)))
               (cons (car term) arguments))))
        (t term)))

(defun english-known? (sentence)
  "Whether the KB holds SENTENCE as a fact in some microtheory, or for
#$isa and #$genls has it by the hierarchy."
  (and (consp sentence)
       (fort-p (car sentence))
       (not (english-time-up?))
       (let ((arguments (mapcar #'english-hl-term (cdr sentence))))
         ;; the lookup goes by a term of the fact: with none (strings and
         ;; numbers only) or with a variable it would walk the predicate's
         ;; whole extent
         (and (some #'fort-p arguments)
              (not (english-has-variable? arguments))
              (or (ignore-errors (with-all-mts (find-gaf-any-mt (cons (car sentence) arguments))))
                  ;; not stated but true by the hierarchy: Tanzania is a
                  ;; country because it is an independent country
                  (and (= 2 (length arguments)) (every #'fort-p arguments)
                       (cond ((eq (car sentence) #$isa)
                              (ignore-errors (with-all-mts (isa? (first arguments) (second arguments)))))
                             ((eq (car sentence) #$genls)
                              (ignore-errors (with-all-mts (genl? (first arguments) (second arguments))))))))))
       t))

(defun english-has-variable? (tree)
  (cond ((consp tree) (or (english-has-variable? (car tree)) (english-has-variable? (cdr tree))))
        ((and (symbolp tree) tree (not (keywordp tree)))
         (let ((name (symbol-name tree))) (and (plusp (length name)) (char= (char name 0) #\?))))
        (t nil)))

(defun english-well-formed? (sentence)
  (and (not (english-time-up?))
       (ignore-errors
        (with-all-mts (el-wff? sentence #$EverythingPSC)))))

(defun english-good-readings (text depth)
  "The readings of TEXT that are well formed, one the KB holds first."
  (let* ((readings (english-sentence-readings text depth))
         (known (remove-if-not #'english-known? readings))
         (others (remove-if (lambda (reading) (member reading known :test #'equal)) readings)))
    ;; a reading that takes words as a string comes after one that found a term
    ;; the type check is the cost: a reading the KB holds needs none, and
    ;; when there is one the others are not looked at; otherwise the first
    ;; twelve are checked
    (or known
        (remove-if-not #'english-well-formed?
                       (english-first (stable-sort (copy-list others) #'< :key #'english-string-count)
                                      12)))))

(defun english-string-count (tree)
  (cond ((stringp tree) 1)
        ((consp tree) (+ (english-string-count (car tree)) (english-string-count (cdr tree))))
        (t 0)))

(defun english-clean (text)
  "TEXT without the spaces and the full stop or question mark at its ends."
  (let ((text (string-trim '(#\Space #\Tab #\Newline #\Return) text)))
    (string-trim " " (string-right-trim ".?!" text))))

(defun parse-english (text)
  "[Clyc] EXTENSION. The CycL sentences the English sentence TEXT may be,
best first: the readings the KB already holds as a fact, or when there is
none the ones that are well formed. NIL when TEXT is not understood. TEXT is a sentence of the
kind GENERATE-PHRASE writes."
  (unless (stringp text) (error "~s is not of type: STRING." text))
  (with-english-reading
   (let ((whole (string-trim '(#\Space #\Tab #\Newline #\Return) text)))
    ;; the full stop may belong to a string the sentence ends with
    (or (english-good-readings whole 0)
        (let ((clean (english-clean text)))
          (and (string/= clean whole)
               (with-english-reading (english-good-readings clean 0))))))))

(defun parse-english-term (text)
  "[Clyc] EXTENSION. What the English phrase TEXT may name, best first;
TEXT itself, a string, is always the last."
  (unless (stringp text) (error "~s is not of type: STRING." text))
  (with-english-reading
   (english-term-candidates (english-clean text) 0)))

;;; ------------------------------------------------------------------
;;; Questions

(defun english-question-statement (text)
  "TEXT, a question without its question mark, as statements to read."
  (let ((results (list text)))
    (dolist (prefix '("is it true that " "is it the case that "))
      (when (english-starts? prefix text)
        (push (subseq text (length prefix)) results)))
    ;; "is X a Y" -> "X is a Y"
    (when (english-starts? "is " text)
      (dolist (article '(" a " " an "))
        (dolist (position (english-occurrences article text))
          (when (> position 3)
            (push (concatenate 'string (subseq text 3 position) " is" (subseq text position)) results)))))
    ;; "what is X" -> "X is a what"; "what is a X" -> "every X is a what"
    (dolist (prefix '("what is " "what are "))
      (when (english-starts? prefix text)
        (push (concatenate 'string (subseq text (length prefix)) " is a what") results)))
    (dolist (prefix '("what is a " "what is an "))
      (when (english-starts? prefix text)
        (push (concatenate 'string "every " (subseq text (length prefix)) " is a what") results)))
    results))

(defun english-question-readings (text)
  "Two values: the CycL sentences the question TEXT may ask, best first, and
the variables its question words became."
  (with-english-reading
   (let* ((*english-question-variables* nil)
          (*english-question?* t)
          (readings (loop for statement in (english-question-statement (english-clean text))
                          append (english-sentence-readings statement 0)))
          (readings (remove-duplicates readings :test #'equal :from-end t)))
     (values (remove-if-not #'english-well-formed? (english-first readings 12))
             *english-question-variables*))))

(defun parse-english-question (text)
  "[Clyc] EXTENSION. The CycL sentences the English question TEXT may ask,
best first; a question word (what, who, which, something) becomes a variable."
  (unless (stringp text) (error "~s is not of type: STRING." text))
  (values (english-question-readings text)))

(defun english-substitute (sentence bindings)
  (cond ((and (symbolp sentence) (assoc sentence bindings)) (cdr (assoc sentence bindings)))
        ((consp sentence) (cons (english-substitute (car sentence) bindings)
                                (english-substitute (cdr sentence) bindings)))
        (t sentence)))

(defun ask-english (text &key (mt #$EverythingPSC) (max-number 20) (max-time 10))
  "[Clyc] EXTENSION. Ask the English question TEXT and answer in English: a
list of sentences, each an answer written out; (\"Yes\") for a question
with no question word that is proved, NIL for one that is not. Second
value: the CycL sentence asked (with no answer, the first reading)."
  (unless (stringp text) (error "~s is not of type: STRING." text))
  (let ((readings (english-question-readings text)))
   (dolist (sentence readings (values nil (first readings)))
    (let ((answers (ignore-errors
                    (new-cyc-query sentence mt (list :max-number max-number :max-time max-time)))))
      (when answers
        (return
          (values (if (every #'null answers)
                      (list "Yes")
                      (remove-duplicates
                       (loop for bindings in answers
                             collect (generate-phrase (english-substitute sentence bindings)))
                       :test #'string= :from-end t))
                  sentence)))))))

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

;;; [Clyc] A fourth file of Cyc API functions that were registered and had
;;; no body. NEW. Most of these were registered by name only, with no
;;; argument list or docstring, so their behaviour was taken from the OpenCyc
;;; 4.0 server: each was called there and this code written to give the same
;;; values (see tools/tests/api3-forms.txt). Where the server could not be
;;; asked, the choice is marked ASSUMPTION.

;;; SubL primitives

(defun add1 (number) (1+ number))
(defun sub1 (number) (1- number))
(defun add2 (number1 number2) (+ number1 number2))
(defun sub2 (number1 number2) (- number1 number2))
(defun mult2 (number1 number2) (* number1 number2))
(defun div2 (number1 number2) (/ number1 number2))
(defun max2 (number1 number2) (max number1 number2))
(defun min2 (number1 number2) (min number1 number2))
(defun minus (number) (- number))

(defun int/ (number divisor)
  "Integer division, toward zero: (int/ -7 2) is -3."
  (values (truncate number divisor)))

(defun bq-cons (car cdr) (cons car cdr))

(defun bq-vector (list)
  (unless (listp list) (error "~s is not of type: LIST." list))
  (coerce list 'vector))

(defun nconc2 (list1 list2) (nconc list1 list2))

(defun cmerge (list1 list2 predicate &optional (key #'identity))
  (merge 'list list1 list2 predicate :key key))

(defun creduce (function sequence &optional (start 0) end (initial-value nil initial-value?))
  (if initial-value?
      (reduce function sequence :start start :end end :initial-value initial-value)
      (reduce function sequence :start start :end end)))

(defun copy-hash-table (table)
  (let ((copy (make-hash-table :test (hash-table-test table) :size (hash-table-size table))))
    (maphash (lambda (key value) (setf (gethash key copy) value)) table)
    copy))

(defun infinity-p (object)
  (and (floatp object)
       (or (> object most-positive-double-float) (< object most-negative-double-float))
       t))

(defun not-a-number-p (object)
  (and (floatp object) (/= object object)))

(defun potential-number-p (string)
  "Whether STRING reads as a number."
  (and (stringp string)
       (plusp (length string))
       (let ((*read-eval* nil))
         (numberp (ignore-errors (let ((*package* (find-package :clyc))) (read-from-string string)))))))

(defun macrop (object)
  (and (symbolp object) (macro-function object) t))

(defun sequencep (object)
  (typep object 'sequence))

(defun set-nth (n list value)
  "Set element N of LIST to VALUE. Returns the list from that element on, as the server does."
  (let ((tail (nthcdr n list)))
    (setf (car tail) value)
    tail))

(defun set-aref (vector index value)
  (setf (aref vector index) value))

(defun single-byte-p (object)
  (and (integerp object) (<= 0 object 255)))

(defun string-designatorp (object)
  (or (stringp object) (symbolp object) (characterp object)))

(defun name-character (name)
  (name-char name))

(defun property-list-member (indicator plist)
  "The tail of PLIST that starts at INDICATOR, or NIL."
  (loop for tail on plist by #'cddr
        when (eq (car tail) indicator) return tail))

(defun read-from-string-ignoring-errors (string &optional (eof-error-p t) eof-value (start 0) end)
  "Read one form from STRING, or NIL if it cannot be read. Read-time
evaluation is off."
  (declare (ignore eof-error-p))
  ;; The second value is where reading stopped, as the server gives it (the
  ;; Java client's CycLFormat reads it), or :error.
  (let ((*read-eval* nil))
    (handler-case (read-from-string string nil eof-value :start start :end end)
      (error () (values nil :error)))))

(defun string-substitute (new old string &optional (test #'char=))
  "STRING with each occurrence of the string OLD replaced by NEW."
  (if (zerop (length old))
      string
      (with-output-to-string (out)
        (loop with start = 0
              for position = (search old string :start2 start :test test)
              do (write-string string out :start start :end (or position (length string)))
              while position
              do (write-string new out)
                 (setf start (+ position (length old)))))))

(defun string-w/o-control-chars? (string)
  (and (stringp string)
       (every (lambda (char) (>= (char-code char) 32)) string)))

(defun variable-count ()
  "The number of HL variables there are."
  *variable-max*)

(defmacro with-immediate-execution (&body body)
  `(progn ,@body))

(defun destructuring-bind-must-consp (object tree position)
  (unless (consp object)
    (cdestructuring-bind-error tree position))
  t)

(defun destructuring-bind-must-listp (object tree position)
  (unless (listp object)
    (cdestructuring-bind-error tree position))
  t)

(defun cdestructuring-bind-error (tree position)
  (error "Invalid argument list for the pattern ~s at ~s." tree position))

(defun notify (format-string &rest arguments)
  "Print a message for the user on a line of its own."
  (format t "~&~?~%" format-string arguments)
  nil)

(defun gc (&optional full?)
  (sb-ext:gc :full full?)
  nil)

(defun gc-dynamic () (sb-ext:gc) nil)
(defun gc-ephemeral () (sb-ext:gc) nil)
(defun gc-full () (sb-ext:gc :full t) nil)
(defun possibly-gc () nil)

(defun get-timezone ()
  "Hours west of Greenwich."
  (nth-value 8 (get-decoded-time)))

;;; Locks. A lock is an SBCL mutex, as the port's own locks are.

(defun make-lock (name)
  (sb-thread:make-mutex :name name))

(defun lock-p (object)
  (typep object 'sb-thread:mutex))

(defun lock-name (lock)
  (sb-thread:mutex-name lock))

(defun lock-locker (lock)
  "The process that holds LOCK, or NIL."
  (sb-thread:mutex-owner lock))

(defun lock-idle-p (lock)
  (null (sb-thread:mutex-owner lock)))

(defun seize-lock (lock)
  (sb-thread:grab-mutex lock))

(defun release-lock (lock)
  (sb-thread:release-mutex lock :if-not-owner :punt)
  lock)

;;; Processes. A process is a thread.

(defun processp (object)
  (bt:threadp object))

(defun process-name (process)
  (bt:thread-name process))

(defun process-active-p (process)
  (and (bt:threadp process) (bt:thread-alive-p process)))

(defun process-valid-p (process)
  (valid-process-p process))

(defun process-state (process)
  (if (bt:thread-alive-p process) :run :dead))

(defun process-whostate (process)
  (if (bt:thread-alive-p process) "Run" "Dead"))

(defun all-processes ()
  (bt:all-threads))

(defun process-yield ()
  (bt:thread-yield)
  nil)

(defun interrupt-process (process function)
  (bt:interrupt-thread process function)
  process)

(defun kill-process (process)
  "Stop PROCESS, which may not be the one calling."
  (when (and (bt:threadp process)
             (bt:thread-alive-p process)
             (not (eq process (bt:current-thread))))
    (bt:destroy-thread process)
    t))

(defun kill-process-named (name)
  "[Cyc] Kills any process having the given process name."
  (let ((killed nil))
    (dolist (process (bt:all-threads))
      (when (and (equal name (bt:thread-name process)) (kill-process process))
        (push process killed)))
    killed))

(defvar *process-block-lock* (sb-thread:make-mutex :name "process block"))
(defvar *process-block-queue* (sb-thread:make-waitqueue :name "process block"))
(defvar *unblocked-processes* nil)

(defun process-block ()
  "Stop the calling process until another calls PROCESS-UNBLOCK on it."
  (let ((me (bt:current-thread)))
    (sb-thread:with-mutex (*process-block-lock*)
      (loop until (member me *unblocked-processes*)
            do (sb-thread:condition-wait *process-block-queue* *process-block-lock*))
      (setf *unblocked-processes* (remove me *unblocked-processes*))))
  nil)

(defun process-unblock (process)
  (sb-thread:with-mutex (*process-block-lock*)
    (pushnew process *unblocked-processes*)
    (sb-thread:condition-broadcast *process-block-queue*))
  process)

(defun show-processes (&optional (stream *standard-output*))
  (dolist (process (bt:all-threads))
    (format stream "~&~a~30t~a~%" (bt:thread-name process) (process-whostate process)))
  nil)

;;; Dictionaries, which are hash tables here (see dictionary.lisp)

(defun dictionary-length (dictionary)
  (hash-table-count dictionary))

(defun dictionary-lookup (dictionary key &optional default)
  (gethash key dictionary default))

(defun dictionary-keys (dictionary)
  (loop for key being the hash-keys of dictionary collect key))

(defun dictionary-values (dictionary)
  (loop for value being the hash-values of dictionary collect value))

(defun dictionary-remove (dictionary key)
  (remhash key dictionary)
  key)

(defun dictionary-remove-from-value (dictionary key element &optional (test #'eql))
  "Take ELEMENT out of the list stored under KEY."
  (multiple-value-bind (value found?) (gethash key dictionary)
    (when found?
      ;; [Clyc] 2026-12-30 (utildirect): when the last element goes the key
      ;; goes with it, as on the server
      (let ((left (remove element value :test test)))
        (if left
            (setf (gethash key dictionary) left)
            (remhash key dictionary)))))
  dictionary)

(defun clear-dictionary (dictionary)
  (clrhash dictionary)
  dictionary)

;;; Terms

(defun cycl-nart-p (object)
  "Whether OBJECT is a reified function term, or a closed formula whose
function is reifiable and so stands for one."
  (cond ((nart-p object) t)
        ((consp object)
         (and (fort-p (first object))
              (reifiable-functor? (first object))
              (closed? object)
              t))
        (t nil)))

(defun cycl-naut-p (object)
  "Whether OBJECT is a function term that is not reified: a formula headed
by a function, and not one CYCL-NART-P accepts."
  ;; [Clyc] 2026-12-29 (apipred): not (#$Quote X); and a variable in the
  ;; functor place counts, as on the server ((?X ?Y)).
  (and (consp object)
       (or (and (el-var? (first object)) t)
           (and (fort-p (first object))
                (not (eq (first object) #$Quote))
                (function? (first object))
                (not (cycl-nart-p object))))))

(defun constant-namespace (constant)
  "[Cyc] Return the namespace to which the constant belongs."
  (let* ((name (constant-name constant))
         (colon (position #\: name)))
    (if colon (subseq name 0 colon) "cyc")))

(defun constant-name-within-namespace (constant)
  "[Cyc] Return the constant name within its namespace."
  (let* ((name (constant-name constant))
         (colon (position #\: name)))
    (if colon (subseq name (1+ colon)) name)))

(defun constant-names-in-string (string)
  (let ((names nil) (start 0))
    (loop for position = (search "#$" string :start2 start)
          while position
          do (let ((end (or (position-if-not #'valid-constant-name-char-p string :start (+ position 2))
                            (length string))))
               (push (subseq string (+ position 2) end) names)
               (setf start end)))
    names))

(defun fort-for-string (string)
  "The constant named STRING, or the function term STRING is the formula of.
NIL when there is none."
  ;; [Clyc] 2026-12-31 (apiport test apisweep1): as the server answers: a term is
  ;; given back, anything else that is no string is NIL.
  (when (fort-p string) (return-from fort-for-string string))
  (unless (stringp string) (return-from fort-for-string nil))
  (let ((string (string-trim " " string)))
    (cond ((zerop (length string)) nil)
          ((char= (char string 0) #\()
           ;; reading a name that is not in the KB would make a constant
           (when (every #'find-constant (constant-names-in-string string))
             (let* ((*read-eval* nil)
                    (*package* (find-package :clyc))
                    (formula (ignore-errors (read-from-string string))))
               (and (consp formula) (find-nart formula)))))
          (t (find-constant (if (and (> (length string) 2) (string= "#$" string :end2 2))
                                (subseq string 2)
                                string))))))

(defun cyclist-notes (fort &optional mt)
  (with-optional-mt-relevance (mt)
    (pred-values fort #$cyclistNotes 1 2)))

(defun cyc-recreate (constant)
  "[Cyc] Doesn't unassert the bookkeeping info, but it might actually move it, or change its format somehow."
  ;; [Clyc] As seen on the server (steps-test.sh kernfam): the constant stays,
  ;; with its name, and everything said about it or with it is gone, its
  ;; #$isa too.
  ;; [Clyc] 2026-12-30 (illops3): what is no constant comes back as it is,
  ;; as on the server ((cyc-recreate 5) is 5)
  (unless (and (constant-p constant) (valid-constant? constant))
    (return-from cyc-recreate constant))
  (when (and (constant-p constant) (valid-constant? constant))
    (with-kb-journal-entry (result (list :recreate (constant-name constant)))
      (dolist (assertion (all-term-assertions constant t))
        (when (valid-assertion assertion)
          (ignore-errors (tms-remove-assertion assertion))))
      (setf result constant))))

;;; Taxonomy

(defun all-genls-in-any-mt (col)
  (with-every-mt-relevant (all-genls col)))

(defun all-isa-in-any-mt (term)
  (with-every-mt-relevant (all-isa term)))

(defun all-fort-instances-in-all-mts (col)
  (with-every-mt-relevant (remove-if-not #'fort-p (all-instances col))))

(defun local-disjoint-with (col &optional mt tv)
  "The collections asserted to be disjoint with COL, in either order."
  ;; [Clyc] 2026-12-30: the server's third argument; one that is no SBHL
  ;; truth value is an error there, in these words.
  (when (and tv (not (sbhl-true-tv-p tv)))
    (error "tv, ~a, does not satisfy sbhl-true-tv-p" tv))
  (with-optional-mt-relevance (mt)
    (remove-duplicates (append (pred-values col #$disjointWith 1 2)
                               (pred-values col #$disjointWith 2 1)))))

(defun hierarchical-collections? (col1 col2 &optional mt)
  "Whether one of the two collections is a genl of the other."
  (and (or (genl? col1 col2 mt) (genl? col2 col1 mt)) t))

(defun tacit-coextensional? (col1 col2 &optional mt)
  ;; ASSUMPTION: each is a genl of the other. The server gives NIL for #$Dog
  ;; and #$Animal, which this does too.
  (and (not (eq col1 col2)) (genl? col1 col2 mt) (genl? col2 col1 mt) t))

(defun sample-leaf-specs (col &optional (n 1) mt tv)
  (declare (ignore tv)) ; [Clyc] 2026-12-30: the server takes it
  "N of the most specific specs of COL, picked at random."
  (let ((leaves (collection-leaves col mt))
        (result nil))
    (loop repeat n
          while leaves
          do (let ((pick (nth (random (length leaves)) leaves)))
               (push pick result)
               (setf leaves (remove pick leaves))))
    (nreverse result)))

(defun all-spec-preds-wrt-type (pred col arg &optional mt tv)
  "[Cyc] Returns those all-spec-preds of PRED for which instances of COL are legal in arguments in position ARG"
  (with-optional-mt-relevance (mt)
    (remove-if-not (lambda (spec)
                     (and (fort-p spec)
                          (let ((constraints (argn-isa spec arg)))
                            (and constraints
                                 (every (lambda (constraint) (genl? col constraint)) constraints)))))
                   (adjoin pred (all-spec-predicates pred nil tv)))))

(defun all-spec-preds-wrt-arg (pred fort arg &optional mt tv)
  "[Cyc] Returns those all-spec-preds of PRED for which FORT is legal as arguments in position ARG"
  (with-optional-mt-relevance (mt)
    (remove-if-not (lambda (spec)
                     (and (fort-p spec)
                          (let ((constraints (argn-isa spec arg)))
                            (and constraints
                                 (every (lambda (constraint) (isa? fort constraint)) constraints)))))
                   (adjoin pred (all-spec-predicates pred nil tv)))))

;;; The most general microtheories in which a link holds

(defun max-mts-where (candidates test)
  "The members of CANDIDATES that pass TEST and have no proper genl
microtheory among those that pass."
  (let ((passing (remove-if-not test (remove-duplicates candidates :test #'equal))))
    (setf passing
          (remove-if (lambda (mt)
                       (some (lambda (other)
                               (and (not (equal other mt))
                                    (genl-mt? mt other)
                                    (not (genl-mt? other mt))))
                             passing))
                     passing))
    ;; #$BaseKB and #$UniversalVocabularyMt are each a genlMt of the other.
    ;; ASSUMPTION from the server's answers: of the two it names the second.
    (if (and (member #$BaseKB passing) (member #$UniversalVocabularyMt passing))
        (remove #$BaseKB passing)
        passing)))

(defun link-assertion-mts (terms pred)
  (with-every-mt-relevant
    (remove-duplicates
     (loop for term in terms
           when (indexed-term-p term)
             append (mapcar #'assertion-mt (gather-gaf-arg-index term 1 pred)))
     :test #'equal)))

(defun max-floor-mts-of-isa-paths (term collection &optional tv)
  "[Cyc] Returns in what (most-genl) mts TERM is an instance of COLLECTION"
  ;; [Clyc] 2026-12-30 (apipair 382 and 366): a term and itself give
  ;; (#$BaseKB) on the server, here and for the genls paths, also where the
  ;; term is no collection.
  (when (and (eq term collection) (fort-p term))
    (return-from max-floor-mts-of-isa-paths (list #$BaseKB)))
  (let ((candidates (append (link-assertion-mts (list term) #$isa)
                            (link-assertion-mts (with-every-mt-relevant (all-isa term)) #$genls))))
    (max-mts-where candidates (lambda (mt) (isa? term collection mt tv)))))

(defun max-floor-mts-of-genls-paths (spec genl &optional tv)
  "[Cyc] @return listp; Returns in what (most-genl) mts GENL is a genls of SPEC"
  (when (and (eq spec genl) (fort-p spec))
    (return-from max-floor-mts-of-genls-paths (list #$BaseKB)))
  (let ((candidates (link-assertion-mts (cons spec (with-every-mt-relevant (all-genls spec))) #$genls)))
    (max-mts-where candidates (lambda (mt) (genl? spec genl mt tv)))))

(defun max-floor-mts-of-genl-predicate-paths (spec genl &optional tv)
  "[Cyc] @return listp; In what (most-genl) mts is GENL a genlPred of SPEC?"
  (let* ((preds (cons spec (with-every-mt-relevant (all-genl-predicates spec))))
         (candidates (append (link-assertion-mts preds #$genlPreds)
                             (link-assertion-mts preds #$genlInverse))))
    (max-mts-where candidates (lambda (mt) (genl-predicate? spec genl mt tv)))))

(defun max-floor-mts-of-genl-inverse-paths (spec genl-inverse &optional tv)
  "[Cyc] In what (most-genl) mts is GENL-INVERSE a genlInverse of SPEC?"
  ;; [Clyc] 2026-12-30 (apigood3): a term and itself, #$BaseKB, as the
  ;; server answers (for whatever term, as with the genls paths above)
  (when (and (eq spec genl-inverse) (fort-p spec))
    (return-from max-floor-mts-of-genl-inverse-paths (list #$BaseKB)))
  (let* ((preds (append (list spec)
                        (with-every-mt-relevant (all-genl-predicates spec))
                        (with-every-mt-relevant (all-genl-inverses spec))))
         (candidates (append (link-assertion-mts preds #$genlPreds)
                             (link-assertion-mts preds #$genlInverse))))
    (max-mts-where candidates (lambda (mt) (genl-inverse? spec genl-inverse mt tv)))))

;;; Indexing

(defun key-exception-rule-index (rule &optional mt)
  "[Cyc] Return a list of the keys to the next index level below RULE MT."
  (remove-duplicates
   (if mt
       (mapcar #'assertion-direction (ignore-errors (gather-exception-rule-index rule mt)))
       (mapcar #'assertion-mt (ignore-errors (with-every-mt-relevant (gather-exception-rule-index rule)))))
   :test #'equal))

(defun key-pragma-rule-index (rule &optional mt)
  "[Cyc] Return a list of the keys to the next index level below RULE MT."
  (remove-duplicates
   (if mt
       (mapcar #'assertion-direction (ignore-errors (gather-pragma-rule-index rule mt)))
       (mapcar #'assertion-mt (ignore-errors (with-every-mt-relevant (gather-pragma-rule-index rule)))))
   :test #'equal))

(defun num-decontextualized-ist-predicate-rule-index (pred &optional sense direction)
  "[Cyc] Return the raw assertion count at PRED SENSE DIRECTION."
  (if sense
      (num-ist-pred-rule-index pred sense direction)
      (+ (num-ist-pred-rule-index pred :pos direction)
         (num-ist-pred-rule-index pred :neg direction))))

;;; Supports and arguments

(defun hl-justify-expanded (support)
  "The supports of SUPPORT, each replaced by its own supports for as long as
it has any other than itself."
  ;; [Clyc] 2026-12-31 (apiport test apisweep1): as the server answers
  (unless (listp support) (error "~s is not of type: LIST." support))
  (unless (support-p support) (return-from hl-justify-expanded nil))
  (let ((result nil) (seen nil))
    (labels ((expand (support)
               (unless (member support seen :test #'equal)
                 (push support seen)
                 (let ((justification (and (not (assertion-p support))
                                           (ignore-errors (hl-justify support)))))
                   (if (or (null justification)
                           (and (null (cdr justification))
                                (equal (first justification) support)))
                       (push support result)
                       (mapc #'expand justification))))))
      (expand support))
    (nreverse result)))

(defun cyc-add-argument-unjournalled (sentence cycl-supports &optional mt properties verify-supports)
  "[Cyc] Tell Cyc to conclude SENTENCE (optionally in MT) based on the list of CYCL-SUPPORTS which should themselves be assertions or otherwise valid for support-p."
  (declare (ignore verify-supports))
  (let ((mt (or mt *mt*))
        (direction (getf properties :direction :forward))
        (added? nil))
    ;; [Clyc] 2026-12-30 (countforms test argsweep1, 100 arguments given to
    ;; new sentences on stored facts; 121 of 200 at first). As on the server:
    ;; - the sentence is checked as an assert checks it: (#$genls #$Asphalt
    ;;   #$Liquid-StateOfMatter) and (#$isa #$RotationOfEarth #$Air) are
    ;;   refused whatever supports them (this stored anything);
    ;; - forward inference then runs for the new fact, as after an assert
    ;;   (a new #$arg1Genl fact got none of what follows from it).
    (when (and cycl-supports (every #'support-p cycl-supports))
      (multiple-value-bind (canonical canon-mt)
          (ignore-errors (canonicalize-assert-sentence sentence mt))
        (when (consp canonical)
          (let* ((canon-mt (or canon-mt mt))
                 (mt-var (with-inference-mt-relevance-validate canon-mt)))
            (let* ((*mt* (update-inference-mt-relevance-mt mt-var))
                   (*relevant-mt-function* (update-inference-mt-relevance-function mt-var))
                   (*relevant-mts* (update-inference-mt-relevance-mt-list mt-var))
                   (*within-fi-operation?* t))
              (dolist (pair canonical)
                (destructuring-bind (clause &optional variable-map &rest more) pair
                  (declare (ignore more))
                  ;; (argsweep2 line 34: a stored fact of a commutative
                  ;; predicate may have its arguments in the other order
                  ;; than the canonicalizer gives; the argument goes to
                  ;; that fact, not to a second one)
                  (unless (ignore-errors (find-assertion clause canon-mt))
                    (let ((swapped (ignore-errors (clyc-swapped-commutative-gaf-cnf clause))))
                      (when (and swapped (ignore-errors (find-assertion swapped canon-mt)))
                        (setf clause swapped))))
                  (when (hl-add-argument (create-deduction-spec cycl-supports) clause canon-mt direction variable-map)
                    (setf added? t)))))
            (when added?
              (perform-forward-inference))))))
    added?))

(defun cyc-remove-argument-unjournalled (sentence cycl-supports &optional mt)
  "[Cyc] Remove the argument for SENTENCE specified by CYCL-SUPPORTS."
  ;; [Clyc] 2026-12-30 (argsweep1): T also when the sentence is not in the
  ;; KB, as the server answers (and as an unassert of an absent sentence
  ;; does).
  (let ((assertion (find-assertion-cycl sentence (or mt *mt*))))
    (if (null assertion)
        ;; (with supports that are supports: a list of sentences is NIL,
        ;; as it is for the server: argscen, edfam2, kernfam)
        (and cycl-supports (every #'support-p cycl-supports) t)
        (let ((deduction (find-deduction assertion cycl-supports)))
          (when deduction
            (tms-remove-argument deduction assertion)
            t)))))

(defun tms-reconsider-assertion-arguments (assertion)
  "Remove each argument of ASSERTION that rests on something no longer in
the KB; the assertion goes with its last argument."
  (when (valid-assertion? assertion)
    (dolist (argument (copy-list (assertion-arguments assertion)))
      (when (and (not (asserted-argument-p argument))
                 (valid-assertion? assertion)
                 (some (lambda (support)
                         (and (assertion-p support) (not (valid-assertion? support))))
                       (deduction-supports argument)))
        (tms-remove-argument argument assertion))))
  t)

(defun cyc-tms-reconsider-sentence (sentence &optional mt)
  "[Cyc] Reconsider all arguments for SENTENCE within MT. Return T if the operation succeeded, NIL if there was an error."
  ;; [Clyc] T for any sentence, in the KB or not, as on the server; NIL for
  ;; what is not a sentence
  ;; [Clyc] 2027-01-01: nor for one with a bare symbol in it
  (and (consp sentence)
       (not (clyc-bare-symbol-sentence-not-in-kb? sentence (or mt *mt*)))
       (let ((assertions (find-kb-assertions sentence (or mt *mt*))))
         (dolist (assertion assertions)
           (tms-reconsider-assertion-arguments assertion))
         t)))

(defun fi-tms-reconsider-formula (formula mt)
  "[Cyc] Reconsider all arguments for FORMULA within MT. Return T if the operation succeeded, NIL if there was an error."
  (cyc-tms-reconsider-sentence formula mt))

(defun fi-tms-reconsider-term (term &optional mt)
  "[Cyc] Reconsider all arguments involving TERM. If MT is provided, then only arguments in that microtheory are reconsidered."
  (clyc-fi-expect (or (fort-p term) (consp term)) "a term" term)
  (dolist (assertion (with-every-mt-relevant (gather-index term t)))
    (when (or (null mt) (equal mt (assertion-mt assertion)))
      (tms-reconsider-assertion-arguments assertion)))
  t)

(defun fi-tms-reconsider-gafs (term &optional arg predicate mt)
  "[Cyc] Reconsider all arguments for all gaf formulas involving TERM. ARG optionally constrains gafs such that the TERM occupies a specific arg position. PREDICATE optionally constrains gafs to that predicate."
  (clyc-fi-expect (or (fort-p term) (consp term)) "a term" term)
  (dolist (assertion (with-every-mt-relevant (gather-index term t)))
    (when (and (gaf-assertion? assertion)
               (or (null mt) (equal mt (assertion-mt assertion)))
               (or (null predicate) (eq predicate (gaf-arg assertion 0)))
               (or (null arg) (equal term (gaf-arg assertion arg))))
      (tms-reconsider-assertion-arguments assertion)))
  t)

(defun fi-tms-reconsider-mt (mt)
  "[Cyc] Reconsider all arguments for all formulas within MT. Return T if the operation succeeded, NIL if there was an error."
  (dolist (assertion (gather-mt-index mt))
    (tms-reconsider-assertion-arguments assertion))
  t)

;;; The older interface: state of the last operation

(defun fi-get-error ()
  "The error of the last fi- operation, or NIL."
  *fi-error*)

(defun fi-get-warning ()
  "The warning of the last fi- operation, or NIL."
  *fi-warning*)

(defun fi-timestamp-constant (cyclist time &optional why second)
  "Record who made the constant last created through this interface, and when."
  (fi-timestamp-constant-int cyclist time why second))

(defun fi-timestamp-assertion (cyclist time &optional why second)
  "Record who made the assertions last asserted through this interface, and when."
  (fi-timestamp-assertion-int cyclist time why second))

(defun fi-reassert (formula mt &optional (strength :default) direction)
  "Assert FORMULA in MT again: remove what is there and assert it afresh."
  (cyc-unassert formula mt)
  (fi-assert formula mt strength direction))

;; [Clyc] RECONSTRUCTED from the server's answers (steps-test.sh fiscen; the
;; original is declared without a body). All four arguments are required
;; there. A fact that is in the KB gets the direction, and its own asserted
;; argument the strength; nothing is made that was not there, a rule keeps
;; its direction, and the answer is T whenever the arguments are of the right
;; kinds.
(defun fi-reassert-int (formula mt strength direction)
  "Give the assertion of FORMULA in MT the STRENGTH and DIRECTION."
  (reset-fi-error-state)
  (unless (el-formula-p formula)
    (signal-fi-error (list :arg-error "Expected a cons, got ~S" formula))
    (return-from fi-reassert-int nil))
  (setf mt (fi-convert-to-assert-hlmt mt))
  (when (fi-error-signaled?)
    (return-from fi-reassert-int nil))
  (unless (el-strength-p strength)
    (signal-fi-error (list :arg-error "Expected :default or :monotonic, got ~S" strength))
    (return-from fi-reassert-int nil))
  (unless (direction-p direction)
    (signal-fi-error (list :arg-error "Expected a direction, got ~S" direction))
    (return-from fi-reassert-int nil))
  (let ((assertion (ignore-errors (find-assertion-cycl formula mt))))
    (when (and (assertion-p assertion) (valid-assertion? assertion)
               (gaf-assertion? assertion))
      (let ((asserted (get-asserted-argument assertion))
            (hl-tv (tv-from-truth-strength (assertion-truth assertion) strength)))
        (when (and asserted (not (eq hl-tv (argument-tv asserted))))
          (tms-change-asserted-argument-tv assertion asserted hl-tv)))
      (unless (eq direction (assertion-direction assertion))
        (tms-change-direction assertion direction)
        (perform-forward-inference))))
  t)

(defun fi-lookup (formula mt)
  "[Cyc] Returns two values when looking up the EL FORMULA in the microtheory MT. The
first is the formula in a list when it is asserted in MT itself, else NIL."
  (clyc-fi-expect (consp formula) "a cons" formula)
  ;; [Clyc] 2026-12-30 (forms test fiapi, by SAFE-FI on the server): the
  ;; formula in a list when it stands in MT itself, NIL when it does not
  ;; (another microtheory, a formula that only follows, one that is false).
  ;; Before, the canonical clauses came back whether it was there or not.
  (let ((assertion (ignore-errors (find-assertion-cycl formula mt))))
    (values (and assertion (list formula))
            (and assertion t))))

;; [Clyc] 2026-12-31 (apiport test justport): rewritten from the server's
;; answers through its API port. It gives the supports of one argument, the
;; first in the assertion's list: ((:ASSERTION FORMULA MT)) when that one is
;; the asserting itself, else what it was deduced from, as a flat list of
;; (:ASSERTION FORMULA MT) for an assertion (a rule with the engine's own
;; variable names, ?var0) and (MODULE SENTENCE MT) for another support,
;; ((:ISA (#$isa A COL) MT)). A rule's own formula gives NIL. This one gave
;; a list for each argument, with the support objects themselves in it.
(defun clyc-fi-support (support)
  (cond ((assertion-p support)
         (list :assertion
               (or (ignore-errors (assertion-formula support))
                   (ignore-errors (assertion-el-formula support)))
               (assertion-mt support)))
        (t (let ((hl-support (cond ((hl-support-p support) support)
                                   ((kb-hl-support-p support)
                                    (ignore-errors (kb-hl-support-hl-support support))))))
             (if hl-support
                 (list (hl-support-module hl-support)
                       (hl-support-sentence hl-support)
                       (hl-support-mt hl-support))
                 support)))))

(defun fi-justify (formula mt &optional backchain)
  "The supports of the first argument of the assertion of FORMULA in MT:
((:ASSERTION FORMULA MT)) when it is asserted, or what it was deduced from."
  (declare (ignore backchain))
  (clyc-fi-expect (consp formula) "a cons" formula)
  (let ((assertion (ignore-errors (find-assertion-cycl formula mt))))
    (cond ((and assertion (gaf-assertion? assertion))
           (let ((argument (first (assertion-arguments assertion))))
             (cond ((null argument) nil)
                   ((asserted-argument-p argument)
                    (list (list :assertion formula mt)))
                   (t (mapcar #'clyc-fi-support (deduction-supports argument))))))
          (assertion nil)
          (t
           (signal-fi-warning (list :assertion-not-present
                                    "Formula ~S in mt ~S is not in the KB"
                                    formula mt))
           nil))))

;;; Continuing a query

(defun cyc-continue-query (&optional (query-id :last) properties)
  "[Cyc] Continues a query started by @xref cyc-query. If QUERY-ID is :last, the most recent query is continued."
  ;; The server's own cyc-continue-query only signals that it is deprecated.
  (let ((inference (if (eq query-id :last) *last-cyc-query-inference* query-id)))
    ;; [Clyc] 2027-01-02: CONTINUE-INFERENCE now takes :continuable? as NIL
    ;; when it is not given, as on the server; this function of Clyc's own
    ;; keeps the query continuable unless told otherwise, and gives NIL for
    ;; a query that has nothing more.
    (when (continuable-inference-p inference)
      (continue-inference inference
                          (if (eq (getf properties :continuable? :unset) :unset)
                              (list* :continuable? t properties)
                              properties)))))

;; [Clyc] 2026-12-31 (apiport test fiport): both are errors on the server,
;; with these words. They continued and described the last query here.
(defun fi-continue-last-ask (&optional backchain number time depth reconsider-deep)
  "[Cyc] Continue the last ask that was performed with more resources."
  (declare (ignore backchain number time depth reconsider-deep))
  (error "fi-continue-last-ask-int is deprecated; use CONTINUE-INFERENCE instead."))

(defun fi-ask-status ()
  (error "fi-ask-status is deprecated: use INFERENCE-SUSPEND-STATUS"))

(defun find-problem-store-by-id (id)
  (find id (all-problem-stores) :key #'problem-store-suid))

(defun find-inference-by-id (store id)
  "The inference numbered ID in the problem store STORE."
  (id-index-lookup (problem-store-inference-id-index store) id))

(defun find-inference-by-ids (store-id inference-id)
  (let ((store (find-problem-store-by-id store-id)))
    (and store (find-inference-by-id store inference-id))))

(defun find-inference-answer-by-ids (store-id inference-id answer-id)
  (let ((inference (find-inference-by-ids store-id inference-id)))
    (and inference (find-inference-answer-by-id inference answer-id))))

;;; Templates evaluated for each answer

(defun query-template-eval (template sentence &optional mt query-properties)
  "[Cyc] Ask SENTENCE in MT under the resource constraints query-properties TEMPLATE is a SubL template which is evaluated once for each set of bindings returned. Returns the number of sets of bindings."
  (let ((answers (new-cyc-query sentence mt query-properties)))
    (dolist (answer answers)
      (eval (sublis (mapcar (lambda (binding) (cons (car binding) (list 'quote (cdr binding))))
                            answer)
                    template)))
    (length answers)))

(defun ask-template-eval (template sentence &optional mt backchain number time depth)
  "[Cyc] Ask SENTENCE in MT under the resource constraints BACKCHAIN NUMBER TIME DEPTH TEMPLATE is a SubL template which is evaluated once for each set of bindings returned."
  (query-template-eval template sentence mt (older-query-properties backchain number time depth)))

;;; Modules and images

(defun undeclare-inference-removal-module (name &optional quiet?)
  "Take the removal module NAME out of use. Returns T if there was one."
  (declare (ignorable quiet?)) ; [Clyc] 2026-12-30: the server takes a second argument (self-check arity)
  (let ((hl-module (find-hl-module-by-name name)))
    (when hl-module
      (remove-hl-module hl-module)
      t)))

(defun write-image (filename)
  "Save the running system, KB included, as an image in FILENAME."
  (save-world filename))

;;; Iteration and relevance macros of the API that had no definition

(defmacro do-constants ((var &optional (progress-message "mapping Cyc constants") &key done)
                        &body body)
  "[Cyc] Iterate over all HL constant datastructures, executing BODY within the scope of VAR."
  `(do-kb-suid-table (,var (do-constants-table) :progress-message ,progress-message :done ,done)
     ,@body))

(defmacro do-narts ((var &optional (progress-message "mapping Cyc NARTs") &key done)
                    &body body)
  "[Cyc] Iterate over all HL NART datastructures, executing BODY within the scope of VAR."
  `(do-kb-suid-table (,var (do-narts-table) :progress-message ,progress-message :done ,done)
     ,@body))

(defmacro do-deductions ((var &optional (progress-message "mapping Cyc deductions") &key done)
                         &body body)
  "[Cyc] Iterate over all HL deduction datastructures, executing BODY within the scope of VAR."
  `(do-kb-suid-table (,var (do-deductions-table) :progress-message ,progress-message :done ,done)
     ,@body))

(defmacro do-forts ((var &optional (progress-message "mapping Cyc FORTs") &key done)
                    &body body)
  "[Cyc] Iterate over all HL FORT datastructures, executing BODY within the scope of VAR.
Iteration halts as soon as DONE becomes non-nil."
  (alexandria:with-gensyms (visit)
    `(flet ((,visit (,var) ,@body))
       (do-constants (,var ,progress-message :done ,done) (,visit ,var))
       (unless ,done
         (do-narts (,var ,progress-message :done ,done) (,visit ,var))))))

(defmacro do-all-instances ((instance-var term &optional mt tv done-var search-type) &body body)
  "[Cyc] Iterator: INSTANCE-VAR is bound to each instance of TERM. NIL as DONE-VAR means no early stop."
  (declare (ignore search-type))
  `(dolist (,instance-var (all-instances ,term ,mt ,tv))
     ,@(when done-var `((when ,done-var (return nil))))
     ,@body))

(defmacro do-all-fort-instances ((instance-var term &optional mt tv done-var search-type) &body body)
  "[Cyc] Like @xref do-all-instances except only iterates over forts. Deprecated."
  `(do-all-instances (,instance-var ,term ,mt ,tv ,done-var ,search-type)
     (when (fort-p ,instance-var)
       ,@body)))

(defmacro do-all-quoted-instances ((instance-var term &optional mt tv done-var search-type) &body body)
  "[Cyc] Iterator over the quoted instances of TERM."
  (declare (ignore search-type))
  `(dolist (,instance-var (all-quoted-instances ,term ,mt ,tv))
     ,@(when done-var `((when ,done-var (return nil))))
     ,@body))

(defmacro with-genl-mts (mt &body body)
  "[Cyc] MT and all its genl mts are relevant within BODY."
  `(let ((*mt* ,mt)
         (*relevant-mt-function* #'relevant-mt-is-genl-mt))
     ,@body))

(defmacro with-mt (mt &body body)
  "[Cyc] MT and all its genl mts are relevant within BODY."
  `(with-genl-mts ,mt ,@body))

(defmacro with-just-mt (mt &body body)
  "[Cyc] Only MT is relevant within BODY (no genl mts)."
  `(let ((*mt* ,mt)
         (*relevant-mt-function* #'relevant-mt-is-eq))
     ,@body))

(defmacro with-any-mt (&body body)
  "[Cyc] Any mt can be used for relevance for a particular inference within &BODY."
  `(let ((*mt* #$InferencePSC)
         (*relevant-mt-function* #'relevant-mt-is-any-mt))
     ,@body))

(defun relevant-mt-is-one-of-the-listed (mt)
  "MT is one of *RELEVANT-MTS*."
  (and (member mt *relevant-mts* :test #'equal) t))

(defmacro with-mt-list (mt-list &body body)
  "[Cyc] Each mt in the list MT-LIST is relevant within BODY (no genl mts)."
  `(let ((*relevant-mts* ,mt-list)
         (*relevant-mt-function* #'relevant-mt-is-one-of-the-listed))
     ,@body))

(defmacro map-mts ((var) &body body)
  "[Cyc] Iterate over all microtheories, binding VAR to an mt and executing BODY."
  `(dolist (,var (with-every-mt-relevant (all-instances #$Microtheory)))
     ,@body))

(defun reviewer (fort &optional (mt #$BookkeepingMt))
  "[Cyc] Identify the cyclist who reviewed FORT."
  (and (eq mt #$BookkeepingMt) ; [Clyc] as CREATOR
       (bookkeeping-fpred-value #$myReviewer fort mt)))

;;; The guardian: a thread that calls each request's checker every
;;; *GUARDIAN-TIMESLICE* seconds and, the first time one returns NIL, calls
;;; its notification function and drops it. The API functions were
;;; registered (guardian.lisp) and had no bodies.

(defvar *guardian-lock* (bt:make-recursive-lock "guardian"))
(defvar *guardian-request-counter* 0)

(defun schedule-guardian-request (checker-fn parameter notification-fn &optional process interrupt-p)
  "[Cyc] Schedule a guardian request. (funcall checker-fn parameter) will be called
until it returns NIL. In this case, the requesting process is notified, either via FUNCALL or
INTERRUPT-PROCESS-WITH-ARGS and passed the parameter one last time; the INTERRUPT-P flag
decides which one it is; FUNCALL is default.
@return the ticket for the guardian request"
  (bt:with-recursive-lock-held (*guardian-lock*)
    (let ((request (make-guardian-request :id (incf *guardian-request-counter*)
                                          :checker-fn checker-fn
                                          :parameter parameter
                                          :notification-fn notification-fn
                                          :interrupt-p interrupt-p
                                          :process (or process (bt:current-thread)))))
      (push request *guarding-requests*)
      (guardian-request-id request))))

(defun guardian-request-id-p (request-id)
  "[Cyc] Return T iff REQUEST-ID is a valid guardian request id."
  (and (integerp request-id) (plusp request-id)))

(defun cancel-guardian-request (request-id)
  "[Cyc] Cancel a guardian request, using the ticket provided earlier."
  (bt:with-recursive-lock-held (*guardian-lock*)
    (let ((request (find request-id *guarding-requests* :key #'guardian-request-id)))
      (when request
        (setf *guarding-requests* (remove request *guarding-requests*)))
      ;; [Clyc] 2026-12-31 (apisweep1): the server gives the ticket back
      request-id)))

(defun active-guardian-requests ()
  "[Cyc] Return a list of active guardian requests."
  (bt:with-recursive-lock-held (*guardian-lock*)
    (copy-list *guarding-requests*)))

(defun check-guardian-request (request)
  "Call REQUEST's checker; when it returns NIL notify and drop the request. A
checker that signals an error is dropped without notification."
  (let ((parameter (guardian-request-parameter request)))
    (multiple-value-bind (still-guarding? problem)
        (ignore-errors (values (funcall (guardian-request-checker-fn request) parameter) nil))
      (cond (problem
             (cancel-guardian-request (guardian-request-id request)))
            ((not still-guarding?)
             (cancel-guardian-request (guardian-request-id request))
             (let ((notification-fn (guardian-request-notification-fn request))
                   (process (guardian-request-process request)))
               (ignore-errors
                (if (and (guardian-request-interrupt-p request)
                         process
                         (bt:thread-alive-p process))
                    (bt:interrupt-thread process (lambda () (funcall notification-fn parameter)))
                    (funcall notification-fn parameter)))))))))

(defun guardian-handler ()
  (loop while (eq *guardian-process* (bt:current-thread))
        do (dolist (request (active-guardian-requests))
             (check-guardian-request request))
           (sleep *guardian-timeslice*)))

(defun current-guardian-process ()
  *guardian-process*)

(defun start-guardian ()
  "[Cyc] Start the guardian process."
  (bt:with-recursive-lock-held (*guardian-lock*)
    (unless (and *guardian-process* (bt:thread-alive-p *guardian-process*))
      (setf *guardian-process*
            (bt:make-thread (lambda ()
                              ;; wait until the variable names this thread
                              (loop until *guardian-process* do (sleep 0.01))
                              (guardian-handler))
                            :name "Guardian")))
    *guardian-process*))

(defun stop-guardian ()
  "[Cyc] Stop the guardian process. It ends within one timeslice."
  (bt:with-recursive-lock-held (*guardian-lock*)
    (setf *guardian-process* nil)))

(defun ensure-guardian-running ()
  "[Cyc] Start the guardian process unless it is running."
  (start-guardian))

(defun initialize-guardian ()
  "[Cyc] Forget all requests and start the guardian."
  (bt:with-recursive-lock-held (*guardian-lock*)
    (setf *guarding-requests* nil))
  (start-guardian))

;;; Renaming the variables of a rule

(defun cyc-rename-variables (sentence rename-variable-list &optional mt)
  "[Cyc] Rename the variables in SENTENCE by resetting the EL variable names of SENTENCE assertion,
if it is provably possible to do so without changing the logical intent of SENTENCE.
@return booleanp; T if the operation succeeded, NIL if there was an error.
RENAME-VARIABLE-LIST is a list of (OLD . NEW) pairs of EL variables. [Clyc] Nothing is
done when two variables would get the same name. The change is not written to the journal."
  (let ((assertion (ignore-errors (find-assertion-cycl sentence (or mt *mt*)))))
    (when (and (assertion-p assertion) (listp rename-variable-list)
               ;; [Clyc] 2027-01-01: a pair that is not (OLD . NEW) of
               ;; names, such as (?Z ?W), gives NIL and not a Lisp error
               (every (lambda (pair)
                        (and (consp pair)
                             (typep (car pair) '(or string symbol))
                             (typep (cdr pair) '(and (or string symbol) (not null)))))
                      rename-variable-list))
      (flet ((bare (name)
               (string-upcase (string-left-trim "?" (string name)))))
        (let* ((old-names (assertion-variable-names assertion))
               (new-names (mapcar (lambda (name)
                                    (let ((pair (assoc (bare name) rename-variable-list
                                                       :key #'bare :test #'string=)))
                                      (if pair
                                          (if (and (plusp (length name)) (char= #\? (char name 0)))
                                              (format nil "?~a" (bare (cdr pair)))
                                              (bare (cdr pair)))
                                          name)))
                                  old-names)))
          (when (and old-names
                     (every #'stringp old-names)
                     (= (length new-names)
                        (length (remove-duplicates new-names :test #'string=))))
            (reset-assertion-variable-names assertion new-names)
            t))))))

;;; GAFs about a term by the kind of their predicate

(defmacro do-gafs-wrt-pred-type ((assertion-var term pred-type &key mt truth done) &body body)
  "[Cyc] iterate over every gaf assertion mentioning TERM and having as a predicate some instance of PRED-TYPE"
  (alexandria:with-gensyms (visit term-var type-var mt-var truth-var argnum pred seen)
    `(let ((,term-var ,term) (,type-var ,pred-type) (,mt-var ,mt) (,truth-var ,truth)
           (,seen (make-hash-table :test #'eq)))
       (block nil
         (flet ((,visit (,assertion-var) ,@body))
           (dolist (,argnum (ignore-errors (key-gaf-arg-index ,term-var)))
             (dolist (,pred (key-gaf-arg-index ,term-var ,argnum))
               (when (and (fort-p ,pred)
                          (with-every-mt-relevant (isa? ,pred ,type-var)))
                 (dolist (,assertion-var (gather-gaf-arg-index ,term-var ,argnum ,pred))
                   ,@(when done `((when ,done (return nil))))
                   (when (and (not (gethash ,assertion-var ,seen))
                              (or (null ,mt-var) (equal ,mt-var (assertion-mt ,assertion-var)))
                              (or (null ,truth-var) (eq ,truth-var (assertion-truth ,assertion-var))))
                     (setf (gethash ,assertion-var ,seen) t)
                     (,visit ,assertion-var)))))))))))

;;; Status displays and a client for another image's API

(defun display-api-task-processors ()
  "[Cyc] Displays the API task processors. [Clyc] Requests are evaluated one at a
time under *API-REQUEST-LOCK*, so there is no pool to show; this prints the
servers that are listening."
  (maphash (lambda (port socket)
             (declare (ignore socket))
             (format t "~&TCP server on port ~d~%" port))
           *port-to-server-socket-process-map*)
  nil)

(defun show-api-task-processors ()
  "[Cyc] Provides a convenient alias for DISPLAY-API-TASK-PROCESSORS."
  (display-api-task-processors))

(defun show-java-api-service-leases ()
  "[Cyc] Displays the current java api leases."
  (dolist (key (ignore-errors (dictionary-keys *java-api-leases*)))
    (format t "~&lease ~a: ~a~%" key (gethash key *java-api-leases*)))
  nil)

(defun show-java-api-sockets ()
  "[Cyc] Displays the java api sockets."
  (dolist (key (ignore-errors (dictionary-keys *java-api-sockets*)))
    (format t "~&socket ~a~%" key))
  nil)

(defun cyc-api-remote-eval (api-request machine port)
  "[Cyc] Evaluate API-REQUEST on MACHINE using the CYC-API server at TCP PORT.
[Clyc] PORT is the text port of that image (its base port plus 1). The form is
sent as one line and the value read back from the answer line; an answer that
starts with 500 is signalled as an error."
  (let ((connection (usocket:socket-connect machine port :element-type 'character)))
    (unwind-protect
         (let ((stream (usocket:socket-stream connection))
               (*package* (find-package :clyc)))
           (let ((*print-pretty* nil) (*print-length* nil) (*print-level* nil))
             (prin1 api-request stream))
           (terpri stream)
           (force-output stream)
           (let* ((line (read-line stream))
                  (space (position #\Space line))
                  (code (subseq line 0 (or space (length line))))
                  (rest (if space (subseq line (1+ space)) "")))
             (if (string= code "200")
                 (let ((*read-eval* nil))
                   (values (read-from-string rest nil nil)))
                 (error "Remote API error from ~a:~d: ~a" machine port rest))))
      (ignore-errors (usocket:socket-close connection)))))

;;; More names of the API tables that had no definition. The OpenCyc 4.0
;;; server has these (most of the other undefined names are undefined there
;;; too), and tools/tests/forms-test.sh api4 compares the values.

;; BOOLEAN, also in the tables, is a type name of Common Lisp and cannot be
;; given a function definition.

(defmacro bq-list (&rest items) `(list ,@items))
(defmacro bq-list* (&rest items) `(list* ,@items))
(defmacro bq-append (&rest lists) `(append ,@lists))
(defmacro bq-nconc (&rest lists) `(nconc ,@lists))
(defmacro bq-vector-append (&rest lists) `(coerce (append ,@lists) 'vector))

(defmacro cdestructuring-bind (pattern datum &body body)
  `(destructuring-bind ,pattern ,datum ,@body))

(defmacro cwith-output-to-string ((stream-var result-var) &body body)
  "Run BODY with STREAM-VAR a string stream, then set RESULT-VAR to what was written."
  `(let ((,stream-var (make-string-output-stream)))
     ,@body
     (setf ,result-var (get-output-stream-string ,stream-var))))

(defun disassemble-integer-to-fixnums (integer)
  "The sign of INTEGER (1, or -1 when negative) and then the bytes of its
absolute value, lowest first."
  (cons (if (minusp integer) -1 1)
        (loop with rest = (abs integer)
              while (plusp rest)
              collect (logand rest 255)
              do (setf rest (ash rest -8)))))

(defun api-dynamic-variable-p (object)
  "NIL: the API here keeps no table of variables a request may bind, and the server answers NIL as well."
  (declare (ignore object))
  nil)

(defun api-lexical-variable-p (object)
  (declare (ignore object))
  nil)

(defun eval-in-api-predefined-fn? (object)
  "Is OBJECT the name of a function the API tables list?"
  (and (symbolp object)
       (gethash object *api-predefined-function-table*)
       t))

(defun eval-in-api-user-fn? (object)
  "NIL: there are no functions defined through the API."
  (declare (ignore object))
  nil)

(defun phrase-for-mt (mt)
  "The name of the microtheory MT as words, without a final Mt:
#$UniverseDataMt is \"Universe Data\", #$BaseKB \"Base KB\"."
  (if (not (constant-p mt))
      (generate-phrase mt)
      (let* ((name (constant-name mt))
             (name (if (and (> (length name) 2)
                            (string= "Mt" name :start2 (- (length name) 2)))
                       (subseq name 0 (- (length name) 2))
                       name)))
        (with-output-to-string (out)
          (loop for index from 0 below (length name)
                for char = (char name index)
                do (when (and (plusp index)
                              (upper-case-p char)
                              (lower-case-p (char name (1- index))))
                     (write-char #\Space out))
                   (write-char char out))))))

(defun constant-via-star-completion (string &optional case-sensitive?)
  (declare (ignorable case-sensitive?)) ; [Clyc] 2026-12-30: the server takes it; no effect seen
  "The constants whose name starts with what STRING has before a final *; with
no * the constant of that name. Case counts."
  (let ((star (position #\* string)))
    ;; [Clyc] 2026-12-29 (forms test apistr): with no * the server also
    ;; completes the name ("Poodle" gives #$Poodle and its three varieties);
    ;; for some strings it gives many more ("Dog": 710, where 37 names begin
    ;; so), which is not reproduced.
    ;; [Clyc] 2026-12-30: it is reproduced now. With no * the server takes
    ;; the last character off as if it were one and completes what is left:
    ;; "Dog" gives the 710 names that begin with "Do", "Dog-" the 37 that
    ;; begin with "Dog", "PlanetM" the 26 that begin with "Planet", "Fn" the
    ;; 4,564 that begin with "F", and "" every constant.
    (cond ((null star)
           (let ((prefix (if (plusp (length string))
                             (subseq string 0 (1- (length string)))
                             "")))
             (if (plusp (length prefix))
                 (constant-complete prefix t)
                 (ignore-errors (all-constants-by-name)))))
          ((and (= star (1- (length string))) (plusp star))
           (constant-complete (subseq string 0 star) t))
          (t nil))))

(defvar *denots-of-string-cache* nil
  "(COUNT NEXT-ID TABLE): for each lower-case string the terms it is a
#$prettyString-Canonical or #$prettyString of, each with those predicates.")

(defun clyc-denots-key (string)
  "STRING as the server's index of names has it (worked out from its answers,
2026-12-27): in small letters, full stops removed, a comma a word of its
own, an apostrophe the start of a new word, a hyphen before a letter or
alone a space, and one space between words. So \"U.S.\" is \"us\", \"hot-dog\" is
\"hot dog\" and \"County,Oregon\" is \"county , oregon\"."
  (let ((out (make-string-output-stream))
        (length (length string)))
    (dotimes (i length)
      (let ((c (char-downcase (char string i)))
            (next (and (< (1+ i) length) (char string (1+ i))))
            (previous (and (plusp i) (char string (1- i)))))
        (cond ((char= c #\.))
              ((char= c #\,) (write-string " , " out))
              ((char= c #\') (write-string " '" out))
              ((char= c #\-)
               (if (or (and next (alpha-char-p next))
                       (and (or (null previous) (char= previous #\Space))
                            (or (null next) (char= next #\Space))))
                   (write-char #\Space out)
                   (write-char c out)))
              (t (write-char c out)))))
    (let ((words nil) (start 0) (text (get-output-stream-string out)))
      (loop for position = (position #\Space text :start start)
            do (when (< start (or position (length text)))
                 (push (subseq text start position) words))
            while position
            do (setf start (1+ position)))
      (format nil "~{~a~^ ~}" (nreverse words)))))

(defun denots-of-string-table ()
  (let ((count (assertion-count))
        (next-id (id-index-next-id *assertion-from-id*)))
    (unless (and *denots-of-string-cache*
                 (eql count (first *denots-of-string-cache*))
                 (eql next-id (second *denots-of-string-cache*)))
      (let ((table (make-hash-table :test #'equal :size 400000)))
        (with-every-mt-relevant
          (dolist (pred (list #$prettyString-Canonical #$prettyString))
            (dolist (assertion (gather-predicate-extent-index pred))
              (when (and (gaf-assertion? assertion)
                         (eq :true (assertion-truth assertion)))
                (let ((string (gaf-arg2 assertion)))
                  (when (stringp string)
                    ;; a stored "the Lamborghini" is found by "Lamborghini"
                    ;; as well, as on the server (2026-12-27)
                    (dolist (key (let ((key (clyc-denots-key string)))
                                   (if (and (> (length key) 4) (string= "the " key :end2 4)
                                            (string/= "the the" key))
                                       (list key (subseq key 4))
                                       (list key))))
                      (let ((entry (assoc (gaf-arg1 assertion) (gethash key table))))
                        (if entry
                            (pushnew pred (cdr entry))
                            (push (list (gaf-arg1 assertion) pred) (gethash key table)))))))))))
        (setf *denots-of-string-cache* (list count next-id table))))
    (third *denots-of-string-cache*)))

(defun denots-of-string (string &rest ignore)
  "The terms STRING is a name of in English, by #$prettyString-Canonical and
#$prettyString, whatever its case and with the spaces at its ends removed;
second value, for each term the predicates that give it. The strings of the
KB are not indexed, so the first call reads all 514,000 such assertions
(about a second) and later calls use that table until the KB changes."
  (declare (ignore ignore))
  (unless (stringp string) (error "~s is not of type: STRING." string))
  (let ((key (and (stringp string) (clyc-denots-key string))))
    (if (or (null key) (string= key ""))
        (values nil nil)
        (let ((entries (reverse (gethash key (denots-of-string-table)))))
          (values (mapcar #'first entries)
                  (mapcar (lambda (entry)
                            (remove-if-not (lambda (pred) (member pred (rest entry)))
                                           (list #$prettyString-Canonical #$prettyString)))
                          entries))))))

;;; [Clyc] NEW 2026-12-27, from the server's answers (forms tests `denots`
;;; and `dmap`, notes/modules.md "English: from a string to terms"). The
;;; OpenCyc KB has no lexicon, so on the server too these come down to the
;;; two string predicates.
(defun all-denots-of-string (string &rest ignore)
  (declare (ignore ignore))
  (unless (stringp string) (error "~s is not of type: STRING." string))
  (denots-of-string string))

(defun denots-of-name-string (string &rest ignore)
  (declare (ignore ignore))
  (unless (stringp string) (error "~s is not of type: STRING." string))
  (denots-of-string string))

(defun clyc-pretty-string-assertions (term predicate)
  "The true string assertions of PREDICATE about TERM, oldest first."
  (and (fort-p term)
       (sort (remove-if-not (lambda (assertion) (stringp (gaf-arg2 assertion)))
                            (with-every-mt-relevant
                              (ignore-errors (gather-gaf-arg-index term 1 predicate))))
             #'< :key #'assertion-id)))

(defun get-pretty-string-canonical (term &rest ignore)
  "TERM's #$prettyString-Canonical, the one asserted last of several; NIL if
it has none."
  (declare (ignore ignore))
  (let ((assertions (clyc-pretty-string-assertions term #$prettyString-Canonical)))
    (and assertions (gaf-arg2 (car (last assertions))))))

(defun get-all-pretty-strings (term &rest ignore)
  "TERM's #$prettyString strings (not the canonical one), oldest first."
  (declare (ignore ignore))
  (remove-duplicates (mapcar #'gaf-arg2 (clyc-pretty-string-assertions term #$prettyString))
                     :test #'string= :from-end t))

(defun clyc-denotation-tokens (string)
  "STRING cut at each space, after the punctuation the server takes for a
break has been made a space; two breaks together leave an empty token."
  (let ((text (substitute-if #\Space (lambda (c) (find c ",;:!?.()\"/")) string))
        (tokens nil) (start 0))
    (loop for position = (position-if (lambda (c) (find c '(#\Space #\Tab #\Newline))) text :start start)
          do (push (subseq text start position) tokens)
          while position
          do (setf start (1+ position)))
    (nreverse tokens)))

(defun clyc-token-number (token)
  "The number TOKEN writes, or NIL: an integer, or digits, d or e, and digits
(\"4d9\" is 4.0e9 on the server)."
  (and (plusp (length token))
       (let* ((digits (if (and (> (length token) 1) (char= (char token 0) #\-)) (subseq token 1) token))
              (marker (position-if (lambda (c) (find c "dDeE")) digits)))
         (cond ((every #'digit-char-p digits) (parse-integer token))
               ((and marker (plusp marker) (< (1+ marker) (length digits))
                     (every #'digit-char-p (subseq digits 0 marker))
                     (every #'digit-char-p (subseq digits (1+ marker))))
                (* (if (char= (char token 0) #\-) -1 1)
                   (float (* (parse-integer digits :end marker)
                             (expt 10 (parse-integer digits :start (1+ marker))))
                          1d0)))
               (t nil)))))

(defun denotation-mapper (string &rest ignore)
  "For the words of STRING, the terms they name: a list of (WORDS . TERM),
where WORDS is the longest run of words from each place that names
anything; a number that names nothing else names itself, and a word with an
apostrophe names nothing. Second value: the words that name nothing,
each in a list."
  (declare (ignore ignore))
  (let* ((tokens (coerce (clyc-denotation-tokens string) 'vector))
         (count (length tokens))
         (pairs nil) (unknown nil) (i 0))
    (loop while (< i count)
          do (let ((found nil))
               (loop for end from count above i
                     until found
                     do (let ((slice (coerce (subseq tokens i end) 'list)))
                          (unless (some (lambda (token) (or (string= token "") (find #\' token))) slice)
                            (let* ((phrase (format nil "~{~a~^ ~}" slice))
                                   (terms (or (denots-of-string phrase)
                                              (let ((number (and (= end (1+ i)) (clyc-token-number phrase))))
                                                (and number (list number))))))
                              (when terms
                                (dolist (term (reverse terms))
                                  (pushnew (cons phrase term) pairs :test #'equal))
                                (setf found end))))))
               (cond (found (setf i found))
                     (t (pushnew (list (aref tokens i)) unknown :test #'equal)
                        (incf i)))))
    (values (nreverse pairs) (nreverse unknown))))

(defmacro within-assert (&body body)
  `(let ((*within-assert* t))
     ,@body))

(defmacro with-mt-function (function &body body)
  "FUNCTION, a function or its name, decides which microtheories are relevant within BODY."
  (alexandria:with-gensyms (fn)
    `(let* ((,fn ,function)
            (*relevant-mt-function* (if (symbolp ,fn) (symbol-function ,fn) ,fn)))
       ,@body)))

(defmacro without-wff-semantics (&body body)
  "BODY with the semantic part of the well-formedness check off."
  `(let ((*check-wff-semantics?* nil))
     ,@body))

(defmacro in-mt (mt)
  "Make MT the microtheory in force from here on. Returns NIL."
  `(progn (setf *mt* ,mt) nil))

;; [Clyc] 2027-01-01, rewritten from the server's answers: the parts are the
;; words and the spaces between them, each (TEXT OBJECT NIL OPEN CLOSE
;; OFFSET). For a term of the KB the first word has the opening tag of a
;; link in the form of the Cyc browser, cg?CB-CF&ID (the constant's internal
;; id; minus the id for a function term), and the last word the closing
;; tag; a variable is in <i>. Clyc's browser answers that link
;; (kb-browser.lisp). The list was (STRING ((STRING OBJECT NIL NIL NIL 0))
;; NIL NIL) before. A sentence gives NIL on the server; here its English as
;; one part.
(defun clyc-phrase-link-tag (object)
  (cond ((constant-p object)
         (format nil "<a href=\"cg?CB-CF&~d\" target=\"_self\">" (constant-internal-id object)))
        ((nart-p object)
         (format nil "<a href=\"cg?CB-CF&-~d\" target=\"_self\">" (nart-id object)))))

(defun generate-phrase-for-java (object)
  "English for OBJECT as a Java client expects it: the string, then its
words and spaces, each (TEXT OBJECT NIL OPEN-TAG CLOSE-TAG OFFSET)."
  (let* ((phrase (generate-phrase object))
         (term (cond ((fort-p object) object)
                     ((and (consp object) (fort-p (car object)))
                      (ignore-errors (find-nart object)))))
         (open (cond (term (clyc-phrase-link-tag term))
                     ((and (symbolp object) object (not (keywordp object))
                           (plusp (length (symbol-name object)))
                           (char= (char (symbol-name object) 0) #\?))
                      "<i>")))
         (close (cond ((null open) nil) (term "</a>") (t "</i>"))))
    (if (and (consp object) (null term))
        (list phrase (list (list phrase object nil nil nil 0)))
        (let ((parts nil) (start 0) (n (length phrase)) (shown (or term object)))
          (loop while (< start n)
                do (let* ((space? (char= (char phrase start) #\Space))
                          (end (or (if space?
                                       (position #\Space phrase :start start :test #'char/=)
                                       (position #\Space phrase :start start))
                                   n)))
                     (push (list (subseq phrase start end) shown nil nil nil start) parts)
                     (setf start end)))
          (setf parts (nreverse parts))
          (when (and parts open)
            (setf (fourth (first parts)) open
                  (fifth (car (last parts))) close))
          (list phrase parts)))))

(defun cycl-term-to-nl (v-term &rest options)
  "A list of one (V-TERM PHRASE-AND-PARTS), the second as GENERATE-PHRASE-FOR-JAVA gives it."
  (declare (ignore options))
  (when (null v-term) (error "Got invalid type for object: NIL."))
  (list (list v-term (generate-phrase-for-java v-term))))

(defun cycl-terms-to-nl (terms &rest options)
  "For each of TERMS the list (TERM PHRASE-AND-PARTS)."
  (declare (ignore options))
  (unless (listp terms) (error "~s is not of type: LIST." terms))
  (mapcar (lambda (v-term) (list v-term (generate-phrase-for-java v-term))) terms))

(defun generate-disambiguation-phrases-for-java (terms &rest options)
  "For each of TERMS its phrase and parts, as GENERATE-PHRASE-FOR-JAVA gives them."
  (declare (ignore options))
  (unless (listp terms) (error "~s is not of type: LIST." terms))
  (mapcar #'generate-phrase-for-java terms))

;;; [Clyc] NEW, from the server's answers (api5 and api6 forms): three of the
;;; API names that had no definition.

(defun all-relation-constraint-sentences (relation &optional mt)
  "The sentences that state RELATION's arity and argument types: (#$arity R n),
then (#$argIsa R i C) and (#$argGenl R i C) for each place; for a relation
with no fixed arity (#$arityMin R n) and (#$argsIsa R C). NIL for a term that
is not a relation."
  (when (and (fort-p relation) (ignore-errors (relation-p relation)))
    (let ((arity (ignore-errors (arity relation)))
          (sentences nil))
      (cond ((integerp arity)
             (push (list #$arity relation arity) sentences)
             (loop for i from 1 to arity
                   ;; a place with no constraint in view is given as #$Thing
                   do (dolist (col (or (ignore-errors (argn-isa relation i mt)) (list #$Thing)))
                        (push (list #$argIsa relation i col) sentences))
                      (dolist (col (ignore-errors (argn-genl relation i mt)))
                        (push (list #$argGenl relation i col) sentences))))
            (t
             (let ((min (ignore-errors (arity-min relation)))
                   (max (ignore-errors (arity-max relation))))
               (when (integerp min) (push (list #$arityMin relation min) sentences))
               (when (integerp max) (push (list #$arityMax relation max) sentences))
               (dolist (col (ignore-errors (pred-values-in-relevant-mts relation #$argsIsa mt)))
                 (push (list #$argsIsa relation col) sentences))
               (dolist (col (ignore-errors (pred-values-in-relevant-mts relation #$argsGenl mt)))
                 (push (list #$argsGenl relation col) sentences)))))
      (nreverse sentences))))

(defun pph-precision-p (object)
  "Whether OBJECT is a paraphrase precision: NIL or T."
  (and (member object '(nil t)) t))

(defmacro progress-cdotimes ((var count &optional message) &body body)
  "CDOTIMES with a progress message, which is not shown here."
  (declare (ignore message))
  `(dotimes (,var ,count) ,@body))

;;; [Clyc] NEW: what the OpenCyc Java client's CycLFormat, NLFormat,
;;; CycFormulaSentence and DefaultCycObject classes call. Behaviour taken from
;;; the 4.0 server's answers (notes/tests.md, java-unit2-test.sh).

(defun cyclify-string (string)
  "[Cyc] STRING with #$ put before each word that names a constant. Words
inside a quoted string, variables, keywords and words that already have #$
are left as they are."
  (with-output-to-string (out)
    (let ((n (length string)) (i 0))
      (loop while (< i n)
            do (let ((char (char string i)))
                 (cond ((char= char #\")
                        ;; a quoted string is copied whole
                        (let ((end (loop for j from (1+ i) below n
                                         do (cond ((char= (char string j) #\\) (incf j))
                                                  ((char= (char string j) #\") (return (1+ j))))
                                         finally (return n))))
                          (write-string string out :start i :end (min end n))
                          (setf i (min end n))))
                       ((or (valid-constant-name-char-p char) (find char "#$?:"))
                        (let* ((end (or (position-if-not (lambda (c) (or (valid-constant-name-char-p c)
                                                                         (find c "#$?:")))
                                                         string :start i)
                                        n))
                               (word (subseq string i end)))
                          (when (and (not (find (char word 0) "#$?:"))
                                     (every #'valid-constant-name-char-p word)
                                     (find-constant word))
                            (write-string "#$" out))
                          (write-string word out)
                          (setf i end)))
                       (t (write-char char out) (incf i))))))))

(defun clyc-pretty-atom-string (object show-hash-dollar?)
  (let ((string (let ((*print-pretty* nil)) (prin1-to-string object))))
    (if (or show-hash-dollar? (stringp object))
        string
        (string-substitute "" "#$" string))))

(defun clyc-pretty-format (object show-hash-dollar? newlines? depth out)
  (when (nart-p object) (setf object (nart-el-formula object)))
  (if (and (consp object) (listp (cdr object)) (null (cdr (last object))))
      (progn
        (write-char #\( out)
        (clyc-pretty-format (first object) show-hash-dollar? newlines? (1+ depth) out)
        (dolist (element (rest object))
          (when (nart-p element) (setf element (nart-el-formula element)))
          (if (and newlines? (consp element))
              (format out " ~%~v@{ ~}" (* 2 (1+ depth)) nil)
              (write-char #\Space out))
          (clyc-pretty-format element show-hash-dollar? newlines? (1+ depth) out))
        (write-char #\) out))
      (write-string (clyc-pretty-atom-string object show-hash-dollar?) out)))

(defun get-pretty-formatted-string (object &optional (show-hash-dollar? t) newlines?)
  "[Cyc] OBJECT printed as CycL: with or without #$ before constants, and,
with NEWLINES?, each nested list on a line of its own, two spaces deeper."
  (with-output-to-string (out)
    (clyc-pretty-format object show-hash-dollar? newlines? 0 out)))

(defun opencyc-explanation-of-why-not-wff-assert (sentence &optional (mt *mt*))
  "[Cyc] A string that says why SENTENCE may not be asserted in MT, or NIL
when it may."
  (let ((explanation (explanation-of-why-not-wff-assert sentence mt)))
    (and (stringp explanation) (plusp (length explanation)) explanation)))

(defun generate-disambiguation-phrases (objects &optional (force :default) nl-preds
                                                  language-mt domain-mt mode)
  "[Cyc] A list of (OBJECT . PHRASE), one for each of OBJECTS. On the server
objects whose phrases would be the same get different ones; here each gets
its ordinary phrase."
  (mapcar (lambda (object)
            (cons object
                  (or (ignore-errors (generate-text-w/sentential-force object force nl-preds
                                                                       language-mt domain-mt mode))
                      (clyc-pretty-atom-string object nil))))
          objects))

(defun el-expand-all (relation mt)
  "[Cyc] RELATION with every use of a relation that has an #$expansion replaced
by it, at any depth: (#$lessThan 1 2) becomes (#$greaterThan 2 1). Nothing is
evaluated."
  (declare (ignorable mt))
  (labels ((expand (x depth)
             (cond ((not (consp x)) x)
                   ((> depth 20) x)
                   ;; any relation with an #$expansion, #$implies and
                   ;; #$disjointWith too, not only the #$ELRelation ones
                   (t (let ((expansion (and (el-formula-p x)
                                            (el-relation-expansion (formula-arg0 x)))))
                        (if expansion
                            (expand (el-expand-relation-expression x expansion) (1+ depth))
                            (let ((result nil) (rest x))
                              (loop while (consp rest)
                                    do (push (expand (pop rest) depth) result))
                              (nreconc result rest))))))))
    (expand relation 0)))

(defun opencyc-explanation-of-why-not-wff (sentence &optional (mt *mt*))
  "[Cyc] A string that says why SENTENCE is not well formed in MT, or NIL."
  (let ((explanation (explanation-of-why-not-wff-int sentence mt :nl nil :default nil)))
    (and (stringp explanation) (plusp (length explanation)) explanation)))

(defun pph-optimized-names-for-variables (sentence &optional language-mt domain-mt mode)
  "[Cyc] A list with one entry for each variable of SENTENCE, the variable
first. The 4.0 server gives no name after it, and neither does this."
  (declare (ignore language-mt domain-mt mode)) ; [Clyc] 2026-12-30: the server takes three more (self-check arity); ASSUMPTION about what they are
  (let ((variables nil))
    (labels ((walk (x)
               (cond ((el-var? x) (pushnew x variables))
                     ((consp x) (walk (car x)) (walk (cdr x))))))
      (walk sentence))
    (mapcar #'list (nreverse variables))))

(defun generate-disambiguation-phrases-and-types (objects)
  "[Cyc] For each of OBJECTS a list of the object, a phrase for it, the kind of
thing it is and a phrase for the kind, the last after a dot."
  (mapcar (lambda (object)
            (let ((type (cond ((numberp object) #$Number-General)
                              ((stringp object) #$CharacterString)
                              ((not (fort-p object)) nil)
                              ((ignore-errors (predicate? object)) #$Predicate)
                              ((ignore-errors (mt? object)) #$Microtheory)
                              ((ignore-errors (collection? object)) #$Collection))))
              (list* object
                     (cdr (first (generate-disambiguation-phrases (list object))))
                     type
                     (cond ((null type) "NIL")
                           ((eq type #$Collection) "type of thing")
                           ((eq type #$Microtheory) "context")
                           ((eq type #$CharacterString) "character sequence")
                           (t (or (ignore-errors (generate-phrase type)) "NIL"))))))
          objects))

(defun image-requires-authentication? ()
  "[Cyc] Whether a cyclist must give a password. Never, here."
  nil)

(defun the-cyclist-is-guest? ()
  "[Cyc] Whether no cyclist, or #$Guest, is the current one."
  (let ((cyclist (ignore-errors (the-cyclist))))
    (and (or (null cyclist) (eq cyclist (find-constant "Guest"))) t)))

(defun url-safe-base64-bytes (string)
  "The bytes that URL-SAFE-BASE64 wrote as STRING."
  (let ((alphabet "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_")
        (bytes (make-array (floor (* 3 (length string)) 4) :element-type '(unsigned-byte 8)))
        (accumulator 0) (bits 0) (count 0))
    (loop for char across string
          do (setf accumulator (logior (ash accumulator 6)
                                       (or (position char alphabet)
                                           (error "~s is not a compact external id" string))))
             (incf bits 6)
             (when (>= bits 8)
               (decf bits 8)
               (setf (aref bytes count) (ldb (byte 8 bits) accumulator))
               (incf count)))
    (subseq bytes 0 count)))

(defun find-cycl-object-by-compact-hl-external-id-string (string)
  "[Cyc] The object whose COMPACT-HL-EXTERNAL-ID-STRING is STRING, or NIL."
  ;; [Clyc] 2026-12-31 (apiport test apisweep1): as the server answers (an error
  ;; for what is no string and for a string that is no id)
  (unless (stringp string) (error "~s is not of type: STRING." string))
  (unless (compact-hl-external-id-string? string)
    (error "Invalid hl external id, '~a', for a cycl term." string))
  (ignore-errors
   ;; a function term comes back as its formula, as on the server
   (flexi-streams:with-input-from-sequence (stream (url-safe-base64-bytes string))
     (cfasl-input stream))))

;; [Clyc] NEW (the server has them; forms test sampid). The same bytes as the
;; compact string, written in hexadecimal.
(defun hl-external-id-string (object)
  "[Cyc] The externalized CFASL encoding of OBJECT as a string of hexadecimal digits."
  (let ((bytes (flexi-streams:with-output-to-sequence (stream)
                 (let ((*terse-guid-serialization-enabled?* t))
                   (cfasl-output-externalized object stream)))))
    (with-output-to-string (out)
      (map nil (lambda (byte) (format out "~:@(~2,'0x~)" byte)) bytes))))

(defun find-object-by-hl-external-id-string (string)
  "[Cyc] The object whose HL-EXTERNAL-ID-STRING is STRING, or NIL."
  (ignore-errors
   (when (and (stringp string) (evenp (length string)))
     (let* ((bytes (make-array (floor (length string) 2) :element-type '(unsigned-byte 8)))
            (object (progn
                      (dotimes (i (length bytes))
                        (setf (aref bytes i) (parse-integer string :start (* 2 i) :end (+ 2 (* 2 i)) :radix 16)))
                      (flexi-streams:with-input-from-sequence (stream bytes)
                        (cfasl-input stream)))))
       ;; a stored function term comes back as the term, as on the server
       (if (consp object)
           (or (ignore-errors (find-nart object)) object)
           object)))))

(defun skolem-nart? (object)
  "[Cyc] Return T iff OBJECT is a NART whose function is a skolem function."
  (and (nart-p object)
       (skolem-function-p (nat-functor object))
       t))

(defun hl-to-el (object)
  "[Cyc] OBJECT with every stored function term in it written out as its EL formula."
  (cond ((nart-p object) (nart-el-formula object))
        ((consp object) (cons (hl-to-el (car object)) (hl-to-el (cdr object))))
        (t object)))

(toplevel
  (register-cyc-api-function 'all-relation-constraint-sentences '(relation &optional mt)
                             "The sentences that state RELATION's arity and argument types."
                             nil '((list listp)))
  (dolist (name '(cyclify-string get-pretty-formatted-string opencyc-explanation-of-why-not-wff-assert
                  generate-disambiguation-phrases find-cycl-object-by-compact-hl-external-id-string
                  el-expand-all opencyc-explanation-of-why-not-wff pph-optimized-names-for-variables
                  generate-disambiguation-phrases-and-types image-requires-authentication?
                  the-cyclist-is-guest? find-or-create-problem-store-by-name
                  destroy-problem-store-by-name find-problem-store-by-name))
    (register-api-predefined-function name))
  (register-cyc-api-function 'pph-precision-p '(object) "Whether OBJECT is a paraphrase precision." nil '(booleanp)))

;;; [Clyc] NEW: the EL and HL syntax predicates of the 4.0 server that had no
;;; body here (tools/tests/server-has-missing.txt). Written to the server's
;;; answers for thirty kinds of object (forms test elpreds).

(defun el-variable? (object)
  "[Cyc] Whether OBJECT is an EL variable."
  (and (el-var? object) t))

(defun clyc-el-operator-kind (object)
  "For a proper list: :sentence when its operator is a predicate, a logical
operator or a quantifier, :term when it is a function, :either when it is a
variable, NIL otherwise."
  (when (and (consp object) (null (cdr (last object))))
    (let ((operator (car object)))
      (cond ((el-var? operator) :either)
            ((not (fort-p operator)) nil)
            ((ignore-errors (function? operator)) :term)
            ((or (ignore-errors (predicate? operator))
                 (ignore-errors (logical-connective-p operator))
                 (ignore-errors (quantifier-p operator))
                 (member operator (list #$and #$or #$not #$implies #$equiv #$xor
                                        #$thereExists #$forAll #$ist)))
             :sentence)))))

(defun clyc-el-syntax-ok? (object)
  (and (ignore-errors (el-wff-syntax? object)) t))

(defun el-non-atomic-term? (object)
  "[Cyc] Whether OBJECT is a function applied to arguments, as an EL formula."
  (and (member (clyc-el-operator-kind object) '(:term :either))
       (every (lambda (arg) (or (atom arg) (clyc-el-operator-kind arg))) (cdr object))
       ;; the number of arguments is checked: (#$MeatFn #$Dog #$Cat) is none
       (or (eq (clyc-el-operator-kind object) :either)
           (and (ignore-errors (cycl-nat-p object)) t))
       t))

(defun el-non-atomic-term-askable? (object) (el-non-atomic-term? object))
(defun el-non-atomic-term-assertible? (object) (el-non-atomic-term? object))
(defun function-expression? (object) (el-non-atomic-term? object))

(defun el-reifiable-non-atomic-term? (object)
  "[Cyc] Whether OBJECT is a closed EL formula of a reifiable function."
  (and (el-non-atomic-term? object)
       (fort-p (car object))
       (ignore-errors (reifiable-functor? (car object)))
       (not (tree-find-if #'el-var? object))
       t))

(defun el-sentence? (object)
  "[Cyc] Whether OBJECT is an EL sentence by its syntax. A variable or a
keyword stands for one."
  (cond ((el-var? object) t)
        ((keywordp object) t)
        ((member (clyc-el-operator-kind object) '(:sentence :either))
         (or (eq (clyc-el-operator-kind object) :either)
             (clyc-el-syntax-ok? object)))
        (t nil)))

(defun el-sentence-askable? (object)
  "[Cyc] Whether OBJECT can be asked: an EL sentence or an assertion."
  (or (assertion-p object) (el-sentence? object)))

(defun el-sentence-assertible? (object)
  "[Cyc] Whether OBJECT can be asserted by its form and argument types."
  (cond ((assertion-p object) t)
        ((keywordp object) nil)
        ((el-var? object) t)
        ((el-sentence? object)
         (or (eq (clyc-el-operator-kind object) :either)
             (and (ignore-errors (el-wff? object)) t)))
        (t nil)))

(defun cycl-query? (object) (el-sentence-askable? object))
(defun cyc-query? (object) (el-sentence-assertible? object))
(defun clpe? (object) (el-sentence-assertible? object))

(defun el-assertion? (object)
  "[Cyc] Whether OBJECT is an assertion."
  (and (assertion-p object) t))

(defun hl-assertion-p (object)
  (and (assertion-p object) t))

(defun clyc-el-atomic-term? (object)
  (or (constant-p object) (el-var? object) (stringp object) (numberp object) (keywordp object)))

(defun el-expression? (object)
  "[Cyc] Whether OBJECT is an EL sentence or an EL term."
  (and (or (clyc-el-atomic-term? object)
           (el-non-atomic-term? object)
           (el-sentence? object))
       t))

(defun el-expression-askable? (object) (el-expression? object))

(defun el-expression-assertible? (object)
  (and (not (keywordp object))
       (not (assertion-p object))
       (or (and (clyc-el-atomic-term? object) t)
           (el-non-atomic-term? object)
           (el-sentence-assertible? object))))

(defun el-wft? (v-term &optional mt v-properties)
  "[Cyc] Whether TERM is a well-formed term or sentence, HL objects included."
  (declare (ignore v-properties))
  (cond ((or (fort-p v-term) (assertion-p v-term) (el-var? v-term)
             (stringp v-term) (numberp v-term))
         t)
        ((not (consp v-term)) nil)
        ((eq (clyc-el-operator-kind v-term) :either) t)
        ((eq (clyc-el-operator-kind v-term) :term)
         ;; the arguments' types are checked too: (#$MeatFn 12) is ill formed
         (and (el-non-atomic-term? v-term)
              ;; [Clyc] 2026-12-31 (forms test gap16): the term was put in
              ;; (#$isa TERM #$Thing), and with every microtheory in view
              ;; (#$EverythingPSC, #$InferencePSC) that sentence is refused
              ;; for (#$JuvenileFn #$Dog) on #$isa's own constraints, where
              ;; the server calls the term well formed. #$equals lays
              ;; nothing on its arguments.
              (ignore-errors (el-wff? (list #$equals v-term v-term) (or mt *mt*)))
              t))
        ((eq (clyc-el-operator-kind v-term) :sentence)
         (and (ignore-errors (el-wff? v-term (or mt *mt*))) t))
        (t nil)))

(defun el-wfe? (v-term &optional mt v-properties)
  "[Cyc] Whether TERM is a well-formed expression."
  (el-wft? v-term mt v-properties))

(defun el-wff-assertible? (sentence &optional mt v-properties)
  "[Cyc] Whether SENTENCE is well formed for asserting in MT."
  (declare (ignore v-properties))
  (cond ((assertion-p sentence) t)
        ((el-var? sentence) t)
        ((not (consp sentence)) nil)
        ((eq (clyc-el-operator-kind sentence) :either) t)
        ((eq (clyc-el-operator-kind sentence) :sentence)
         (and (clyc-el-syntax-ok? sentence)
              (null (ignore-errors (why-not-wff-assert sentence (or mt *mt*))))
              t))
        (t nil)))

(defun hl-closed-denotational-term-p (object)
  (and (fort-p object) t))

(defun hl-non-atomic-term-p (object)
  (and (nart-p object) t))

(defun hl-indexed-term-p (object)
  (and (or (fort-p object) (assertion-p object)) t))

(defun hl-expression-p (object)
  (and (or (fort-p object) (assertion-p object) (stringp object) (numberp object)) t))

(defun cyc-relation-expression? (object)
  "[Cyc] Whether OBJECT is a relation applied to arguments, as a formula or a NART."
  (or (nart-p object)
      (and (consp object)
           (null (cdr (last object)))
           (let ((operator (car object)))
             (or (el-var? operator)
                 (and (fort-p operator) (ignore-errors (relation? operator)))))
           t)))

(defun term-set? (object)
  "[Cyc] Whether OBJECT is a non-empty list of terms, none of them a sentence."
  (and (consp object)
       (null (cdr (last object)))
       (every (lambda (element)
                (or (and (atom element) element)
                    (el-non-atomic-term? element)))
              object)
       t))

(defun cyc-el-var-list? (object)
  "[Cyc] Whether OBJECT is a list of EL variables, the empty list included."
  (and (listp object)
       (null (cdr (last object)))
       (every #'el-var? object)
       t))

(defun cycl-reformulator-directive? (object)
  (let ((sentence (if (assertion-p object) (ignore-errors (assertion-el-formula object)) object))
        (collection (find-constant "ReformulatorDirectivePredicate")))
    (and collection (consp sentence) (fort-p (first sentence))
         (ignore-errors (isa? (first sentence) collection #$EverythingPSC))
         t)))

(defun cycl-simplifier-directive? (object)
  (let ((sentence (if (assertion-p object) (ignore-errors (assertion-el-formula object)) object))
        (collection (find-constant "SimplifierDirectivePredicate")))
    (and collection (consp sentence) (fort-p (first sentence))
         (ignore-errors (isa? (first sentence) collection #$EverythingPSC))
         t)))

(defun el-find-nart (formula)
  "[Cyc] The NART whose formula is the EL formula FORMULA, or NIL."
  (and (consp formula) (ignore-errors (find-nart formula))))

;;; [Clyc] NEW 2026-12-27: a batch of functions the server has, written from
;;; its answers (forms test gap9; notes/self-checks.md, last section).

;; BOOLEAN (T for anything but NIL on the server) is not written: the name is
;; a type of COMMON-LISP and cannot be given a function here.

(defun el-version (object &optional mt)
  "OBJECT as an EL expression: an assertion as its #$ist sentence, a formula
with the function terms inside it written out. A function term alone, and
a list that is not a formula, stay as they are."
  (declare (ignore mt)) ; [Clyc] 2026-12-30: the server takes it; no effect seen
  ;; [Clyc] 2026-12-30 (apiform 161 and 163): as on the server a variable
  ;; alone becomes (#$trueSentence VAR) and a double negation is dropped.
  (cond ((assertion-p object) (assertion-el-ist-formula object))
        ((el-var? object) (list #$trueSentence object))
        ((and (consp object) (eq (car object) #$not)
              (consp (cdr object)) (null (cddr object))
              (consp (second object)) (eq (car (second object)) #$not)
              (consp (cdr (second object))) (null (cddr (second object))))
         (el-version (second (second object))))
        ((and (consp object) (constant-p (car object))) (nart-expand object))
        (t object)))

(defun canon-equal-hl-names? (object1 object2)
  "Whether OBJECT1 and OBJECT2 are the same with their variables left out of
account, and have the same number of different variables. Strings are
compared without regard to case. (That is what the server answers: it says
T for (and (isa ?X ?Y) (genls ?Y ?X)) and (and (isa ?A ?B) (genls ?A ?B)).)"
  (labels ((variable? (x) (or (el-var? x) (variable-p x)))
           (canon (object)
             (let ((names nil))
               (labels ((walk (x)
                          (cond ((variable? x) (pushnew x names) :variable)
                                ((consp x) (cons (walk (car x)) (walk (cdr x))))
                                (t x))))
                 (let ((shape (walk object)))
                   (cons (length names) shape))))))
    ;; [Clyc] 2027-01-01 (apisweep2): two things of which neither is a list
    ;; are T whatever they are (#$Dog and #$Animal, "a" and "b").
    (cond ((not (or (consp object1) (consp object2))) t)
          ((equalp (canon object1) (canon object2)) t)
          (t nil))))

(defun get-simplified-cycl-sentence (sentence &rest ignore)
  "SENTENCE simplified: nested conjunctions flattened, double negation and
#$True and #$False removed, a quantifier whose variable is not used dropped."
  (declare (ignore ignore))
  (if (consp sentence)
      (simplify-cycl-sentence sentence)
      sentence))

(defun compact-hl-external-id-string-p (object)
  "Whether OBJECT is a string of the letters a compact id is written in."
  (and (stringp object)
       (every (lambda (c) (or (alphanumericp c) (find c "-_"))) object)
       t))

(defun compact-hl-external-id-string? (object)
  "Whether OBJECT is the compact id of something."
  (and (compact-hl-external-id-string-p object)
       (plusp (length object))
       (handler-case
           ;; the string must be the id of what it decodes to ("hello" decodes
           ;; to 5, whose id is another string)
           (let ((decoded (flexi-streams:with-input-from-sequence (stream (url-safe-base64-bytes object))
                            (cfasl-input stream))))
             (and (string= object (compact-hl-external-id-string decoded)) t))
         (error () nil))))

(defun find-object-by-compact-hl-external-id-string (string)
  "The object whose compact id is STRING; an error if it is not one."
  ;; [Clyc] 2026-12-31 (apiport test apisweep1): as the server answers: NIL for a
  ;; string that is no such id, an error only for what is no string.
  (unless (stringp string) (error "~s is not of type: STRING." string))
  (when (string= string "") (return-from find-object-by-compact-hl-external-id-string nil))
  ;; 2027-01-01 (forms test gap9): but a string that does decode to
  ;; something and is not that thing's id is an error on the server
  ;; ("hello", which decodes to 5), where "dog", which decodes to nothing,
  ;; gives NIL.
  (multiple-value-bind (decoded decoded?)
      (ignore-errors
       (values (flexi-streams:with-input-from-sequence (stream (url-safe-base64-bytes string))
                 (cfasl-input stream))
               t))
    (cond ((not decoded?) nil)
          ((ignore-errors (string= string (compact-hl-external-id-string decoded)))
           (find-cycl-object-by-compact-hl-external-id-string string))
          (t (error "Invalid hl external id, '~a', for a cycl term." string)))))

(defun easily-understood-by-humans (object)
  "Whether OBJECT is a reified term."
  (if (fort-p object) t nil))

(defun get-cyc-term-external-identifiers (term)
  "TERM, its compact id (of a function term, the id of its formula) and its
English phrase (a string in quotation marks)."
  (list (if (nart-p term) (nart-el-formula term) term)
        (compact-hl-external-id-string (if (nart-p term) (nart-el-formula term) term))
        (if (stringp term) (prin1-to-string term) (generate-phrase term))))

(defun city-named-fn-defn (name region)
  "The function term for the city called NAME in REGION."
  (list #$CityNamedFn name region))

(defun cyc-term-from-sparql-uri (uri)
  "The term a URI of the OpenCyc concept pages names, by the compact id after
its last /concept/ (an error if that is not the id of anything); for any
other URI the term (#$ResourceWithURIFn URI)."
  ;; not a string: no value (as #$evaluationDefn of #$CycTermFromSparqlURIFn
  ;; it is called with whatever the sentence has)
  (unless (stringp uri)
    (throw-unevaluatable))
  (let* ((site "http://sw.opencyc.org/")
         (mark "/concept/")
         (at (and (> (length uri) (length site))
                  (string= site uri :end2 (length site))
                  (search mark uri :from-end t)))
         (id (and at (subseq uri (+ at (length mark))))))
    (cond ((and id (plusp (length id))
                (or (compact-hl-external-id-string-p id)
                    ;; 2027-01-01 (gap9): what decodes and is no id is an
                    ;; error, as in the function called
                    (ignore-errors
                     (flexi-streams:with-input-from-sequence (stream (url-safe-base64-bytes id))
                       (cfasl-input stream))
                     t)))
           (find-object-by-compact-hl-external-id-string id))
          (t (list #$ResourceWithURIFn uri)))))

(defun cycl-to-utf8-string (object)
  "The text of a CycL string: a string as it is, a (#$UnicodeStringFn S) with
its &uHEX; marks made characters. Anything else is returned unchanged."
  (cond ((and (consp object) (eq (car object) #$UnicodeStringFn) (stringp (second object)))
         (let ((text (second object)) (out (make-string-output-stream)) (i 0))
           (loop while (< i (length text))
                 do (let* ((end (and (char= (char text i) #\&) (< (1+ i) (length text))
                                     (char-equal (char text (1+ i)) #\u)
                                     (position #\; text :start i)))
                           (code (and end (> end (+ i 2))
                                      (ignore-errors (parse-integer text :start (+ i 2) :end end :radix 16)))))
                      (cond (code (write-char (code-char code) out) (setf i (1+ end)))
                            (t (write-char (char text i) out) (incf i)))))
           (get-output-stream-string out)))
        ((and (consp object) (eq (car object) #$UnicodeStringFn)) "")
        (t object)))

(defun get-code-for-language (language)
  "The two-letter code of LANGUAGE. English is the only one with phrases here."
  (and (eq language #$EnglishLanguage) "en"))

(defun bignump (object)
  "Whether OBJECT is an integer that is not a fixnum of the server, which has
24 bits for them."
  (and (integerp object) (not (<= (- (expt 2 24)) object (1- (expt 2 24)))) t))

(defun medium-bignum-p (object)
  "Whether OBJECT is an integer too big for 32 bits that fits in 64."
  (and (integerp object)
       (not (<= (- (expt 2 31)) object (1- (expt 2 31))))
       (<= (- (expt 2 63)) object (1- (expt 2 63)))
       t))

(defun long-bignum-p (object)
  "Whether OBJECT is an integer too big for 64 bits."
  (and (integerp object) (not (<= (- (expt 2 63)) object (1- (expt 2 63)))) t))

(defun complex-indexed-term-p (object)
  "Whether OBJECT is a term with an index of assertions by argument place."
  (and (indexed-term-p object)
       (complex-index-p (term-index object))
       t))

(defun denots-of-string&pred (string predicate &rest ignore)
  "DENOTS-OF-STRING by PREDICATE and the predicates under it only: one entry
for each term and predicate."
  (declare (ignore ignore))
  (unless (member predicate (list #$prettyString-Canonical #$prettyString))
    (error "~s is not a predicate that gives terms their names" predicate))
  (multiple-value-bind (terms predicates) (denots-of-string string)
    (let ((result-terms nil) (result-predicates nil))
      (loop for term in terms
            for stored in predicates
            do (dolist (one stored)
                 (when (or (eq one predicate) (eq predicate #$prettyString))
                   (push term result-terms)
                   (push (list one) result-predicates))))
      (values (nreverse result-terms) (nreverse result-predicates)))))

(defun generate-question (sentence &rest ignore)
  "SENTENCE as an English question."
  (declare (ignore ignore))
  (let ((variables (let ((free (sentence-free-variables sentence)) (ordered nil))
                     ;; in the order they appear
                     (labels ((walk (x) (cond ((consp x) (walk (car x)) (walk (cdr x)))
                                              ((member x free) (pushnew x ordered)))))
                       (walk sentence))
                     (nreverse ordered)))
        (phrase (generate-phrase sentence)))
    (cond (variables
           (format nil "What values of ~a are there such that ~a?"
                   (paraphrase-join (mapcar #'princ-to-string variables)) phrase))
          ;; [Clyc] 2027-01-01: what is no sentence: its phrase with a
          ;; capital and a question mark ("Dog?"), as the server
          ((not (consp sentence))
           (format nil "~a?" (if (plusp (length phrase))
                                 (concatenate 'string (string (char-upcase (char phrase 0))) (subseq phrase 1))
                                 phrase)))
          (t (format nil "Is it true that ~a?" phrase)))))

(defun cyc-substitute-quoted-formula-arg-position (arg-position new formula)
  "FORMULA with NEW at ARG-POSITION, a (#$TheList N ...) of argument numbers
leading inwards; function terms in the result are the reified ones where
they exist. An ARG-POSITION that is not such a list changes nothing; a
FORMULA that is not a formula, or a path through something that is not one,
is an error."
  (unless (consp formula)
    (error "~s is not a formula" formula))
  (labels ((put (formula path)
             (let ((n (car path)))
               (unless (consp formula)
                 (error "~s has no argument ~s" formula n))
               (if (and (integerp n) (<= 0 n) (< n (length formula)))
                   (let ((copy (copy-list formula)))
                     (setf (nth n copy) (if (cdr path) (put (nth n copy) (cdr path)) new))
                     copy)
                   formula))))
    (let ((result (if (and (consp arg-position) (eq (car arg-position) #$TheList) (cdr arg-position))
                      (put formula (cdr arg-position))
                      formula)))
      (let ((*clyc-czer-create-narts?* nil))
        (declare (special *clyc-czer-create-narts?*))
        (or (ignore-errors (nart-substitute result)) result)))))

(dolist (symbol '(el-version canon-equal-hl-names? get-simplified-cycl-sentence
                  compact-hl-external-id-string-p compact-hl-external-id-string?
                  find-object-by-compact-hl-external-id-string easily-understood-by-humans
                  get-cyc-term-external-identifiers city-named-fn-defn cyc-term-from-sparql-uri
                  cycl-to-utf8-string get-code-for-language bignump medium-bignum-p long-bignum-p
                  complex-indexed-term-p denots-of-string&pred generate-question))
  (register-api-predefined-function symbol))

;; [Clyc] NEW 2026-12-29. Four names of the API table that had no definition.
;; What the server returns was asked: the host name for the first two, the
;; name of the user the server runs as, and NIL for the summary.
(defun get-machine-name (&optional (default "UNKNOWN"))
  "The name of the machine Clyc runs on, or DEFAULT."
  (or (ignore-errors (machine-instance)) default))

(defun get-network-name (&optional (default "UNKNOWN"))
  "The network name of the machine Clyc runs on, or DEFAULT."
  (or (ignore-errors (machine-instance)) default))

(defun get-user-name (&optional (default "UNKNOWN"))
  "The name of the user Clyc runs as, or DEFAULT."
  (or (ignore-errors (sb-ext:posix-getenv "USER")) default))

(defun server-summary (&optional stream)
  (declare (ignore stream))
  nil)

;;; [Clyc] 2026-12-30. CYC-ADD-ARGUMENT and CYC-REMOVE-ARGUMENT with their
;;; journal entries. The supports are written as (SENTENCE MT) pairs and found
;;; again on replay; an argument with a support that is no assertion is not
;;; written (and a warning says so). Before this the deduction was not in the
;;; journal at all, and what forward inference concluded from it was written
;;; as so many asserts.

(defun clyc-journal-supports (cycl-supports)
  (if (every #'assertion-p cycl-supports)
      (mapcar (lambda (support)
                (list (kb-journal-term (assertion-el-formula support))
                      (kb-journal-term (assertion-mt support))))
              cycl-supports)
      (error "An argument with a support that is no assertion cannot be written to the journal")))

(defun cyc-add-argument (sentence cycl-supports &optional mt properties verify-supports)
  "[Cyc] Tell Cyc to conclude SENTENCE (optionally in MT) based on the list of CYCL-SUPPORTS which should themselves be assertions or otherwise valid for support-p."
  ;; [Clyc] 2026-12-30 (illops3): NIL when the supports are no list
  (unless (listp cycl-supports)
    (return-from cyc-add-argument nil))
  (let ((journal-mt (ignore-errors (kb-journal-term (or mt *mt*)))))
    (with-kb-journal-entry (result (list :add-argument (kb-journal-term sentence)
                                         (clyc-journal-supports cycl-supports)
                                         journal-mt properties))
      (setf result (cyc-add-argument-unjournalled sentence cycl-supports mt properties verify-supports)))))

(defun cyc-remove-argument (sentence cycl-supports &optional mt)
  "[Cyc] Remove the argument for SENTENCE specified by CYCL-SUPPORTS."
  (let ((journal-mt (ignore-errors (kb-journal-term (or mt *mt*))))
        (journal-supports (ignore-errors (clyc-journal-supports cycl-supports)))
        (there? (ignore-errors (find-assertion-cycl sentence (or mt *mt*)))))
    (with-kb-journal-entry (result (and there? journal-supports
                                        (list :remove-argument (kb-journal-term sentence)
                                              journal-supports journal-mt)))
      (setf result (cyc-remove-argument-unjournalled sentence cycl-supports mt)))))

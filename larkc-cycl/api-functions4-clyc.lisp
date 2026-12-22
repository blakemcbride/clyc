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

(defun bq-vector (list) (coerce list 'vector))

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
  (let ((*read-eval* nil))
    (values (ignore-errors (read-from-string string nil eof-value :start start :end end)))))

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
      (setf (gethash key dictionary) (remove element value :test test))))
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
  (and (consp object)
       (fort-p (first object))
       (function? (first object))
       (not (cycl-nart-p object))))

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
  constant)

;;; Taxonomy

(defun all-genls-in-any-mt (col)
  (with-every-mt-relevant (all-genls col)))

(defun all-isa-in-any-mt (term)
  (with-every-mt-relevant (all-isa term)))

(defun all-fort-instances-in-all-mts (col)
  (with-every-mt-relevant (remove-if-not #'fort-p (all-instances col))))

(defun local-disjoint-with (col &optional mt)
  "The collections asserted to be disjoint with COL, in either order."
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

(defun sample-leaf-specs (col &optional (n 1) mt)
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
  (let ((candidates (append (link-assertion-mts (list term) #$isa)
                            (link-assertion-mts (with-every-mt-relevant (all-isa term)) #$genls))))
    (max-mts-where candidates (lambda (mt) (isa? term collection mt tv)))))

(defun max-floor-mts-of-genls-paths (spec genl &optional tv)
  "[Cyc] @return listp; Returns in what (most-genl) mts GENL is a genls of SPEC"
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

(defun cyc-add-argument (sentence cycl-supports &optional mt properties verify-supports)
  "[Cyc] Tell Cyc to conclude SENTENCE (optionally in MT) based on the list of CYCL-SUPPORTS which should themselves be assertions or otherwise valid for support-p."
  (declare (ignore verify-supports))
  (let ((mt (or mt *mt*))
        (direction (getf properties :direction :forward))
        (added? nil))
    (when (and cycl-supports (every #'support-p cycl-supports))
      (let ((canonical (canonicalize-cycl-sentence sentence mt)))
        (when (consp canonical)
          (dolist (pair canonical)
            (destructuring-bind (clause &optional variable-map) pair
              (when (hl-add-argument (create-deduction-spec cycl-supports) clause mt direction variable-map)
                (setf added? t)))))))
    added?))

(defun cyc-remove-argument (sentence cycl-supports &optional mt)
  "[Cyc] Remove the argument for SENTENCE specified by CYCL-SUPPORTS."
  (let ((assertion (find-assertion-cycl sentence (or mt *mt*))))
    (when assertion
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
  (let ((assertions (find-kb-assertions sentence (or mt *mt*))))
    (and assertions
         (every #'tms-reconsider-assertion-arguments assertions))))

(defun fi-tms-reconsider-formula (formula mt)
  "[Cyc] Reconsider all arguments for FORMULA within MT. Return T if the operation succeeded, NIL if there was an error."
  (cyc-tms-reconsider-sentence formula mt))

(defun fi-tms-reconsider-term (term &optional mt)
  "[Cyc] Reconsider all arguments involving TERM. If MT is provided, then only arguments in that microtheory are reconsidered."
  (dolist (assertion (with-every-mt-relevant (gather-index term t)))
    (when (or (null mt) (equal mt (assertion-mt assertion)))
      (tms-reconsider-assertion-arguments assertion)))
  t)

(defun fi-tms-reconsider-gafs (term &optional arg predicate mt)
  "[Cyc] Reconsider all arguments for all gaf formulas involving TERM. ARG optionally constrains gafs such that the TERM occupies a specific arg position. PREDICATE optionally constrains gafs to that predicate."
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

(defun fi-lookup (formula mt)
  "[Cyc] Returns two values when looking up the EL FORMULA in the microtheory MT. The first value returned is a list of HL formulas resulting from the canonicalization of the EL FORMULA. The second is T iff every one of them is in the KB."
  (let* ((canonical (canonicalize-cycl-sentence formula mt))
         (clauses (and (consp canonical) (mapcar #'first canonical)))
         (assertions (find-kb-assertions formula mt)))
    (values (mapcar (lambda (clause) (list clause mt)) clauses)
            (and assertions t))))

(defun fi-justify (formula mt &optional backchain)
  "The supports of the assertion of FORMULA in MT: for each of its arguments,
:ASSERTED or the list of what it was deduced from."
  (declare (ignore backchain))
  (let ((assertion (find-assertion-cycl formula mt)))
    (when assertion
      (mapcar (lambda (argument)
                (if (asserted-argument-p argument)
                    :asserted
                    (copy-list (deduction-supports argument))))
              (assertion-arguments assertion)))))

;;; Continuing a query

(defun cyc-continue-query (&optional (query-id :last) properties)
  "[Cyc] Continues a query started by @xref cyc-query. If QUERY-ID is :last, the most recent query is continued."
  ;; The server's own cyc-continue-query only signals that it is deprecated.
  (let ((inference (if (eq query-id :last) *last-cyc-query-inference* query-id)))
    (when (inference-p inference)
      (continue-inference inference properties))))

(defun fi-continue-last-ask (&optional backchain number time depth reconsider-deep)
  "[Cyc] Continue the last ask that was performed with more resources."
  (declare (ignore reconsider-deep))
  (values (cyc-continue-query :last (older-query-properties backchain number time depth))))

(defun fi-ask-status ()
  "Why the last continuable query stopped."
  (and (inference-p *last-cyc-query-inference*)
       (inference-suspend-status *last-cyc-query-inference*)))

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

(defun undeclare-inference-removal-module (name)
  "Take the removal module NAME out of use. Returns T if there was one."
  (let ((hl-module (find-hl-module-by-name name)))
    (when hl-module
      (remove-hl-module hl-module)
      t)))

(defun write-image (filename)
  "Save the running system, KB included, as an image in FILENAME."
  (save-world filename))

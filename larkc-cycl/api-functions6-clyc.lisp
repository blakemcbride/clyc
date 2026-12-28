;;; -*- Mode: LISP; Package: CLYC -*-
;;;
;;; [Clyc] NEW. More functions the OpenCyc 4.0 server defines whose bodies
;;; were not in the LarKC release (tools/tests/server-functions-missing.txt).
;;; Each is written from its name, its number of arguments and a table of the
;;; server's answers (forms test gap12, notes/self-checks.md).

(in-package :clyc)

;;; Semaphores

(defun new-semaphore (name &optional (count 1))
  "[Clyc] A counting semaphore named NAME holding COUNT permits."
  (unless (stringp name)
    (error "~s is not of type: STRING" name))
  (sb-thread:make-semaphore :name name :count count))

(defun semaphore-p (object)
  (typep object 'sb-thread:semaphore))

(defun clyc-check-semaphore (object)
  (unless (semaphore-p object)
    (error "~s is not of type: SEMAPHORE" object))
  object)

(defun semaphore-name (semaphore)
  (sb-thread:semaphore-name (clyc-check-semaphore semaphore)))

(defun semaphore-current-count (semaphore)
  (sb-thread:semaphore-count (clyc-check-semaphore semaphore)))

(defun semaphore-signal (semaphore)
  "[Clyc] Add a permit. The semaphore is returned."
  (sb-thread:signal-semaphore (clyc-check-semaphore semaphore))
  semaphore)

(defun semaphore-wait (semaphore)
  "[Clyc] Take a permit, waiting for one. The semaphore is returned."
  (sb-thread:wait-on-semaphore (clyc-check-semaphore semaphore))
  semaphore)

(defun semaphore-wait-with-timeout (semaphore timeout)
  "[Clyc] Take a permit, waiting TIMEOUT seconds at most. T when one was taken."
  (and (sb-thread:wait-on-semaphore (clyc-check-semaphore semaphore) :timeout timeout) t))

(defun semaphore-drain (semaphore)
  "[Clyc] Take every permit there is; their number is returned."
  (clyc-check-semaphore semaphore)
  (let ((taken 0))
    (loop while (sb-thread:try-semaphore semaphore)
          do (incf taken))
    taken))

;;; Reader-writer locks. (The RW-LOCK of subl-support.lisp that the ported
;;; code uses is one recursive lock; this is the kind the API hands out.)

(defstruct (reader-writer-lock (:constructor %make-reader-writer-lock)
                               (:predicate reader-writer-lock-p)
                               (:conc-name %rwl-))
  name
  (mutex (sb-thread:make-mutex :name "reader-writer lock"))
  (queue (sb-thread:make-waitqueue :name "reader-writer lock"))
  (readers nil)
  (writer nil)
  (depth 0))

(defmethod print-object ((lock reader-writer-lock) stream)
  (print-unreadable-object (lock stream :identity t)
    (format stream "READ-WRITE-LOCK ~s" (%rwl-name lock))))

(defun new-reader-writer-lock (name)
  (unless (stringp name)
    (error "~s is not of type: STRING" name))
  (%make-reader-writer-lock :name name))

(defun clyc-check-reader-writer-lock (object)
  (unless (reader-writer-lock-p object)
    (error "~s is not of type: READ-WRITE-LOCK" object))
  object)

(defun reader-writer-lock-name (lock)
  (%rwl-name (clyc-check-reader-writer-lock lock)))

(defun rw-lock-name (lock)
  (reader-writer-lock-name lock))

(defun rw-lock-seize-read-lock (lock)
  "[Clyc] Take LOCK for reading (any number of readers, no other thread's
writer). The lock is returned."
  (clyc-check-reader-writer-lock lock)
  (let ((me sb-thread:*current-thread*))
    (sb-thread:with-mutex ((%rwl-mutex lock))
      (loop while (and (%rwl-writer lock) (not (eq (%rwl-writer lock) me)))
            do (sb-thread:condition-wait (%rwl-queue lock) (%rwl-mutex lock)))
      (push me (%rwl-readers lock))))
  lock)

(defun rw-lock-release-read-lock (lock)
  (clyc-check-reader-writer-lock lock)
  (let ((me sb-thread:*current-thread*))
    (sb-thread:with-mutex ((%rwl-mutex lock))
      (unless (member me (%rwl-readers lock))
        (error "attempt to unlock read lock, not locked by current thread"))
      (setf (%rwl-readers lock) (remove me (%rwl-readers lock) :count 1))
      (sb-thread:condition-broadcast (%rwl-queue lock))))
  lock)

(defun rw-lock-seize-write-lock (lock)
  "[Clyc] Take LOCK for writing (no other thread reading or writing). The
lock is returned."
  (clyc-check-reader-writer-lock lock)
  (let ((me sb-thread:*current-thread*))
    (sb-thread:with-mutex ((%rwl-mutex lock))
      (loop while (or (and (%rwl-writer lock) (not (eq (%rwl-writer lock) me)))
                      (find me (%rwl-readers lock) :test-not #'eq))
            do (sb-thread:condition-wait (%rwl-queue lock) (%rwl-mutex lock)))
      (setf (%rwl-writer lock) me)
      (incf (%rwl-depth lock))))
  lock)

(defun rw-lock-release-write-lock (lock)
  (clyc-check-reader-writer-lock lock)
  (let ((me sb-thread:*current-thread*))
    (sb-thread:with-mutex ((%rwl-mutex lock))
      (unless (eq (%rwl-writer lock) me)
        (error "attempt to unlock write lock, not locked by current thread"))
      (when (zerop (decf (%rwl-depth lock)))
        (setf (%rwl-writer lock) nil))
      (sb-thread:condition-broadcast (%rwl-queue lock))))
  lock)

;;; Small things

;; BOOLEAN (T for anything but NIL on the server) is not written: the name is
;; a type of Common Lisp and cannot be given a function here.

(defun sxhash-rot (number bits)
  "[Clyc] NUMBER, as a 32-bit integer, rotated left by BITS within 24 bits.
With BITS outside 1 to 23 the number comes back as it is (the server gives
that from 24 up and for 0; for a negative count it gives what Java's shift
gives, which is not copied)."
  (let ((n (ldb (byte 32 0) (truncate number))))
    (if (< 0 bits 24)
        (logand #xFFFFFF (logior (ash n bits) (ash n (- bits 24))))
        (truncate number))))

(defun valid-sbhl-links-p (object)
  "[Clyc] T for anything, as on the server."
  (declare (ignore object))
  t)

(defun api-mutable-global-p (object)
  "[Clyc] Is OBJECT a global variable the API lets a client set?"
  (and (member object *eval-in-api-mutable-globals*) t))

(defun read-ignoring-errors (&optional (stream *standard-input*) (eof-error-p nil) eof-value)
  "[Clyc] The next form of STREAM, or NIL when there is none or it cannot be
read. Unlike the server this never evaluates while it reads (#. is an error,
so NIL)."
  (declare (ignore eof-error-p eof-value))
  (unless (and (streamp stream) (input-stream-p stream))
    (error "~s is not of type: INPUT-TEXT-STREAM" stream))
  (let ((*read-eval* nil))
    (handler-case (values (read stream nil nil))
      (error () nil))))

(defun process-priority (process)
  "[Clyc] 5, the one priority there is, for any process."
  (unless (processp process)
    (error "~s is not of type: PROCESS" process))
  5)

(defun processes-with-substring (substring)
  "[Clyc] The processes whose name has SUBSTRING in it, letter case apart."
  (when (stringp substring)
    (remove-if-not (lambda (process)
                     (let ((name (process-name process)))
                       (and (stringp name) (search substring name :test #'char-equal))))
                   (all-processes))))

;;; Definitions of a collection

(defun defns (col)
  "[Clyc] The names of the functions that define membership of COL: those of
#$defnIff, then #$defnSufficient, then #$defnNecessary."
  (when (fort-p col)
    (remove-duplicates
     (append (defn-names col #$defnIff nil)
             (defn-names col #$defnSufficient nil)
             (defn-names col #$defnNecessary nil))
     :from-end t)))

;;; Variables

(defun canonicalize-default-el-vars (expression)
  "[Clyc] EXPRESSION with each variable the system named (?VAR0, ?VAR12; no
leading zero) replaced by the HL variable of that number."
  (cond ((consp expression)
         (cons (canonicalize-default-el-vars (car expression))
               (canonicalize-default-el-vars (cdr expression))))
        ((and (default-el-var? expression)
              (let ((digits (subseq (symbol-name expression) 4)))
                (and (string= "?VAR" (symbol-name expression) :end2 4)
                     (or (string= digits "0") (char/= (char digits 0) #\0)))))
         (or (ignore-errors
              (find-variable-by-id (parse-integer (symbol-name expression) :start 4)))
             expression))
        (t expression)))

(defparameter *clyc-varmap-letters* "XYZWVUTSRQPONMLKJIHGFEDCBA")

(defun varmap-unique-el-var-wrt-vars (var vars)
  "[Clyc] VAR when it is not among VARS, or else a variable that is not: the
first free one of ?X ?Y ?Z ?W, then ?X-1, ?X-2 and so on. ASSUMPTION: the
letters after ?W go on backward through the alphabet (the server's order
was seen as far as ?W)."
  (cond ((not (member var vars)) var)
        ((integerp var) (intern (format nil "?~d" (1+ var)) :clyc))
        (t
         (or (loop for letter across *clyc-varmap-letters*
                   for candidate = (intern (format nil "?~c" letter) :clyc)
                   unless (member candidate vars) return candidate)
             (loop for i from 1
                   for candidate = (intern (format nil "?X-~d" i) :clyc)
                   unless (member candidate vars) return candidate)))))

;;; Microtheories

(defun clyc-mt-sees-mt? (mt1 mt2)
  (or (equal mt1 mt2)
      (member mt1 (list #$EverythingPSC #$InferencePSC))
      (and (consp mt1) (eq (first mt1) #$MtUnionFn)
           (some (lambda (part) (clyc-mt-sees-mt? part mt2)) (rest mt1)))
      (and (fort-p mt1) (fort-p mt2) (ignore-errors (genl-mt? mt1 mt2)))))

(defun union-mt-relevance-contexts (mts)
  "[Clyc] One microtheory that stands for looking in all of MTS: of two, the
one that sees the other when one does; otherwise their #$MtUnionFn term."
  (unless (listp mts)
    (error "~s is not of type: SEQUENCE" mts))
  (if (= (length mts) 2)
      (destructuring-bind (mt1 mt2) mts
        (cond ((clyc-mt-sees-mt? mt1 mt2) mt1)
              ((clyc-mt-sees-mt? mt2 mt1) mt2)
              (t (cons #$MtUnionFn mts))))
      (cons #$MtUnionFn mts)))

;;; Text

(defparameter *clyc-sentence-abbreviations*
  '("dr" "mr" "mrs" "ms" "prof" "st" "jr" "sr" "vs" "etc" "inc" "co" "no" "gen" "col" "lt"))

(defun sentencify-string (string)
  "[Clyc] STRING cut into its sentences: after a question or exclamation
mark, and after a full stop that follows a word of two letters or more
that is no title, when white space comes next. ASSUMPTION: the server's
rule for the full stop was seen in six examples only."
  (unless (stringp string)
    (error "~s is not of type: SEQUENCE" string))
  (let ((sentences nil) (start 0) (n (length string)))
    (flet ((white? (ch) (member ch '(#\Space #\Tab #\Newline #\Return)))
           (emit (end)
             (let ((piece (string-trim '(#\Space #\Tab #\Newline #\Return) (subseq string start end))))
               (when (plusp (length piece)) (push piece sentences)))
             (setf start end)))
      (dotimes (i n)
        (let ((ch (char string i)))
          (when (and (member ch '(#\. #\? #\!))
                     (< (1+ i) n)
                     (white? (char string (1+ i)))
                     (or (char/= ch #\.)
                         (let* ((word-start (or (position-if #'white? string :end i :from-end t) -1))
                                (word (subseq string (1+ word-start) i)))
                           (and (> (length word) 1)
                                (not (member word *clyc-sentence-abbreviations* :test #'string-equal))))))
            (emit (1+ i)))))
      (emit n))
    (nreverse sentences)))

;;; #$OrderingResultFn

(defun cyc-ordering-result (ordering)
  "[Clyc] The #$evaluationDefn of #$OrderingResultFn: the members of the
#$baseSet of ORDERING as a #$TheList, sorted by its #$orderingRelation."
  (let* ((base (and (fort-p ordering)
                    (first (pred-values-in-relevant-mts ordering #$baseSet nil))))
         (relation (and (fort-p ordering)
                        (first (pred-values-in-relevant-mts ordering #$orderingRelation nil))))
         (set (if (nart-p base) (nart-el-formula base) base)))
    (unless (and relation (consp set) (eq (first set) #$TheSet))
      (throw-unevaluatable))
    (let ((mt *mt*))
      (cons #$TheList
            (stable-sort (copy-list (rest set))
                         (lambda (a b)
                           (and (ignore-errors
                                 (new-cyc-query (list relation a b) mt
                                                '(:max-transformation-depth 0)))
                                t)))))))

(dolist (symbol '(new-semaphore semaphore-p semaphore-name semaphore-current-count
                  semaphore-signal semaphore-wait semaphore-wait-with-timeout semaphore-drain
                  new-reader-writer-lock reader-writer-lock-p reader-writer-lock-name
                  rw-lock-name rw-lock-seize-read-lock rw-lock-release-read-lock
                  rw-lock-seize-write-lock rw-lock-release-write-lock sxhash-rot
                  valid-sbhl-links-p api-mutable-global-p read-ignoring-errors
                  process-priority processes-with-substring defns
                  canonicalize-default-el-vars varmap-unique-el-var-wrt-vars
                  union-mt-relevance-contexts sentencify-string cyc-ordering-result))
  (register-api-predefined-function symbol))

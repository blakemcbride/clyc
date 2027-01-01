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

(defun defns (col &optional mt)
  "[Clyc] The names of the functions that define membership of COL: those of
#$defnIff, then #$defnSufficient, then #$defnNecessary."
  (declare (ignore mt)) ; [Clyc] 2026-12-30: the server takes it; no effect seen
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

;;; CycML: an object written as XML

(defun clyc-cycml-escape (string)
  (with-output-to-string (out)
    (loop for ch across string
          do (case ch
               (#\& (write-string "&amp;" out))
               (#\< (write-string "&lt;" out))
               (#\> (write-string "&gt;" out))
               (#\" (write-string "&quot;" out))
               (t (write-char ch out))))))

(defun clyc-cycml-sentence? (object)
  "[Clyc] Is the list OBJECT written as an atomic sentence: a predicate with
the right number of arguments (any number when its tail is a variable)?"
  (let ((functor (car object)))
    (and (fort-p functor)
         (predicate? functor)
         (or (not (listp (cdr (last object))))
             (cdr (last object))
             (let ((arity (ignore-errors (arity functor))))
               (or (not (integerp arity))
                   (= arity (length (cdr object)))))))))

(defun clyc-cycml-write (object out depth)
  (labels ((indent (d) (dotimes (i d) (write-char #\Space out)))
           (leaf (tag text) (indent depth) (format out "<~a>~a</~a>" tag text tag))
           (children (items d)
             (dolist (item items)
               (terpri out)
               (clyc-cycml-write item out d)))
           (open-tag (tag) (indent depth) (format out "<~a>" tag))
           (close-tag (tag) (terpri out) (indent depth) (format out "</~a>" tag))
           (proper-args (list)
             (loop for cell on list
                   collect (car cell)
                   while (consp (cdr cell))))
           (relation (tag role functor args)
             (open-tag tag)
             (terpri out) (indent (+ depth 1)) (format out "<~a>" role)
             (terpri out) (clyc-cycml-write functor out (+ depth 2))
             (terpri out) (indent (+ depth 1)) (format out "</~a>" role)
             (terpri out) (indent (+ depth 1)) (write-string "<argument-list>" out)
             (children args (+ depth 2))
             (terpri out) (indent (+ depth 1)) (write-string "</argument-list>" out)
             (close-tag tag)))
    (cond ((constant-p object)
           (let ((guid (guid-to-string (constant-guid object))))
             (open-tag "CycLConstant")
             (terpri out) (indent (1+ depth)) (format out "<name>~a</name>" (clyc-cycml-escape (constant-name object)))
             (terpri out) (indent (1+ depth)) (write-string "<namespace>cyc</namespace>" out)
             (terpri out) (indent (1+ depth)) (format out "<guid>~a</guid>" guid)
             (terpri out) (indent (1+ depth)) (format out "<uri>urn:uuid:~a</uri>" guid)
             (close-tag "CycLConstant")))
          ((nart-p object)
           (let ((formula (nart-el-formula object)))
             (relation "CycLReifiedNonAtomicTerm" "Function-Denotational" (car formula) (cdr formula))))
          ((variable-p object) (leaf "cyclvariable" (format nil "?var~d" (variable-id object))))
          ((keywordp object) (leaf "cyclvariable" (symbol-name object)))
          ((el-var? object) (leaf "cyclvariable" (symbol-name object)))
          ((symbolp object) (leaf "sublsymbol" (symbol-name object)))
          ((numberp object) (leaf "sublrealnumber" (let ((*read-default-float-format* 'double-float))
                                                      (princ-to-string object))))
          ((stringp object) (leaf "sublstring" (clyc-cycml-escape object)))
          ((assertion-p object)
           ;; ASSUMPTION: an assertion as its sentence (not seen on the server)
           (clyc-cycml-write (assertion-el-formula object) out depth))
          ((consp object)
           (let ((functor (car object)))
             (cond ((and (member functor (list #$and #$or #$not #$implies #$equiv))
                         (listp (cdr (last object))) (null (cdr (last object))))
                    (let ((tag (constant-name functor)))
                      (open-tag tag) (children (cdr object) (1+ depth)) (close-tag tag)))
                   ((and (member functor (list #$thereExists #$forAll))
                         (= (length (proper-args object)) 3) (null (cdr (last object))))
                    (let ((tag (constant-name functor)))
                      (open-tag tag)
                      (terpri out) (indent (1+ depth))
                      ;; (the two quantifiers name the variable differently on the server)
                      (if (eq functor #$forAll)
                          (format out "<variable>~a</variable>" (second object))
                          (format out "<cyclvariable>~a</cyclvariable>" (second object)))
                      (children (cddr object) (1+ depth))
                      (close-tag tag)))
                   ((clyc-cycml-sentence? object)
                    (relation "CycLAtomicSentence" "Predicate" functor
                              (if (cdr (last object)) nil (cdr object))))
                   ((and (null (cdr (last object)))
                         (or (el-var? functor)
                             (and (fort-p functor) (not (predicate? functor))
                                  (or (function? functor) (functor? functor)))))
                    (relation "ELNonAtomicTerm" "Function-Denotational" functor (cdr object)))
                   (t
                    (open-tag "SubLList")
                    (children (proper-args object) (1+ depth))
                    (let ((tail (cdr (last object))))
                      (when tail
                        (terpri out) (indent (1+ depth)) (write-string "<dotted-item>" out)
                        (terpri out) (clyc-cycml-write tail out (+ depth 2))
                        (terpri out) (indent (1+ depth)) (write-string "</dotted-item>" out)))
                    (close-tag "SubLList")))))
          (t (error "~s cannot be written as CycML" object)))))

(defun cycml-serialize-object-to-string (object)
  "[Clyc] OBJECT as CycML, the XML form of CycL: a constant with its name and
guid, a variable, number, string or symbol, a function term, an atomic
sentence, a sentence of a logical operator, or a plain list."
  (with-output-to-string (out)
    (clyc-cycml-write object out 0)))

;;; External identifiers

(defun get-cyc-term-external-idenitifiers-for-list (terms)
  "[Clyc] For each of TERMS a list of the term, its compact external id string
and its English phrase. (The name is misspelt on the server too.)"
  (mapcar (lambda (term)
            (list (if (nart-p term) (nart-el-formula term) term)
                  (compact-hl-external-id-string term)
                  (if (stringp term) (prin1-to-string term) (generate-phrase term))))
          terms))

;;; Can a literal be answered?

(defun clyc-literal-answerability (literal &optional mt)
  (cond ((not (and (consp literal) (or (fort-p (car literal)) (el-var? (car literal)))))
         :unknown)
        ((or (eq (car literal) #$not)
             (every #'el-var? (cdr literal)))
         :unanswerable)
        ((ignore-errors
          ;; [Clyc] 2026-12-30: without a microtheory the server looks in the
          ;; base one ((#$isa ?X #$Planet) is :UNANSWERABLE there and
          ;; :ANSWERABLE with #$UniverseDataMt); every microtheory was
          ;; looked in here.
          (new-cyc-query literal (or mt #$BaseKB)
                         '(:max-number 1 :max-transformation-depth 0 :max-time 5)))
         :answerable)
        (t :unanswerable)))

(defun query-literal-answerability-status (sentence &optional mt v-properties)
  "[Clyc] For each literal of SENTENCE (the conjuncts of an #$and, else the
sentence itself) a list of the literal and :ANSWERABLE, :UNANSWERABLE or
:UNKNOWN. A literal is answerable when it has a bound argument and a lookup
without rules finds an answer; a negated literal and one with every argument
open are not. ASSUMPTION: read off some twenty-five answers of the server."
  (declare (ignore v-properties))
  ;; [Clyc] 2026-12-30: the server's two optional arguments (self-check
  ;; arity). The first is the microtheory the lookup is made in.
  (mapcar (lambda (literal) (list literal (clyc-literal-answerability literal mt)))
          (if (and (consp sentence) (eq (car sentence) #$and))
              (cdr sentence)
              (list sentence))))

(dolist (symbol '(new-semaphore semaphore-p semaphore-name semaphore-current-count
                  semaphore-signal semaphore-wait semaphore-wait-with-timeout semaphore-drain
                  new-reader-writer-lock reader-writer-lock-p reader-writer-lock-name
                  rw-lock-name rw-lock-seize-read-lock rw-lock-release-read-lock
                  rw-lock-seize-write-lock rw-lock-release-write-lock sxhash-rot
                  valid-sbhl-links-p api-mutable-global-p read-ignoring-errors
                  process-priority processes-with-substring defns
                  canonicalize-default-el-vars varmap-unique-el-var-wrt-vars
                  union-mt-relevance-contexts sentencify-string cyc-ordering-result
                  cycml-serialize-object-to-string get-cyc-term-external-idenitifiers-for-list
                  query-literal-answerability-status))
  (register-api-predefined-function symbol))

;;; [Clyc] NEW 2026-12-30 (forms test printobj). How a NART, an assertion and
;;; a GUID print. They printed as Lisp structures (#S(NART :ID 214)), which
;;; is what the text API server sent a client for any answer with a function
;;; term in it. The OpenCyc 4.0 server prints a NART as #<(#$LiquidFn
;;; #$Water)> and an assertion as #<AS:(#$isa #$PlanetMars
;;; #$Planet):#$UniverseDataMt> (asked with PRIN1-TO-STRING), and PRINC of a
;;; GUID gives its bare text. An object that cannot be read (a NART whose
;;; formula is gone) prints with its number.
(defmethod print-object ((object nart) stream)
  (let ((formula (ignore-errors (nart-hl-formula object))))
    (cond (formula
           (write-string "#<" stream)
           (prin1 formula stream)
           (write-string ">" stream))
          (t (format stream "#<NART ~a>" (ignore-errors (nart-id object)))))))

(defmethod print-object ((object assertion) stream)
  (let ((formula (ignore-errors (and (valid-assertion? object)
                                     (if (gaf-assertion? object)
                                         (gaf-formula object)
                                         (assertion-el-formula object)))))
        (mt (ignore-errors (assertion-mt object))))
    ;; [Clyc] 2027-01-01 (random support scenarios wz1): a false fact is
    ;; shown negated, #<AS:(#$not (P A B)):Mt>, as the server shows it.
    (when (and formula
               (ignore-errors (gaf-assertion? object))
               (eq :false (ignore-errors (assertion-truth object))))
      (setf formula (list #$not formula)))
    (cond (formula
           (write-string "#<AS:" stream)
           (prin1 formula stream)
           (write-string ":" stream)
           (prin1 mt stream)
           (write-string ">" stream))
          (t (format stream "#<AS ~a>" (ignore-errors (assertion-id object)))))))

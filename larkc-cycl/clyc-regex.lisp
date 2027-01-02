;;; -*- Mode: LISP; Package: CLYC -*-
;;;
;;; [Clyc] NEW 2027-01-01. Regular expressions in the syntax of
;;; java.util.regex, which is what the OpenCyc 4.0 server matches with
;;; ((regex-version) there is "Native Java Regular Expressions"). Written
;;; from that syntax's public description and from the server's answers to
;;; tools/tests/regex2-forms.txt; nothing of the server's code is used.
;;;
;;; A pattern is parsed into a tree and the tree compiled into closures that
;;; match by backtracking. Understood: alternatives; the repeats * + ? {n}
;;; {n,} {n,m}, each greedy, reluctant (a following ?) or possessive (a
;;; following +); groups, capturing, (?:...), named, atomic (?>...); the
;;; four look-arounds; back-references \1 to \9 and beyond; classes in
;;; brackets with ranges, negation, nested classes, && and the escapes; the
;;; predefined classes \d \D \w \W \s \S and \p{...} \P{...} for the POSIX
;;; names; the anchors ^ $ \b \B \A \z \Z \G; the character escapes \t \n \r
;;; \f \a \e \0nn \xhh \uhhhh \cX and \Q...\E; and the flags i, s, m and x,
;;; as (?i) or (?i:...).

(in-package :clyc)

(defvar *clyc-regex-cache* (make-hash-table :test #'equal)
  "Pattern string to its compiled matcher, or :BAD for one that is not a pattern.")

(defvar *clyc-regex-string* "")
(defvar *clyc-regex-captures* (vector))
(declaim (type simple-string *clyc-regex-string*)
         (type simple-vector *clyc-regex-captures*))

(define-condition clyc-regex-syntax-error (error)
  ((message :initarg :message :reader clyc-regex-syntax-error-message)
   (pattern :initarg :pattern :reader clyc-regex-syntax-error-pattern))
  (:report (lambda (condition stream)
             (format stream "~a in the regular expression ~s"
                     (clyc-regex-syntax-error-message condition)
                     (clyc-regex-syntax-error-pattern condition)))))

(defun clyc-regex-line-terminator? (char)
  (member (char-code char) '(10 13 #x85 #x2028 #x2029)))

(defun clyc-regex-word-char? (char)
  (or (char= char #\_)
      (and (< (char-code char) 128) (alphanumericp char))))

(defun clyc-regex-space-char? (char)
  (member (char-code char) '(32 9 10 11 12 13)))

(defun clyc-regex-char= (a b case-insensitive?)
  (or (char= a b)
      (and case-insensitive?
           (< (char-code a) 128) (< (char-code b) 128)
           (char-equal a b))))

(defun clyc-regex-named-class (name)
  "The test for \\p{NAME}, or NIL when the name is not known."
  (flet ((ascii? (c) (< (char-code c) 128)))
    (let ((name (cond ((and (> (length name) 2) (string-equal "Is" name :end2 2)) (subseq name 2))
                      (t name))))
      (cond
        ((member name '("Lower" "Ll") :test #'string=)
         (lambda (c) (and (ascii? c) (lower-case-p c))))
        ((member name '("Upper" "Lu") :test #'string=)
         (lambda (c) (and (ascii? c) (upper-case-p c))))
        ((string= name "ASCII") #'ascii?)
        ((member name '("Alpha") :test #'string=)
         (lambda (c) (and (ascii? c) (alpha-char-p c))))
        ((member name '("L" "Alphabetic" "Letter") :test #'string=) #'alpha-char-p)
        ((member name '("Digit") :test #'string=)
         (lambda (c) (and (ascii? c) (digit-char-p c) t)))
        ((member name '("N" "Nd") :test #'string=) (lambda (c) (and (digit-char-p c) t)))
        ((string= name "Alnum") (lambda (c) (and (ascii? c) (alphanumericp c))))
        ((member name '("Punct" "P") :test #'string=)
         (lambda (c) (and (find c "!\"#$%&'()*+,-./:;<=>?@[\\]^_`{|}~") t)))
        ((string= name "Graph") (lambda (c) (< 32 (char-code c) 127)))
        ((string= name "Print") (lambda (c) (<= 32 (char-code c) 126)))
        ((string= name "Blank") (lambda (c) (member (char-code c) '(32 9))))
        ((string= name "Cntrl") (lambda (c) (or (< (char-code c) 32) (= (char-code c) 127))))
        ((string= name "XDigit") (lambda (c) (and (ascii? c) (digit-char-p c 16) t)))
        ((member name '("Space" "White_Space") :test #'string=) #'clyc-regex-space-char?)
        (t nil)))))

;;; The parser. The tree:
;;;   (:char C CI?)  (:set TEST)  (:any DOTALL?)  (:seq NODE ...)  (:alt NODE ...)
;;;   (:rep NODE MIN MAX MODE)  (:group N NODE)  (:backref N CI?)
;;;   (:look AHEAD? NEGATED? NODE)  (:atomic NODE)
;;;   (:bol MULTILINE?) (:eol MULTILINE?) (:word-boundary NEGATED?)
;;;   (:start) (:end) (:end-before-terminator) (:previous-end)

(defun clyc-regex-parse-tree (pattern)
  "The tree of PATTERN and the number of its capturing groups. Signals
CLYC-REGEX-SYNTAX-ERROR for what java.util.regex would refuse."
  (let ((i 0) (n (length pattern)) (groups 0) (pending nil)
        (case-insensitive? nil) (dotall? nil) (multiline? nil) (comments? nil))
    (labels
        ((fail (message)
           (error 'clyc-regex-syntax-error :message message :pattern pattern))
         (peek () (and (< i n) (char pattern i)))
         (peek2 () (and (< (1+ i) n) (char pattern (1+ i))))
         (next ()
           (when (>= i n) (fail "The pattern ends too soon"))
           (prog1 (char pattern i) (incf i)))
         (looking-at (string)
           (let ((end (+ i (length string))))
             (and (<= end n) (string= string pattern :start2 i :end2 end))))
         (skip-comments ()
           (when comments?
             (loop
               (let ((c (peek)))
                 (cond ((null c) (return))
                       ((clyc-regex-space-char? c) (incf i))
                       ((char= c #\#)
                        (loop while (and (< i n) (not (clyc-regex-line-terminator? (char pattern i))))
                              do (incf i)))
                       (t (return)))))))
         (hex (count)
           (let ((value 0))
             (dotimes (j count value)
               (let ((digit (and (peek) (digit-char-p (peek) 16))))
                 (unless digit (fail "Illegal hexadecimal escape sequence"))
                 (incf i)
                 (setf value (+ (* 16 value) digit))))))
         (octal ()
           ;; after \0: one to three octal digits, at most 377
           (let ((value 0) (count 0))
             (loop while (and (< count 3) (peek) (digit-char-p (peek) 8)
                              (<= (+ (* 8 value) (digit-char-p (peek) 8)) 255))
                   do (setf value (+ (* 8 value) (digit-char-p (next) 8)))
                      (incf count))
             (when (zerop count) (fail "Illegal octal escape sequence"))
             value))
         (char-escape (c)
           "The character that the escape letter C stands for, or NIL."
           (case c
             (#\t (code-char 9)) (#\n (code-char 10)) (#\r (code-char 13))
             (#\f (code-char 12)) (#\a (code-char 7)) (#\e (code-char 27))
             (#\0 (code-char (octal)))
             (#\x (code-char (if (eql (peek) #\{)
                                 (let ((close (position #\} pattern :start i)))
                                   (unless close (fail "Unclosed hexadecimal escape sequence"))
                                   (prog1 (or (ignore-errors
                                               (parse-integer pattern :start (1+ i) :end close :radix 16))
                                              (fail "Illegal hexadecimal escape sequence"))
                                     (setf i (1+ close))))
                                 (hex 2))))
             (#\u (code-char (hex 4)))
             (#\c (code-char (logxor 64 (char-code (next)))))
             (t nil)))
         (class-escape (c)
           "The test that the class letter C stands for, or NIL."
           (case c
             (#\d (lambda (x) (and (< (char-code x) 128) (digit-char-p x) t)))
             (#\D (lambda (x) (not (and (< (char-code x) 128) (digit-char-p x)))))
             (#\w #'clyc-regex-word-char?)
             (#\W (lambda (x) (not (clyc-regex-word-char? x))))
             (#\s #'clyc-regex-space-char?)
             (#\S (lambda (x) (not (clyc-regex-space-char? x))))
             (#\h (lambda (x) (member (char-code x) '(32 9 #xA0))))
             (#\v (lambda (x) (member (char-code x) '(10 11 12 13 #x85 #x2028 #x2029))))
             ((#\p #\P)
              (let* ((name (if (eql (peek) #\{)
                               (let ((close (position #\} pattern :start i)))
                                 (unless close (fail "Unclosed character family"))
                                 (prog1 (subseq pattern (1+ i) close) (setf i (1+ close))))
                               (string (next))))
                     (test (clyc-regex-named-class name)))
                (unless test (fail (format nil "Unknown character property name {~a}" name)))
                (if (char= c #\P) (lambda (x) (not (funcall test x))) test)))
             (t nil)))
         (literal (c) (list :char c case-insensitive?))
         (parse-class ()
           ;; the opening bracket has been read
           (let ((negated? (when (eql (peek) #\^) (incf i) t))
                 (tests nil) (ranges nil) (first? t))
             (loop
               (let ((c (next)))
                 (cond
                   ((and (char= c #\]) (not first?)) (return))
                   ((char= c #\[) (push (parse-class) tests))
                   ((and (char= c #\&) (eql (peek) #\&))
                    (incf i)
                    ;; what is left of this class, intersected with what came before
                    (let ((left (class-test tests ranges nil))
                          (right (parse-class-rest)))
                      (setf tests (list (lambda (x) (and (funcall left x) (funcall right x))))
                            ranges nil)
                      (return)))
                   (t
                    (let ((low (cond ((char= c #\\)
                                      (let* ((e (next))
                                             (test (class-escape e)))
                                        (cond (test (push test tests) nil)
                                              ((char= e #\Q)
                                               (let ((close (or (search "\\E" pattern :start2 i) n)))
                                                 (loop for j from i below close
                                                       do (push (cons (char pattern j) (char pattern j)) ranges))
                                                 (setf i (min n (+ close 2)))
                                                 nil))
                                              ((char-escape e))
                                              ((alpha-char-p e) (fail "Illegal/unsupported escape sequence"))
                                              (t e))))
                                     ((and comments? (clyc-regex-space-char? c)) nil)
                                     (t c))))
                      (when low
                        (if (and (eql (peek) #\-) (peek2) (char/= (peek2) #\]) (char/= (peek2) #\[))
                            (progn
                              (incf i)
                              (let* ((h (next))
                                     (high (if (char= h #\\)
                                               (let ((e (next)))
                                                 (or (char-escape e)
                                                     (if (alpha-char-p e)
                                                         (fail "Illegal character range")
                                                         e)))
                                               h)))
                                (when (char< high low) (fail "Illegal character range"))
                                (push (cons low high) ranges)))
                            (push (cons low low) ranges)))))))
               (setf first? nil))
             (class-test tests ranges negated?)))
         (parse-class-rest ()
           ;; the right side of &&: items up to the closing bracket, as a class
           (let ((tests nil) (ranges nil))
             (loop
               (let ((c (next)))
                 (cond ((char= c #\]) (return))
                       ((char= c #\[) (push (parse-class) tests))
                       ((char= c #\\)
                        (let* ((e (next)) (test (class-escape e)))
                          (if test
                              (push test tests)
                              (let ((x (or (char-escape e) e))) (push (cons x x) ranges)))))
                       ((and (eql (peek) #\-) (peek2) (char/= (peek2) #\]))
                        (incf i)
                        (push (cons c (next)) ranges))
                       (t (push (cons c c) ranges)))))
             (class-test tests ranges nil)))
         (class-test (tests ranges negated?)
           (let ((ci? case-insensitive?))
             (flet ((in? (x)
                      (or (some (lambda (range) (char<= (car range) x (cdr range))) ranges)
                          (some (lambda (test) (funcall test x)) tests))))
               (lambda (x)
                 (let ((found (or (in? x)
                                  (and ci? (< (char-code x) 128) (both-case-p x)
                                       (or (in? (char-upcase x)) (in? (char-downcase x)))))))
                   (if negated? (not found) (and found t)))))))
         (parse-flags ()
           ;; after (? : the letters of a flag group; T when it ends in a colon
           (let ((on? t))
             (loop
               (let ((c (next)))
                 (case c
                   (#\- (setf on? nil))
                   (#\i (setf case-insensitive? on?))
                   (#\s (setf dotall? on?))
                   (#\m (setf multiline? on?))
                   (#\x (setf comments? on?))
                   ((#\d #\u #\U) nil)
                   (#\) (return nil))
                   (#\: (return t))
                   (t (fail "Unknown inline modifier")))))))
         (parse-group ()
           ;; the opening parenthesis has been read
           (let ((saved (list case-insensitive? dotall? multiline? comments?))
                 (node nil))
             (flet ((body (wrap)
                      (let ((inner (parse-alt)))
                        (unless (eql (peek) #\)) (fail "Unclosed group"))
                        (incf i)
                        (setf node (funcall wrap inner)))))
               (cond
                 ((not (eql (peek) #\?))
                  (let ((number (incf groups)))
                    (body (lambda (inner) (list :group number inner)))))
                 ((looking-at "?:") (incf i 2) (body #'identity))
                 ((looking-at "?=") (incf i 2) (body (lambda (inner) (list :look t nil inner))))
                 ((looking-at "?!") (incf i 2) (body (lambda (inner) (list :look t t inner))))
                 ((looking-at "?<=") (incf i 3) (body (lambda (inner) (list :look nil nil inner))))
                 ((looking-at "?<!") (incf i 3) (body (lambda (inner) (list :look nil t inner))))
                 ((looking-at "?>") (incf i 2) (body (lambda (inner) (list :atomic inner))))
                 ((looking-at "?<")
                  (let ((close (position #\> pattern :start i)))
                    (unless close (fail "Unclosed group name"))
                    (setf i (1+ close))
                    (let ((number (incf groups)))
                      (body (lambda (inner) (list :group number inner))))))
                 (t
                  (incf i)
                  (if (parse-flags)
                      (body #'identity)
                      ;; (?i): the flags stay on to the end of the enclosing group
                      (return-from parse-group nil)))))
             (destructuring-bind (ci s m x) saved
               (setf case-insensitive? ci dotall? s multiline? m comments? x))
             node))
         (parse-escape ()
           ;; the backslash has been read
           (let ((c (next)))
             (cond
               ((char= c #\b) (list :word-boundary nil))
               ((char= c #\B) (list :word-boundary t))
               ((char= c #\A) (list :start))
               ((char= c #\z) (list :end))
               ((char= c #\Z) (list :end-before-terminator))
               ((char= c #\G) (list :previous-end))
               ((char= c #\Q)
                ;; the quoted characters one at a time, so that a repeat
                ;; after \E takes the last of them only, as in Java
                (let ((close (or (search "\\E" pattern :start2 i) n)))
                  (setf pending (coerce (subseq pattern i close) 'list))
                  (setf i (min n (+ close 2)))
                  (if pending (literal (pop pending)) (list :seq))))
               ((char= c #\E) (list :seq))
               ((char<= #\1 c #\9)
                (let ((number (digit-char-p c)))
                  (loop while (and (peek) (digit-char-p (peek))
                                   (<= (+ (* 10 number) (digit-char-p (peek))) groups))
                        do (setf number (+ (* 10 number) (digit-char-p (next)))))
                  (list :backref number case-insensitive?)))
               ((char= c #\k) (fail "Named back-references are not understood here"))
               (t
                ;; each of these two reads on in the pattern only for its own letters
                (let ((test (class-escape c)))
                  (if test
                      (list :set test)
                      (let ((char (char-escape c)))
                        (cond (char (literal char))
                              ((alpha-char-p c) (fail "Illegal/unsupported escape sequence"))
                              (t (literal c))))))))))
         (parse-atom ()
           (when pending
             (return-from parse-atom (literal (pop pending))))
           (let ((c (next)))
             (case c
               (#\( (parse-group))
               (#\[ (list :set (parse-class)))
               (#\. (list :any dotall?))
               (#\^ (list :bol multiline?))
               (#\$ (list :eol multiline?))
               (#\\ (parse-escape))
               ((#\* #\+ #\?) (fail (format nil "Dangling meta character '~a'" c)))
               (#\{ (fail "Illegal repetition"))
               (t (literal c)))))
         (parse-braces ()
           ;; after {: MIN and MAX of {n}, {n,} or {n,m}
           (let ((close (position #\} pattern :start i)))
             (unless close (fail "Unclosed counted closure"))
             (let* ((text (subseq pattern i close))
                    (comma (position #\, text))
                    (low (ignore-errors (parse-integer text :end comma)))
                    (high (cond ((null comma) low)
                                ((= comma (1- (length text))) nil)
                                (t (or (ignore-errors (parse-integer text :start (1+ comma)))
                                       (fail "Illegal repetition"))))))
               (unless (and low (every (lambda (x) (or (digit-char-p x) (char= x #\,))) text))
                 (fail "Illegal repetition"))
               (when (and high (< high low)) (fail "Illegal repetition range"))
               (setf i (1+ close))
               (values low high))))
         (parse-quantified ()
           (skip-comments)
           (let ((atom (parse-atom)))
             (when pending
               (return-from parse-quantified atom))
             (loop
               (skip-comments)
               (let ((c (peek)) (low nil) (high nil) (quantified? nil))
                 (case c
                   (#\* (incf i) (setf low 0 high nil quantified? t))
                   (#\+ (incf i) (setf low 1 high nil quantified? t))
                   (#\? (incf i) (setf low 0 high 1 quantified? t))
                   (#\{ (incf i)
                    (multiple-value-setq (low high) (parse-braces))
                    (setf quantified? t)))
                 (unless quantified? (return atom))
                 (let ((mode (case (peek)
                               (#\? (incf i) :reluctant)
                               (#\+ (incf i) :possessive)
                               (t :greedy))))
                   (when (member (peek) '(#\* #\+ #\?))
                     (fail (format nil "Dangling meta character '~a'" (peek))))
                   (when atom
                     (setf atom (list :rep atom low high mode))))))))
         (parse-seq ()
           (let ((nodes nil))
             (loop
               (skip-comments)
               (let ((c (peek)))
                 (when (and (null pending)
                            (or (null c) (char= c #\|) (char= c #\))))
                   (return))
                 (let ((node (parse-quantified)))
                   (when node (push node nodes)))))
             (cons :seq (nreverse nodes))))
         (parse-alt ()
           (let ((branches (list (parse-seq))))
             (loop while (eql (peek) #\|)
                   do (incf i)
                      (push (parse-seq) branches))
             (if (cdr branches)
                 (cons :alt (nreverse branches))
                 (first branches)))))
      (let ((tree (parse-alt)))
        (when (< i n)
          (fail (if (char= (char pattern i) #\)) "Unmatched closing ')'" "The pattern is not understood")))
        (values tree groups)))))

;;; The compiler: each node becomes a function of a position and of what
;;; to do with the position after it; that continuation answers NIL to make
;;; the node look for another way.

(defun clyc-regex-compile-node (node)
  (ecase (first node)
    (:char
     (destructuring-bind (c ci?) (rest node)
       (lambda (pos k)
         (declare (type fixnum pos) (type function k))
         (and (< pos (length *clyc-regex-string*))
              (clyc-regex-char= (schar *clyc-regex-string* pos) c ci?)
              (funcall k (1+ pos))))))
    (:set
     (let ((test (second node)))
       (declare (type function test))
       (lambda (pos k)
         (declare (type fixnum pos) (type function k))
         (and (< pos (length *clyc-regex-string*))
              (funcall test (schar *clyc-regex-string* pos))
              (funcall k (1+ pos))))))
    (:any
     (let ((dotall? (second node)))
       (lambda (pos k)
         (declare (type fixnum pos) (type function k))
         (and (< pos (length *clyc-regex-string*))
              (or dotall?
                  (not (clyc-regex-line-terminator? (schar *clyc-regex-string* pos))))
              (funcall k (1+ pos))))))
    (:seq
     (let ((parts (mapcar #'clyc-regex-compile-node (rest node))))
       (cond ((null parts) (lambda (pos k) (declare (type function k)) (funcall k pos)))
             ((null (cdr parts)) (first parts))
             (t (reduce (lambda (first rest)
                          (declare (type function first rest))
                          (lambda (pos k)
                            (funcall first pos (lambda (p) (funcall rest p k)))))
                        parts :from-end t)))))
    (:alt
     (let ((branches (mapcar #'clyc-regex-compile-node (rest node))))
       (lambda (pos k)
         (some (lambda (branch) (funcall (the function branch) pos k)) branches))))
    (:rep
     (destructuring-bind (inner low high mode) (rest node)
       (let ((m (clyc-regex-compile-node inner)))
         (declare (type function m))
         (labels ((greedy (count pos k)
                    (declare (type fixnum count pos) (type function k))
                    (or (and (or (null high) (< count high))
                             (funcall m pos
                                      (lambda (p)
                                        ;; an empty turn past the minimum would go on for ever
                                        (and (or (/= p pos) (< count low))
                                             (greedy (1+ count) p k)))))
                        (and (>= count low) (funcall k pos))))
                  (reluctant (count pos k)
                    (declare (type fixnum count pos) (type function k))
                    (or (and (>= count low) (funcall k pos))
                        (and (or (null high) (< count high))
                             (funcall m pos
                                      (lambda (p)
                                        (and (or (/= p pos) (< count low))
                                             (reluctant (1+ count) p k))))))))
           (ecase mode
             (:greedy (lambda (pos k) (greedy 0 pos k)))
             (:reluctant (lambda (pos k) (reluctant 0 pos k)))
             (:possessive
              (lambda (pos k)
                (declare (type function k))
                (let ((end nil))
                  (and (greedy 0 pos (lambda (p) (setf end p) t))
                       (funcall k end))))))))))
    (:group
     (destructuring-bind (number inner) (rest node)
       (let ((m (clyc-regex-compile-node inner)))
         (declare (type function m))
         (lambda (pos k)
           (declare (type function k))
           (funcall m pos
                    (lambda (p)
                      (let ((old (svref *clyc-regex-captures* number)))
                        (setf (svref *clyc-regex-captures* number) (cons pos p))
                        (or (funcall k p)
                            (progn (setf (svref *clyc-regex-captures* number) old)
                                   nil)))))))))
    (:backref
     (destructuring-bind (number ci?) (rest node)
       (lambda (pos k)
         (declare (type fixnum pos) (type function k))
         (let ((capture (and (< number (length *clyc-regex-captures*))
                             (svref *clyc-regex-captures* number))))
           (and capture
                (let* ((start (car capture))
                       (length (- (cdr capture) start))
                       (end (+ pos length)))
                  (and (<= end (length *clyc-regex-string*))
                       (loop for j from 0 below length
                             always (clyc-regex-char= (schar *clyc-regex-string* (+ start j))
                                                      (schar *clyc-regex-string* (+ pos j))
                                                      ci?))
                       (funcall k end))))))))
    (:look
     (destructuring-bind (ahead? negated? inner) (rest node)
       (let ((m (clyc-regex-compile-node inner)))
         (declare (type function m))
         (lambda (pos k)
           (declare (type fixnum pos) (type function k))
           (let ((found (if ahead?
                            (funcall m pos (lambda (p) (declare (ignore p)) t))
                            (loop for start from pos downto 0
                                  thereis (funcall m start (lambda (p) (= p pos)))))))
             (and (if negated? (not found) found)
                  (funcall k pos)))))))
    (:atomic
     (let ((m (clyc-regex-compile-node (second node))))
       (declare (type function m))
       (lambda (pos k)
         (declare (type function k))
         (let ((end nil))
           (and (funcall m pos (lambda (p) (setf end p) t))
                (funcall k end))))))
    (:bol
     (let ((multiline? (second node)))
       (lambda (pos k)
         (declare (type fixnum pos) (type function k))
         (and (or (zerop pos)
                  (and multiline?
                       (< pos (length *clyc-regex-string*))
                       (clyc-regex-line-terminator? (schar *clyc-regex-string* (1- pos)))
                       ;; not between the two characters of a CR LF
                       (not (and (char= (schar *clyc-regex-string* (1- pos)) (code-char 13))
                                 (char= (schar *clyc-regex-string* pos) (code-char 10))))))
              (funcall k pos)))))
    (:eol
     (let ((multiline? (second node)))
       (lambda (pos k)
         (declare (type fixnum pos) (type function k))
         (and (clyc-regex-at-line-end? pos multiline?)
              (funcall k pos)))))
    (:word-boundary
     (let ((negated? (second node)))
       (lambda (pos k)
         (declare (type fixnum pos) (type function k))
         (let* ((string *clyc-regex-string*)
                (before (and (plusp pos) (clyc-regex-word-char? (schar string (1- pos)))))
                (after (and (< pos (length string)) (clyc-regex-word-char? (schar string pos))))
                (boundary? (if before (not after) (and after t))))
           (and (if negated? (not boundary?) boundary?)
                (funcall k pos))))))
    (:start
     (lambda (pos k) (declare (type function k)) (and (eql pos 0) (funcall k pos))))
    (:previous-end
     (lambda (pos k) (declare (type function k)) (and (eql pos 0) (funcall k pos))))
    (:end
     (lambda (pos k)
       (declare (type function k))
       (and (eql pos (length *clyc-regex-string*)) (funcall k pos))))
    (:end-before-terminator
     (lambda (pos k)
       (declare (type fixnum pos) (type function k))
       (and (clyc-regex-at-line-end? pos nil) (funcall k pos))))))

(defun clyc-regex-at-line-end? (pos multiline?)
  "Whether $ matches at POS: at the end, before the line terminator that
ends the string, or with MULTILINE? before any line terminator."
  (declare (type fixnum pos))
  (let* ((string *clyc-regex-string*)
         (n (length string)))
    (or (= pos n)
        (let ((c (schar string pos)))
          (and (clyc-regex-line-terminator? c)
               ;; not between the two characters of a CR LF
               (not (and (char= c (code-char 10)) (plusp pos)
                         (char= (schar string (1- pos)) (code-char 13))))
               (or multiline?
                   (= pos (1- n))
                   (and (= pos (- n 2))
                        (char= c (code-char 13))
                        (char= (schar string (1+ pos)) (code-char 10)))))))))

(defun clyc-regex-compile (pattern)
  "The compiled form of PATTERN, a cons of its matcher and its number of
groups, or NIL when PATTERN is not a regular expression. Kept by pattern."
  (let ((cached (gethash pattern *clyc-regex-cache*)))
    (cond ((eq cached :bad) nil)
          (cached)
          (t
           (let ((compiled (handler-case
                               (multiple-value-bind (tree groups) (clyc-regex-parse-tree pattern)
                                 (cons (clyc-regex-compile-node tree) groups))
                             (clyc-regex-syntax-error () nil))))
             (when (> (hash-table-count *clyc-regex-cache*) 2000)
               (clrhash *clyc-regex-cache*))
             (setf (gethash pattern *clyc-regex-cache*) (or compiled :bad))
             compiled)))))

(defun clyc-regex-parse (pattern)
  "True when PATTERN is a regular expression that is understood."
  (and (stringp pattern) (clyc-regex-compile pattern) t))

(defun clyc-regex-syntax-error-text (pattern)
  "What is wrong with PATTERN, or NIL when it is a regular expression."
  (handler-case (progn (clyc-regex-parse-tree pattern) nil)
    (clyc-regex-syntax-error (condition) (princ-to-string condition))))

(defun clyc-regex-search (pattern string)
  "The start and end of the first place PATTERN matches in STRING, or NIL."
  (let ((compiled (clyc-regex-compile pattern)))
    (when compiled
      (let* ((*clyc-regex-string* (coerce string 'simple-string))
             (matcher (car compiled))
             (size (1+ (cdr compiled))))
        (declare (type function matcher))
        (loop for start from 0 to (length *clyc-regex-string*)
              do (let ((*clyc-regex-captures* (make-array size :initial-element nil))
                       (end nil))
                   (when (funcall matcher start (lambda (p) (setf end p) t))
                     (return (values start end)))))))))

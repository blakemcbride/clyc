#|
  Copyright (c) 2026 Blake McBride

  This file is part of Clyc

  Clyc is free software: you can redistribute it and/or modify
  it under the terms of the GNU Affero General Public License as published by
  the Free Software Foundation, either version 3 of the License, or
  (at your option) any later version.

  Clyc is distributed in the hope that it will be useful,
  but WITHOUT ANY WARRANTY; without even the implied warranty of
  MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
  GNU Affero General Public License for more details.

  You should have received a copy of the GNU Affero General Public License
  along with Clyc.  If not, see <https://www.gnu.org/licenses/>.
|#

(in-package :clyc)

;;; [Clyc] EXTENSION :sksi. NEW, not ported: Cycorp left the whole of SKSI
;;; (Semantic Knowledge Source Integration) out of the LarKC release, and the
;;; OpenCyc 4.0 server has none of it either (every SKSI symbol there is
;;; unbound). What both have is the vocabulary in the KB, with its comments,
;;; and this file is written from those comments.
;;;
;;; SKSI answers a question from a table kept outside the KB as if the rows
;;; were assertions. The table is described in the KB with Cyc's own terms:
;;;
;;;   (#$physicalSchemaSourceMap PS KS)      the columns of the source KS
;;;   (#$logicalSchemaSourceMap LS KS)       what the columns mean
;;;   (#$logicalPhysicalSchemaMap LS PS)
;;;   (#$fieldDecoding LS LOGICAL-VALUE PS EXPRESSION)
;;;        LOGICAL-VALUE is (#$TheLogicalFieldValueFn LS TYPE N); EXPRESSION
;;;        says how it is made from the columns, each written
;;;        (#$ThePhysicalFieldValueFn PS "column")
;;;   (#$meaningSentenceOfSchema LS SENTENCE)
;;;        a sentence about the logical values that holds for every row
;;;   (#$contentMt KS MT)                    where the rows are seen from
;;;
;;; What the KB does NOT decide here is where the rows come from. A source is
;;; attached from Lisp, by whoever runs Clyc (SKSI-REGISTER-SOURCE): a table in
;;; memory, a file that Clyc reads itself, a function, or a database (the
;;; drivers are in clyc-sksi-db.lisp and clyc-sksi-mysql.lisp). The KB's
;;; connection predicates (#$serverOfSKS, #$passwordForSKS and the rest) are
;;; not acted on: an asserted sentence never makes Clyc open a file or a
;;; connection, and SKSI-REGISTER-SOURCE is no API function, so a client of
;;; the API servers or the browser cannot attach a source either. Clyc starts
;;; no other program.

;;; ------------------------------------------------------------------
;;; Sources

(defstruct (sksi-source (:conc-name sksi-source-))
  ks                ; the #$StructuredKnowledgeSource constant
  driver            ; :memory, :csv, :ntriples, :function, :sqlite, :postgresql, :mysql or :sparql
  columns           ; column names, in order
  rows              ; for :memory, a list of rows (lists of values)
  file              ; for :csv and :ntriples, the pathname
  file-date         ; the write date of FILE when ROWS-CACHE was read
  rows-cache
  fetch             ; for :function, a function from the constraints to rows
  table             ; for a database, the name of the table
  spec              ; for a database, a plist: :file, or :host :port :database :user :password
  handle            ; for a database, the open connection or NIL
  row-cache         ; for a store asked per question: a list of (TIME CONSTRAINTS ROWS)
  (lock (bt:make-lock "sksi source")) ; one user of the connection at a time
  indexes           ; (ROWS . alist from a column position to its index)
  active?)

(defglobal *sksi-sources* nil
  "The registered sources, a list of SKSI-SOURCE.")

(defglobal *sksi-description-cache* nil
  "(STATE . table from a KS to its description), kept while the KB stays the same.")

(defparameter *sksi-max-rows* 200000
  "A CSV file with more rows than this is refused.")

(defun sksi-find-source (ks)
  (find ks *sksi-sources* :key #'sksi-source-ks))

(defun sksi-ks (designator)
  "The source constant DESIGNATOR names: a constant, or the name of one."
  (let ((ks (if (stringp designator) (find-constant designator) designator)))
    (unless (constant-p ks)
      (error "~s is no constant for a structured knowledge source." designator))
    ks))

(defun sksi-register-source (ks &key (driver :memory) columns rows file fetch
                                  table host port database user password
                                  allow-cleartext-password tls tls-ca-file
                                  url graph)
  "Attach the rows of the source KS (a constant or its name). DRIVER :MEMORY
takes COLUMNS (a list of names) and ROWS (a list of lists of values); DRIVER
:CSV takes FILE, whose first line gives the column names. DRIVER :NTRIPLES
takes FILE, RDF triples in the N-Triples form, as rows of the columns \"s\",
\"p\", \"o\" and \"otype\" (\"iri\", \"bnode\" or \"literal\"). DRIVER :FUNCTION
takes COLUMNS and FETCH, a function of one argument, a list of (COLUMN-NAME .
VALUE) that the rows wanted must have (NIL for every row), which returns rows
as lists of values in the order of COLUMNS; it may return more rows than were
asked for, and is called for each question. With it any store that Lisp code
can read becomes a source (see SKSI-SQL-SELECT for one that speaks SQL).
A database: DRIVER :SQLITE takes FILE and TABLE (the file is opened read
only, through libsqlite3); DRIVER :POSTGRESQL and DRIVER :MYSQL take TABLE,
DATABASE, USER, PASSWORD, HOST (\"localhost\" if not given) and PORT (5432,
3306). The connection is made at once, so a wrong name or password is an
error here; COLUMNS may be left out and are then read from the table. The
connection is encrypted when TLS is T (the server's certificate is then
checked against the authorities this machine trusts, or those of the PEM
file TLS-CA-FILE, and against the host's name) or :NO-VERIFY (encrypted, the
certificate not checked). DRIVER :CSV and DRIVER
:NTRIPLES take URL in place of FILE for a file on a web server (one GET, no
redirect followed, read again after *SKSI-WEB-REFRESH-SECONDS* or by
SKSI-REFRESH-SOURCE; USER, PASSWORD, TLS and TLS-CA-FILE as for an
endpoint). DRIVER :SPARQL takes URL, the http or https
address of a SPARQL endpoint, and gives its triples as rows of the columns
\"s\", \"p\", \"o\" and \"otype\", as :NTRIPLES does; GRAPH names one graph of
the store, USER and PASSWORD sign in by HTTP Basic. An https address is
encrypted with the certificate checked unless TLS is :NO-VERIFY. A password is sent in the clear only to this
machine or over a checked encrypted connection, unless
ALLOW-CLEARTEXT-PASSWORD is given. The
source answers nothing until it is activated (SKSI-ACTIVATE-SOURCE) and the :sksi extension
group is on. Returns the constant."
  (let ((ks (sksi-ks ks)))
    (ecase driver
      (:memory
       (unless (and (listp columns) columns (every #'stringp columns))
         (error "Give the column names as a list of strings."))
       (unless (every (lambda (row) (and (listp row) (= (length row) (length columns)))) rows)
         (error "Every row must have ~d values." (length columns))))
      ((:csv :ntriples)
       (cond (url
              ;; the file is on a web server: fetched with one GET
              (when file (error "Give :FILE or :URL, not both."))
              (unless (stringp url) (error "Give :URL as a string."))
              (let ((parsed (sksi-parse-url url)))
                (when (and tls (string= "http" (getf parsed :scheme)))
                  (error "For an encrypted connection give an https address."))
                (when (and (string= "https" (getf parsed :scheme)) (null tls))
                  (setf tls t)))
              (sksi-tls-mode tls)
              (when (and tls-ca-file (not (probe-file tls-ca-file)))
                (error "There is no file ~a." tls-ca-file))
              (unless (and (or (null user) (stringp user)) (or (null password) (stringp password)))
                (error "The user and the password must be strings.")))
             ((not (and file (probe-file file)))
              (error "There is no file ~a." file))))
      (:function
       (unless (and (listp columns) columns (every #'stringp columns))
         (error "Give the column names as a list of strings."))
       (unless (or (functionp fetch) (and (symbolp fetch) fetch (fboundp fetch)))
         (error "Give FETCH, a function from the constraints to the rows.")))
      (:sqlite
       (sksi-check-table-name table)
       (unless (and file (probe-file file))
         (error "There is no file ~a." file)))
      (:sparql
       (unless (stringp url) (error "Give :URL, the address of the endpoint."))
       (let ((parsed (sksi-parse-url url)))
         (when (and tls (string= "http" (getf parsed :scheme)))
           (error "For an encrypted connection give an https address."))
         (when (and (string= "https" (getf parsed :scheme)) (null tls))
           (setf tls t)))
       (sksi-tls-mode tls)
       (when (and tls-ca-file (not (probe-file tls-ca-file)))
         (error "There is no file ~a." tls-ca-file))
       (unless (and (or (null user) (stringp user)) (or (null password) (stringp password))
                    (or (null graph) (stringp graph)))
         (error "The user, the password and the graph must be strings.")))
      ((:postgresql :mysql)
       (sksi-check-table-name table)
       (unless (and (stringp database) (stringp user))
         (error "Give :DATABASE and :USER, strings."))
       (unless (or (null password) (stringp password))
         (error "The password must be a string."))
       (unless (or (null host) (stringp host))
         (error "The host must be a string."))
       (unless (or (null port) (typep port '(integer 1 65535)))
         (error "The port must be a number from 1 to 65535."))
       (sksi-tls-mode tls)
       (when (and tls-ca-file (not (probe-file tls-ca-file)))
         (error "There is no file ~a." tls-ca-file))))
    (when (and columns (not (and (listp columns) (every #'stringp columns))))
      (error "Give the column names as a list of strings."))
    (let ((old (sksi-find-source ks)))
      (when (and old (sksi-database-driver-p (sksi-source-driver old)))
        (ignore-errors (sksi-db-close old))))
    (when (sksi-database-driver-p driver)
      (let ((source (make-sksi-source
                     :ks ks :driver driver :columns (copy-list columns) :table table
                     :spec (case driver
                             (:sqlite (list :file (truename file)))
                             (:sparql (append (sksi-parse-url url)
                                              (list :graph graph :user user :password password
                                                    :allow-cleartext-password allow-cleartext-password
                                                    :tls (sksi-tls-mode tls)
                                                    :tls-ca-file (and tls-ca-file (truename tls-ca-file)))))
                             (t
                               (list :host (or host "localhost")
                                     :port (or port (if (eq driver :mysql) 3306 5432))
                                     :database database :user user :password password
                                     :allow-cleartext-password allow-cleartext-password
                                     :tls (sksi-tls-mode tls)
                                     :tls-ca-file (and tls-ca-file (truename tls-ca-file))))))))
        ;; connect now: what is wrong shows here, and the columns are read
        (bt:with-lock-held ((sksi-source-lock source))
          (sksi-db-open source))
        (setf *sksi-sources* (remove ks *sksi-sources* :key #'sksi-source-ks))
        (push source *sksi-sources*)
        (return-from sksi-register-source ks)))
    (when (and url (member driver '(:csv :ntriples)))
      (let ((source (make-sksi-source
                     :ks ks :driver driver
                     :spec (append (sksi-parse-url url)
                                   (list :user user :password password
                                         :allow-cleartext-password allow-cleartext-password
                                         :tls (sksi-tls-mode tls)
                                         :tls-ca-file (and tls-ca-file (truename tls-ca-file)))))))
        ;; fetched now: what is wrong shows here
        (sksi-web-refresh source t)
        (setf *sksi-sources* (remove ks *sksi-sources* :key #'sksi-source-ks))
        (push source *sksi-sources*)
        (return-from sksi-register-source ks)))
    (setf *sksi-sources* (remove ks *sksi-sources* :key #'sksi-source-ks))
    (push (make-sksi-source :ks ks :driver driver :columns (copy-list columns)
                            :rows rows :file (and file (truename file)) :fetch fetch)
          *sksi-sources*)
    ks))

(defun sksi-unregister-source (ks)
  (let* ((ks (sksi-ks ks))
         (old (sksi-find-source ks)))
    (when (and old (sksi-database-driver-p (sksi-source-driver old)))
      (ignore-errors (sksi-db-close old)))
    (setf *sksi-sources* (remove ks *sksi-sources* :key #'sksi-source-ks))
    ks))

(defun sksi-source-problems (ks)
  "What would keep the registered source KS from answering, as a list of
strings (NIL when nothing is seen to be wrong): no meaning sentence, no
content microtheory, or a column the KB's description names that the table
does not have."
  (let* ((ks (sksi-ks ks))
         (source (sksi-find-source ks))
         (problems nil))
    (if (null source)
        (list (format nil "~a is not registered." (constant-name ks)))
        (multiple-value-bind (meanings content-mts) (ignore-errors (sksi-source-description ks))
          (unless meanings
            (push (format nil "The KB has no meaning sentence for ~a (#$meaningSentenceOfSchema of a schema with #$logicalSchemaSourceMap or #$logicalPhysicalSchemaMap)."
                          (constant-name ks))
                  problems))
          (unless content-mts
            (push (format nil "The KB names no microtheory the rows of ~a are seen from (#$contentMt)."
                          (constant-name ks))
                  problems))
          (let ((have (ignore-errors (sksi-source-column-names source)))
                (named nil))
            (labels ((walk (object)
                       (cond ((sksi-physical-value-p object) (pushnew (third object) named :test #'string=))
                             ((consp object) (walk (car object)) (walk (cdr object))))))
              (loop for (nil decodings) in meanings
                    do (loop for (key . expression) in decodings
                             do (cond ((eq key :encodings)
                                       (loop for (column) in expression
                                             do (pushnew column named :test #'string=)))
                                      ((member key '(:mappings :null-times))
                                       (loop for (column) in expression
                                             do (pushnew column named :test #'string=)))
                                      (t (walk expression))))))
            (when have
              (dolist (column (sort named #'string<))
                (unless (member column have :test #'string=)
                  (push (format nil "The description of ~a names the column ~s, which the table does not have (it has ~{~s~^, ~})."
                                (constant-name ks) column have)
                        problems)))))
          (nreverse problems)))))

(defun sksi-activate-source (ks)
  "Let the registered source KS answer questions. Returns T. What
SKSI-SOURCE-PROBLEMS finds is printed as warnings; the source is activated
all the same."
  (let ((source (or (sksi-find-source (sksi-ks ks))
                    (error "~s is not registered: see SKSI-REGISTER-SOURCE." ks))))
    (dolist (problem (ignore-errors (sksi-source-problems ks)))
      (format *error-output* "~&;; SKSI: ~a~%" problem))
    (setf (sksi-source-active? source) t)))

(defun sksi-deactivate-source (ks)
  (let ((source (sksi-find-source (sksi-ks ks))))
    (when source (setf (sksi-source-active? source) nil))
    t))

(defun sksi-sources ()
  "A list of (KS DRIVER ACTIVE? COLUMNS ROW-COUNT) for the registered sources;
the count is NIL for a source that is asked through a function."
  (mapcar (lambda (source)
            (list (sksi-source-ks source) (sksi-source-driver source)
                  (and (sksi-source-active? source) t)
                  (ignore-errors (sksi-source-column-names source))
                  (and (not (member (sksi-source-driver source)
                                    '(:function :sqlite :postgresql :mysql :sparql)))
                       (ignore-errors (length (sksi-source-all-rows source))))))
          (reverse *sksi-sources*)))

;;; ------------------------------------------------------------------
;;; CSV, read without the Lisp reader

(defun sksi-csv-number (text)
  "The number TEXT writes (an integer or a decimal), or NIL."
  (let* ((length (length text))
         (start (if (and (plusp length) (member (char text 0) '(#\- #\+))) 1 0))
         (dot (position #\. text)))
    (cond ((or (= length start) (> length 30)) nil)
          ((null dot)
           (and (every #'digit-char-p (subseq text start))
                (* (if (char= (char text 0) #\-) -1 1)
                   (parse-integer text :start start))))
          ((and (every #'digit-char-p (subseq text start dot))
                (every #'digit-char-p (subseq text (1+ dot)))
                (> length (1+ start)))
           (let* ((whole (if (= dot start) 0 (parse-integer text :start start :end dot)))
                  (fraction-text (subseq text (1+ dot)))
                  (fraction (if (string= fraction-text "")
                                0
                                (/ (parse-integer fraction-text) (expt 10 (length fraction-text))))))
             ;; a whole number is given as one however it is written
             ;; (90000.0 is 90000), so that it meets the 90000 of a question
             (* (if (char= (char text 0) #\-) -1 1)
                (if (zerop fraction)
                    whole
                    (coerce (+ whole fraction) 'double-float)))))
          (t nil))))

(defun sksi-normal-number (number)
  "NUMBER as a source gives it: a float that is a whole number as the integer."
  (if (and (floatp number) (< (abs number) 1d15) (= number (ffloor number)))
      (round number)
      number))

(defun sksi-csv-records (text)
  "TEXT as a list of records, each a list of (STRING . QUOTED?) fields."
  (let ((records nil) (record nil)
        (field (make-string-output-stream)) (quoted? nil) (in-quotes? nil)
        (any? nil) (i 0) (length (length text)))
    (flet ((end-field ()
             (push (cons (get-output-stream-string field) quoted?) record)
             (setf quoted? nil))
           (end-record ()
             (when (or any? record)
               (push (nreverse record) records))
             (setf record nil any? nil)))
      (loop while (< i length)
            do (let ((char (char text i)))
                 (cond (in-quotes?
                        (cond ((and (char= char #\") (< (1+ i) length) (char= (char text (1+ i)) #\"))
                               (write-char #\" field) (incf i))
                              ((char= char #\") (setf in-quotes? nil))
                              (t (write-char char field))))
                       ((char= char #\") (setf in-quotes? t quoted? t any? t))
                       ((char= char #\,) (end-field) (setf any? t))
                       ((char= char #\Newline)
                        (when (or any? record) (end-field))
                        (end-record))
                       ((char= char #\Return) nil)
                       (t (write-char char field) (setf any? t))))
               (incf i))
      (when (or any? record) (end-field))
      (end-record))
    (nreverse records)))

(defun sksi-read-csv (file)
  "Two values: the column names and the rows of FILE. A field that is written
as a number and not in quotes is a number; every other field is a string."
  (sksi-csv-table (with-open-file (in file :external-format :utf-8)
                    (let ((string (make-string (file-length in))))
                      (subseq string 0 (read-sequence string in))))
                  file))

(defun sksi-csv-table (text file)
  "Two values: the column names and the rows of the CSV TEXT, which came from FILE (a name for messages)."
  (let* ((records (sksi-csv-records text))
         (columns (mapcar (lambda (field) (string-trim " " (car field))) (first records)))
         (rows nil))
    (unless (and columns (every (lambda (name) (plusp (length name))) columns))
      (error "The first line of ~a must give the column names." file))
    (when (> (length (rest records)) *sksi-max-rows*)
      (error "~a has more than ~:d rows." file *sksi-max-rows*))
    (dolist (record (rest records))
      (unless (= (length record) (length columns))
        (error "A row of ~a has ~d fields; the first line names ~d columns."
               file (length record) (length columns)))
      (push (mapcar (lambda (field)
                      (or (and (not (cdr field)) (sksi-csv-number (string-trim " " (car field))))
                          (car field)))
                    record)
            rows))
    (values columns (nreverse rows))))

;;; ------------------------------------------------------------------
;;; N-Triples (RDF), read without the Lisp reader. A triple is a row of four
;;; columns: "s", "p", "o" and "otype", which is "iri", "bnode" or "literal".
;;; An IRI is the string between the angle brackets, a blank node the string
;;; "_:name", a literal its text, or a number when its datatype is one of the
;;; XML Schema number types and its text is written as a number. A language
;;; tag is dropped.

(defparameter *sksi-ntriples-columns* '("s" "p" "o" "otype"))

(defparameter *sksi-xsd-number-types*
  '("integer" "decimal" "double" "float" "int" "long" "short" "byte"
    "nonNegativeInteger" "positiveInteger" "negativeInteger" "nonPositiveInteger"
    "unsignedInt" "unsignedLong" "unsignedShort" "unsignedByte"))

(defun sksi-parse-ntriples-line (line)
  "The row LINE gives, NIL for an empty line or a comment; an error for what
is no triple."
  (let ((i 0) (length (length line)))
    (labels ((fail (what) (error "No N-Triples line (~a at ~d): ~a" what i
                                 (subseq line 0 (min length 120))))
             (skip-space ()
               (loop while (and (< i length) (member (char line i) '(#\Space #\Tab)))
                     do (incf i)))
             (hex (count)
               (unless (<= (+ i count) length) (fail "a short escape"))
               (let ((code (or (ignore-errors (parse-integer line :start i :end (+ i count) :radix 16))
                               (fail "a bad escape"))))
                 (incf i count)
                 (unless (and (< code char-code-limit) (not (<= #xD800 code #xDFFF)))
                   (fail "a character that cannot be"))
                 (code-char code)))
             (iri ()
               (let ((out (make-string-output-stream)))
                 (incf i)
                 (loop
                   (when (>= i length) (fail "an IRI that does not end"))
                   (let ((char (char line i)))
                     (incf i)
                     (cond ((char= char #\>) (return))
                           ((char= char #\\)
                            (when (>= i length) (fail "an escape at the end"))
                            (let ((kind (char line i)))
                              (incf i)
                              (case kind
                                (#\u (write-char (hex 4) out))
                                (#\U (write-char (hex 8) out))
                                (t (fail "an escape that is none")))))
                           ((or (char<= char #\Space) (find char "<\"{}|^`"))
                            (fail "a character no IRI has"))
                           (t (write-char char out)))))
                 (get-output-stream-string out)))
             (bnode ()
               (let ((start i))
                 (incf i 2)
                 (loop while (and (< i length)
                                  (not (member (char line i) '(#\Space #\Tab))))
                       do (incf i))
                 ;; the dot that ends the triple is not part of the name
                 (when (and (= i length) (> i (+ start 2)) (char= (char line (1- i)) #\.))
                   (decf i))
                 (when (= i (+ start 2)) (fail "a blank node with no name"))
                 (subseq line start i)))
             (literal ()
               (let ((out (make-string-output-stream)) (datatype nil))
                 (incf i)
                 (loop
                   (when (>= i length) (fail "a string that does not end"))
                   (let ((char (char line i)))
                     (incf i)
                     (cond ((char= char #\") (return))
                           ((char= char #\\)
                            (when (>= i length) (fail "an escape at the end"))
                            (let ((kind (char line i)))
                              (incf i)
                              (case kind
                                (#\t (write-char #\Tab out))
                                (#\n (write-char #\Newline out))
                                (#\r (write-char #\Return out))
                                (#\b (write-char #\Backspace out))
                                (#\f (write-char #\Page out))
                                (#\" (write-char #\" out))
                                (#\' (write-char #\' out))
                                (#\\ (write-char #\\ out))
                                (#\u (write-char (hex 4) out))
                                (#\U (write-char (hex 8) out))
                                (t (fail "an escape that is none")))))
                           (t (write-char char out)))))
                 (cond ((and (< i length) (char= (char line i) #\@))
                        (incf i)
                        (let ((start i))
                          (loop while (and (< i length)
                                           (or (alphanumericp (char line i)) (char= (char line i) #\-)))
                                do (incf i))
                          (when (= i start) (fail "an empty language tag"))))
                       ((and (< (1+ i) length) (char= (char line i) #\^) (char= (char line (1+ i)) #\^))
                        (incf i 2)
                        (unless (and (< i length) (char= (char line i) #\<)) (fail "a datatype that is no IRI"))
                        (setf datatype (iri))))
                 (let ((text (get-output-stream-string out)))
                   (or (and datatype
                            (let ((hash (position #\# datatype :from-end t)))
                              (and hash
                                   (string= "http://www.w3.org/2001/XMLSchema" (subseq datatype 0 hash))
                                   (member (subseq datatype (1+ hash)) *sksi-xsd-number-types*
                                           :test #'string=)))
                            (sksi-csv-number text))
                       text))))
             (term (allowed)
               (skip-space)
               (when (>= i length) (fail "a triple that stops early"))
               (let ((char (char line i)))
                 (cond ((and (char= char #\<) (member :iri allowed)) (values (iri) "iri"))
                       ((and (char= char #\_) (member :bnode allowed)
                             (< (1+ i) length) (char= (char line (1+ i)) #\:))
                        (values (bnode) "bnode"))
                       ((and (char= char #\") (member :literal allowed)) (values (literal) "literal"))
                       (t (fail "a term that cannot stand here"))))))
      (skip-space)
      (cond ((or (>= i length) (char= (char line i) #\#)) nil)
            (t
             (let ((subject (term '(:iri :bnode)))
                   (predicate (term '(:iri))))
               (multiple-value-bind (object kind) (term '(:iri :bnode :literal))
                 (skip-space)
                 (unless (and (< i length) (char= (char line i) #\.)) (fail "no dot at the end"))
                 (incf i)
                 (skip-space)
                 (unless (or (>= i length) (char= (char line i) #\#)) (fail "something after the dot"))
                 (list subject predicate object kind))))))))

(defun sksi-read-ntriples (file)
  "The rows of the N-Triples file FILE."
  (with-open-file (in file :external-format :utf-8)
    (sksi-ntriples-rows in file)))

(defun sksi-ntriples-rows (in file)
  "The rows of the N-Triples text on the stream IN, which came from FILE (a name for messages)."
  (let ((rows nil) (count 0))
    (progn
      (loop for line = (read-line in nil)
            for number from 1
            while line
            do (let ((row (handler-case (sksi-parse-ntriples-line (string-right-trim '(#\Return) line))
                            (error (condition)
                              (error "Line ~d of ~a: ~a" number file condition)))))
                 (when row
                   (when (> (incf count) *sksi-max-rows*)
                     (error "~a has more than ~:d triples." file *sksi-max-rows*))
                   (push row rows)))))
    (nreverse rows)))

(defun sksi-source-refresh (source)
  (when (and (member (sksi-source-driver source) '(:csv :ntriples))
             (sksi-source-spec source))
    ;; a file on a web server (clyc-sksi-web.lisp)
    (return-from sksi-source-refresh (sksi-web-refresh source)))
  (when (member (sksi-source-driver source) '(:csv :ntriples))
    (let ((date (file-write-date (sksi-source-file source))))
      (unless (eql date (sksi-source-file-date source))
        (multiple-value-bind (columns rows)
            (if (eq :ntriples (sksi-source-driver source))
                (values (copy-list *sksi-ntriples-columns*)
                        (sksi-read-ntriples (sksi-source-file source)))
                (sksi-read-csv (sksi-source-file source)))
          (setf (sksi-source-columns source) columns
                (sksi-source-rows-cache source) rows
                (sksi-source-file-date source) date))))))

(defun sksi-source-column-names (source)
  (sksi-source-refresh source)
  (sksi-source-columns source))

(defun sksi-source-all-rows (source)
  (sksi-source-refresh source)
  (case (sksi-source-driver source)
    ((:csv :ntriples) (sksi-source-rows-cache source))
    (:function (sksi-source-fetch-rows source nil))
    ((:sqlite :postgresql :mysql :sparql) (sksi-db-fetch source nil))
    (t (sksi-source-rows source))))

(defun sksi-source-fetch-rows (source constraints)
  "The rows the FETCH function of SOURCE gives for CONSTRAINTS; a row that is
no list of the right length is an error."
  (let ((rows (funcall (sksi-source-fetch source) constraints))
        (width (length (sksi-source-columns source))))
    (unless (and (listp rows)
                 (every (lambda (row) (and (listp row) (= (length row) width))) rows))
      (error "The fetch function of ~a did not return rows of ~d values."
             (sksi-source-ks source) width))
    rows))

(defun sksi-index-key (value)
  "VALUE as a key under which values that are SKSI-VALUES-EQUAL? meet."
  (if (and (numberp value) (not (integerp value)) (= value (round value)))
      (round value)
      value))

(defun sksi-source-column-index (source position)
  "A table from the values of the column at POSITION to the rows that have
them, made on first use and kept until the rows change."
  (let* ((rows (sksi-source-all-rows source))
         (indexes (sksi-source-indexes source)))
    (unless (eq (car indexes) rows)
      (setf indexes (list rows)
            (sksi-source-indexes source) indexes))
    (or (cdr (assoc position (cdr indexes)))
        (let ((table (make-hash-table :test #'equal)))
          (dolist (row rows)
            (push row (gethash (sksi-index-key (nth position row)) table)))
          (push (cons position table) (cdr indexes))
          table))))

(defparameter *sksi-row-cache-seconds* 10
  "How long the rows a store outside gave are used again for a narrower
question. A join asks first for many rows and then, for each of them, for
the rows with one value more fixed; those are among the rows already had, and
without this each would be another trip to the store. 0 turns it off: every
question then sees the store as it is at that moment.")

(defparameter *sksi-row-cache-rows* 100000
  "An answer with more rows than this is not kept.")

(defun sksi-cached-fetch (source constraints fetch)
  "The rows of SOURCE with CONSTRAINTS, from FETCH (a function of the source
and the constraints) or from what a wider question got in the last
*SKSI-ROW-CACHE-SECONDS* seconds: rows fetched for constraints C hold every
row that has C and more. They are tested against CONSTRAINTS by the caller."
  (let ((now (get-internal-real-time))
        (span (* *sksi-row-cache-seconds* internal-time-units-per-second)))
    (when (plusp span)
      (let ((rows (bt:with-lock-held ((sksi-source-lock source))
                    (setf (sksi-source-row-cache source)
                          (remove-if (lambda (entry) (> (- now (first entry)) span))
                                     (sksi-source-row-cache source)))
                    (let ((entry (find-if (lambda (entry)
                                            (subsetp (second entry) constraints :test #'equal))
                                          (sksi-source-row-cache source))))
                      (and entry (list (third entry)))))))
        ;; (more rows than a question may have: the store is asked, and it
        ;; says whether this narrower question has too many)
        (when (and rows (<= (length (first rows)) *sksi-max-rows*))
          (return-from sksi-cached-fetch (first rows)))))
    (let ((rows (funcall fetch source constraints)))
      (when (and (plusp span) (<= (length rows) *sksi-row-cache-rows*))
        (bt:with-lock-held ((sksi-source-lock source))
          (push (list now (copy-list constraints) rows) (sksi-source-row-cache source))
          ;; a few answers are kept, the newest first
          (when (> (length (sksi-source-row-cache source)) 8)
            (setf (sksi-source-row-cache source)
                  (subseq (sksi-source-row-cache source) 0 8)))))
      rows)))

(defun sksi-source-matching-rows (source constraints)
  "The rows of SOURCE whose columns have the values CONSTRAINTS gives, a list
of (COLUMN-NAME . VALUE). A row is an alist from column name to value."
  (let* ((columns (sksi-source-column-names source))
         (tests (loop for (name . value) in constraints
                      collect (cons (or (position name columns :test #'string=)
                                        (return-from sksi-source-matching-rows nil))
                                    value)))
         (candidates (cond
                       ;; the store is asked for the rows; what it gives is
                       ;; tested here all the same
                       ((eq :function (sksi-source-driver source))
                        (sksi-cached-fetch source constraints #'sksi-source-fetch-rows))
                       ((sksi-database-driver-p (sksi-source-driver source))
                        (sksi-cached-fetch source constraints #'sksi-db-fetch))
                       ((null tests) (sksi-source-all-rows source))
                       (t
                         ;; the first constraint through the index of its column
                         (reverse (gethash (sksi-index-key (cdr (first tests)))
                                           (sksi-source-column-index source (car (first tests))))))))
         (result nil))
    (dolist (row candidates)
      (when (every (lambda (test) (sksi-values-equal? (nth (car test) row) (cdr test))) tests)
        (push (mapcar #'cons columns row) result)))
    (nreverse result)))

(defun sksi-values-equal? (a b)
  (cond ((and (numberp a) (numberp b)) (= a b))
        ((and (stringp a) (stringp b)) (string= a b))
        (t (equal a b))))

;;; ------------------------------------------------------------------
;;; SQL text for a FETCH function that asks a database. Clyc itself connects
;;; to nothing; this only writes the question.

(defun sksi-sql-identifier (name)
  "NAME as a quoted SQL identifier."
  (unless (and (stringp name) (plusp (length name)) (not (find (code-char 0) name)))
    (error "~s is no name for a table or a column." name))
  (with-output-to-string (out)
    (write-char #\" out)
    (loop for char across name
          do (when (char= char #\") (write-char #\" out))
             (write-char char out))
    (write-char #\" out)))

(defun sksi-sql-literal (value)
  "VALUE, a string or a number, as an SQL literal."
  (cond ((integerp value) (format nil "~d" value))
        ((rationalp value) (sksi-sql-literal (coerce value 'double-float)))
        ((floatp value)
         (let ((text (let ((*read-default-float-format* (type-of value)))
                       (prin1-to-string value))))
           (when (or (search "INF" (string-upcase text)) (search "NAN" (string-upcase text)))
             (error "~s cannot be written in SQL." value))
           text))
        ((stringp value)
         (when (find (code-char 0) value)
           (error "A string with a null character cannot be written in SQL."))
         (with-output-to-string (out)
           (write-char #\' out)
           (loop for char across value
                 do (when (char= char #\') (write-char #\' out))
                    (write-char char out))
           (write-char #\' out)))
        (t (error "~s cannot be written in SQL: only strings and numbers can." value))))

(defun sksi-sql-select (table columns constraints &key parameters?)
  "The SELECT statement for COLUMNS (names) of TABLE with CONSTRAINTS, a list
of (COLUMN-NAME . VALUE), in standard SQL: names in double quotes, strings in
single quotes with a quote in them doubled. With PARAMETERS? the values are
left out as ? and returned as a second value, in order, for a prepared
statement."
  (let ((values nil))
    (values
     (format nil "SELECT ~{~a~^, ~} FROM ~a~@[ WHERE ~{~a~^ AND ~}~]"
             (mapcar #'sksi-sql-identifier columns)
             (sksi-sql-identifier table)
             (loop for (name . value) in constraints
                   collect (format nil "~a = ~a" (sksi-sql-identifier name)
                                   (cond (parameters?
                                          (unless (or (stringp value) (realp value))
                                            (error "~s cannot be an SQL value." value))
                                          (push value values)
                                          "?")
                                         (t (sksi-sql-literal value))))))
     (nreverse values))))

;;; ------------------------------------------------------------------
;;; The description of a source, read from the KB

(defun sksi-kb-values (predicate-name arg argnum value-argnum)
  "The values in place VALUE-ARGNUM of the facts of the predicate named
PREDICATE-NAME that have ARG in place ARGNUM, in any microtheory."
  (let ((predicate (find-constant predicate-name))
        (values nil))
    (when predicate
      (dolist (assertion (ignore-errors (with-every-mt-relevant (gather-predicate-extent-index predicate))))
        (let ((formula (ignore-errors (nart-expand (assertion-el-formula assertion)))))
          (when (and (consp formula) (equal arg (nth argnum formula)))
            (pushnew (nth value-argnum formula) values :test #'equal)))))
    (nreverse values)))

(defun sksi-kb-value (predicate-name ks)
  "The first value the KB gives KS by the binary predicate named PREDICATE-NAME, in any microtheory."
  (first (sksi-kb-values predicate-name ks 1 2)))

(defun sksi-kb-facts (predicate-name)
  (let ((predicate (find-constant predicate-name))
        (facts nil))
    (when predicate
      (dolist (assertion (ignore-errors (with-every-mt-relevant (gather-predicate-extent-index predicate))))
        (let ((formula (ignore-errors (nart-expand (assertion-el-formula assertion)))))
          (when (consp formula) (pushnew formula facts :test #'equal)))))
    (nreverse facts)))

(defun sksi-logical-value-p (object)
  (and (consp object) (eq (first object) #$TheLogicalFieldValueFn)))

(defun sksi-physical-value-p (object)
  (and (consp object) (eq (first object) #$ThePhysicalFieldValueFn)
       (stringp (third object))))

(defun sksi-source-description (ks)
  "A list of (MEANING-SENTENCE DECODINGS [CONDITION]) for KS, one for each
meaning sentence of each of its logical schemas (CONDITION for a conditional
one); DECODINGS is an alist from a logical
value term to the expression over the columns that gives it. And as a second
value the microtheories its content is seen from."
  (let ((state (list (assertion-count) (id-index-next-id *assertion-from-id*))))
    (unless (equal state (car *sksi-description-cache*))
      (setf *sksi-description-cache* (cons state (make-hash-table :test #'eq))))
    (let ((entry (gethash ks (cdr *sksi-description-cache*))))
      (unless entry
        (let* ((physical-schemas (sksi-kb-values "physicalSchemaSourceMap" ks 2 1))
               ;; the logical schemas named for the source, and those
               ;; of its physical schemas: (#$logicalPhysicalSchemaMap LS
               ;; PS), "the logical fields of LS encode the logical
               ;; content of the physical fields of PS"
               (logical-schemas
                 (remove-duplicates
                  (append (sksi-kb-values "logicalSchemaSourceMap" ks 2 1)
                          (loop for physical-schema in physical-schemas
                                append (sksi-kb-values "logicalPhysicalSchemaMap" physical-schema 2 1)))
                  :test #'equal :from-end t))
               (decoding-facts (sksi-kb-facts "fieldDecoding"))
               (encoding-facts (sksi-kb-facts "fieldEncoding"))
               (meaning-facts (sksi-kb-facts "meaningSentenceOfSchema"))
               (conditional-facts (sksi-kb-facts "conditionalMeaningSentenceOfSchema"))
               ;; code mappings: (#$usesMapping (#$PhysicalFieldFn PS "col") MAP)
               ;; and (#$codeMapping MAP CODE DENOTATION). An alist from a
               ;; column's name to its (CODE . DENOTATION) pairs.
               (mappings
                 (let ((code-facts (sksi-kb-facts "codeMapping"))
                       (field-fn (find-constant "PhysicalFieldFn")))
                   (loop for (nil field map) in (sksi-kb-facts "usesMapping")
                         when (and (consp field) (eq (first field) field-fn)
                                   (member (second field) physical-schemas :test #'equal)
                                   (stringp (third field)))
                           collect (cons (third field)
                                         (loop for (nil code-map code denotation) in code-facts
                                               when (equal code-map map)
                                                 collect (cons code denotation))))))
               ;; (#$temporalFieldNullMapsTo (#$PhysicalFieldFn PS "col") TIME):
               ;; an empty field of that column stands for TIME
               (null-times
                 (let ((field-fn (find-constant "PhysicalFieldFn")))
                   (loop for (nil field time) in (sksi-kb-facts "temporalFieldNullMapsTo")
                         when (and (consp field) (eq (first field) field-fn)
                                   (member (second field) physical-schemas :test #'equal)
                                   (stringp (third field)))
                           collect (cons (third field) time))))
               (meanings nil))
          (dolist (logical-schema logical-schemas)
            (let* ((decodings
                     (loop for (nil schema logical-value physical-schema expression) in decoding-facts
                           when (and (equal schema logical-schema)
                                     (member physical-schema physical-schemas :test #'equal)
                                     (sksi-logical-value-p logical-value))
                             collect (cons logical-value expression)))
                   ;; (#$fieldEncoding PS (#$ThePhysicalFieldValueFn PS "col") LS EXPR):
                   ;; the column's value from the logical values. Kept in the
                   ;; same list under a key no logical value equals.
                   (encodings
                     (loop for (nil physical-schema physical-value schema expression) in encoding-facts
                           when (and (equal schema logical-schema)
                                     (member physical-schema physical-schemas :test #'equal)
                                     (sksi-physical-value-p physical-value))
                             collect (cons (third physical-value) expression)))
                   (decodings (if encodings
                                  (append decodings (list (cons :encodings encodings)))
                                  decodings))
                   (decodings (if mappings
                                  (append decodings (list (cons :mappings mappings)))
                                  decodings))
                   (decodings (if null-times
                                  (append decodings (list (cons :null-times null-times)))
                                  decodings)))
              (loop for (nil schema sentence) in meaning-facts
                    do (when (and (equal schema logical-schema) (consp sentence))
                         (push (list sentence decodings) meanings)))
              ;; (#$schemaIsa LS COLLECTION): the objects the schema defines
              ;; are instances of COLLECTION. Its objects are the logical
              ;; values decoded as (#$SourceSchemaObjectFn KS LS id) or
              ;; (#$SchemaObjectFn LS id).
              ;; (#$schemaGenls LS COLLECTION): "an instantiation of SCHEMA
              ;; has COLLECTION as its #$genls", the same for a schema whose
              ;; objects are collections.
              (let ((collections (sksi-kb-values "schemaIsa" logical-schema 1 2))
                    (genls-collections (sksi-kb-values "schemaGenls" logical-schema 1 2)))
                (when (or collections genls-collections)
                  (loop for (logical-value . expression) in decodings
                        do (when (and (sksi-logical-value-p logical-value)
                                      (consp expression)
                                      (or (and (eq (first expression) (find-constant "SourceSchemaObjectFn"))
                                               (equal (third expression) logical-schema))
                                          (and (eq (first expression) (find-constant "SchemaObjectFn"))
                                               (equal (second expression) logical-schema))))
                             (dolist (collection collections)
                               (push (list (list #$isa logical-value collection) decodings) meanings))
                             (dolist (collection genls-collections)
                               (push (list (list #$genls logical-value collection) decodings) meanings))))))
              ;; (#$correspondingSKSIPredicate BASE SKSI-PRED LS): "within the
              ;; context of the logical schema LS, interpretations for the
              ;; predicate BASE-PRED can be obtained via looking at the
              ;; SKS-backed predicate SKSI-PRED": each meaning sentence of
              ;; SKSI-PRED in this schema is one of BASE too.
              (loop for fact in (sksi-kb-facts "correspondingSKSIPredicate")
                    do (when (and (= 4 (length fact))
                                  (equal (fourth fact) logical-schema)
                                  (fort-p (second fact)))
                         (loop for (nil schema sentence) in meaning-facts
                               do (when (and (equal schema logical-schema)
                                             (consp sentence)
                                             (equal (first sentence) (third fact)))
                                    (push (list (cons (second fact) (rest sentence)) decodings)
                                          meanings)))))
              ;; (#$conditionalMeaningSentenceOfSchema LS CONDITION LS SENTENCE):
              ;; SENTENCE holds for the rows for which CONDITION does. The
              ;; first schema may be written as a set of one.
              (loop for fact in conditional-facts
                    do (when (= 5 (length fact))
                         (destructuring-bind (condition-schema condition schema sentence) (rest fact)
                           (when (and (equal schema logical-schema)
                                      (consp sentence)
                                      (consp condition)
                                      (or (equal condition-schema logical-schema)
                                          (equal condition-schema (list #$TheSet logical-schema))))
                             (push (list sentence decodings condition) meanings)))))))
          (setf entry (list (nreverse meanings) (sksi-kb-values "contentMt" ks 1 2)
                            ;; the predicates the source knows the whole of
                            (remove-duplicates
                             (append
                              (loop for schema in logical-schemas
                                    append (sksi-kb-values "schemaCompleteExtentKnown" schema 1 2))
                              ;; (#$completeObjectSchema LS): every predicate
                              ;; of its meaning sentences (not #$isa)
                              (loop for schema in logical-schemas
                                    when (sksi-kb-values "completeObjectSchema" schema 1 0)
                                      append (remove #$isa
                                                     (append
                                                      (loop for (nil s sentence) in meaning-facts
                                                            when (and (equal s schema) (consp sentence))
                                                              collect (first sentence))
                                                      (loop for fact in conditional-facts
                                                            when (and (= 5 (length fact))
                                                                      (equal (fourth fact) schema)
                                                                      (consp (fifth fact)))
                                                              collect (first (fifth fact))))))
                              (loop for (nil schema sentence) in (sksi-kb-facts "contentSentenceOfSchema")
                                    when (and (member schema logical-schemas :test #'equal)
                                              (consp sentence) (= 2 (length sentence))
                                              (eq (first sentence) (find-constant "completeExtentEnumerable")))
                                      collect (second sentence)))))
                (gethash ks (cdr *sksi-description-cache*)) entry)))
      (values (first entry) (second entry) (third entry)))))

(defun sksi-source-visible? (ks)
  "Whether the content of KS is seen from the microtheory of the question:
from a content microtheory of KS, from one below it, or with every
microtheory in view."
  (multiple-value-bind (meanings content-mts) (sksi-source-description ks)
    (declare (ignore meanings))
    (and content-mts
         (some (lambda (content-mt) (ignore-errors (relevant-mt? content-mt))) content-mts)
         t)))

;;; ------------------------------------------------------------------
;;; From a row to sentences

(defvar *sksi-reifiable-cache* (cons nil nil)
  "The KB state and, for it, a table from a function to whether its terms are stored as NARTs.")

(defun sksi-reifiable-functor? (fort)
  (let ((state (list (assertion-count) (id-index-next-id *assertion-from-id*))))
    (unless (equal state (car *sksi-reifiable-cache*))
      (setf *sksi-reifiable-cache* (cons state (make-hash-table :test #'eq))))
    (multiple-value-bind (value found?) (gethash fort (cdr *sksi-reifiable-cache*))
      (if found?
          value
          (setf (gethash fort (cdr *sksi-reifiable-cache*))
                (and (ignore-errors (reifiable-functor? fort)) t))))))

(defun sksi-nart-substitute (sentence)
  "SENTENCE with each function term that is stored in the KB replaced by its
NART, as NART-SUBSTITUTE gives it. That function asks of every function term
whether its function is reifiable, by a walk of the hierarchy; for the rows
of a source that was two thirds of the time of a join. Here the answer is
remembered for each function until the KB changes, and a sentence with no
term of a reifiable function is given back as it is."
  (labels ((needs? (object)
             (and (consp object)
                  (or (and (fort-p (car object)) (sksi-reifiable-functor? (car object)))
                      (some #'needs? (and (listp (cdr object)) (listp (cdr (last object))) object))))))
    (if (some #'needs? (rest sentence))
        (or (ignore-errors (nart-substitute sentence)) sentence)
        sentence)))

(defvar *sksi-evaluating-cache* (cons nil nil)
  "The KB state and, for it, a table from a function to whether its terms are worked out.")

(defun sksi-evaluating-function? (fort)
  "Whether FORT is a function whose terms are worked out: evaluatable, with
an evaluation function that is defined. #$SourceSchemaObjectFn and
#$SchemaObjectFn are evaluatable by the KB's word, but the function it names
for them is not defined (nor on the OpenCyc server): such a term stands for
the object as it is written."
  (and (fort-p fort)
       ;; remembered until the KB changes: it is asked for every term of
       ;; every row that is made into a sentence, and the answer walks the
       ;; hierarchy
       (let ((state (list (assertion-count) (id-index-next-id *assertion-from-id*))))
         (unless (equal state (car *sksi-evaluating-cache*))
           (setf *sksi-evaluating-cache* (cons state (make-hash-table :test #'eq))))
         (multiple-value-bind (value found?) (gethash fort (cdr *sksi-evaluating-cache*))
           (if found?
               value
               (setf (gethash fort (cdr *sksi-evaluating-cache*))
                     (and (ignore-errors (evaluatable-function-p fort))
                          (let ((function (ignore-errors (evaluation-function fort))))
                            (and function (symbolp function) (fboundp function) t)))))))))

(defun sksi-evaluate (term)
  "TERM with every evaluatable function term in it worked out, the innermost first."
  (if (consp term)
      (let ((inner (mapcar #'sksi-evaluate term)))
        (if (sksi-evaluating-function? (first inner))
            (multiple-value-bind (value valid?) (ignore-errors (cyc-evaluate inner))
              (cond ((and valid? (not (null value))) value)
                    ;; a column that should hold a date and does not: the
                    ;; row says nothing through it
                    ((eq (first inner) #$SKSIDateDecodeFn)
                     (throw :sksi-missing :missing))
                    (t inner)))
            inner))
      term))

;;; Dates. A column holds a date as text ("1969-07-20"); the KB's function
;;; for reading it is (#$SKSIDateDecodeFn <field> TEMPLATE), "an
;;; SKSI-specific version of #$DateFromStringFn", whose #$evaluationDefn it
;;; names SKSI-DATE-DECODE (not defined on the OpenCyc server). TEMPLATE is
;;; one of #$DateDecodeStringFn's ("YYYY-MM-DD", "MM/DD/YYYY HH:MM:SS").
;;; A question that fixes the date narrows what is fetched only when the KB
;;; has the way back, (#$fieldEncoding PS <field> LS (#$DateEncodeStringFn
;;; TEMPLATE <logical value>)): the column may hold more than the template
;;; reads (a timestamp read as a day), and then no text equals it.

(define-date-function sksi-date-decode (value template)
  (unless (clyc-extension-enabled? :sksi) (throw-unevaluatable))
  ;; a column of whole numbers (19690720, or a year) is read by its digits
  (when (integerp value) (setf value (princ-to-string value)))
  (cond ((stringp value)
         (let* ((template (evaluation-string template))
                ;; a store may give more than the template reads: a
                ;; timestamp for a day, fractions of a second, a time zone
                (string (if (> (length value) (length template))
                            (subseq value 0 (length template))
                            value)))
           (cyc-date-decode-string template string)))
        ;; already a date (what #$temporalFieldNullMapsTo put there)
        ((or (consp value) (fort-p value)) value)
        (t (throw-unevaluatable))))

(defun sksi-decode (expression row)
  "EXPRESSION with each (#$ThePhysicalFieldValueFn PS \"column\") replaced by
the value of that column in ROW, then evaluated. :MISSING is thrown when ROW
has no such column."
  (labels ((walk (object)
             (cond ((sksi-physical-value-p object)
                    (let ((cell (assoc (third object) row :test #'string=)))
                      ;; an empty field says nothing: no sentence is made from it
                      (if (and cell (not (equal (cdr cell) "")))
                          (cdr cell)
                          (throw :sksi-missing :missing))))
                   ((consp object) (cons (walk (car object)) (walk (cdr object))))
                   (t object))))
    (sksi-evaluate (walk expression))))

(defun sksi-match (pattern value variable? bindings)
  "BINDINGS extended so that PATTERN, in which a subterm satisfying VARIABLE?
stands for anything, equals VALUE; :FAIL when it cannot."
  (cond ((eq bindings :fail) :fail)
        ((funcall variable? pattern)
         (let ((cell (assoc pattern bindings :test #'equal)))
           (cond ((null cell) (acons pattern value bindings))
                 ((sksi-values-equal? (cdr cell) value) bindings)
                 (t :fail))))
        ((and (consp pattern) (consp value))
         (sksi-match (cdr pattern) (cdr value) variable?
                     (sksi-match (car pattern) (car value) variable? bindings)))
        ((sksi-values-equal? pattern value) bindings)
        (t :fail)))

;;; (#$sksiModulesDoomedUnlessArgBound LOGICAL-VALUE MEANING-ASSERTION): "any
;;; SKSI module for the meaning sentence predicate ... that allows the
;;; argument position occupied by [LOGICAL-VALUE] to be unbound is doomed".
;;; A literal that leaves that place open is not answered from the source.
(defvar *sksi-doomed-cache* (cons nil nil)
  "The KB state and, for it, the list of (LOGICAL-VALUE . MEANING-SENTENCE) that must be bound.")

(defun sksi-doomed-values ()
  (let ((state (list (assertion-count) (id-index-next-id *assertion-from-id*))))
    (unless (equal state (car *sksi-doomed-cache*))
      (setf *sksi-doomed-cache*
            (cons state
                  (loop for fact in (sksi-kb-facts "sksiModulesDoomedUnlessArgBound")
                        for of = (third fact)
                        for formula = (cond ((assertion-p of)
                                             (ignore-errors (nart-expand (assertion-el-formula of))))
                                            ((consp of) of))
                        for inner = (if (and (consp formula) (eq (first formula) #$ist))
                                        (third formula)
                                        formula)
                        when (and (= 3 (length fact)) (consp inner) (consp (car (last inner))))
                          collect (cons (second fact) (car (last inner)))))))
    (cdr *sksi-doomed-cache*)))

(defun sksi-tree-has? (item tree)
  (or (equal item tree)
      (and (consp tree)
           (or (sksi-tree-has? item (car tree)) (sksi-tree-has? item (cdr tree))))))

(defun sksi-doomed-unbound? (asent sentence)
  "Whether ASENT leaves open a place of the meaning SENTENCE that the KB says must be bound."
  (let ((doomed (sksi-doomed-values)))
    (and doomed
         (= (length asent) (length sentence))
         (loop for pattern in (rest sentence)
               for arg in (rest asent)
                 thereis (and (not (fully-bound-p arg))
                              (some (lambda (entry)
                                      (and (equal (cdr entry) sentence)
                                           (sksi-tree-has? (car entry) pattern)))
                                    doomed))))))

(defun sksi-doomed-preference (asent bindable-vars strategic-context)
  "The preference of a literal as it stands: :DISALLOWED when the active
sources answer its predicate only by meaning sentences that have a place
the KB says must be bound and ASENT leaves open, so that in a conjunction
another literal binds it first. NIL (no opinion) otherwise."
  (declare (ignore bindable-vars strategic-context))
  (and (clyc-extension-enabled? :sksi)
       *sksi-sources*
       (not *sksi-suppress?*)
       (sksi-doomed-values)
       (let ((doomed? nil))
         (dolist (source *sksi-sources*)
           (when (sksi-source-active? source)
             (loop for (sentence) in (ignore-errors (sksi-source-description (sksi-source-ks source)))
                   do (when (and (eq (first sentence) (first asent))
                                 (= (length sentence) (length asent)))
                        (if (sksi-doomed-unbound? asent sentence)
                            (setf doomed? t)
                            (return-from sksi-doomed-preference nil))))))
         (and doomed? :disallowed))))

(defun sksi-column-constraints (asent sentence decodings)
  "What the bound arguments of ASENT say about the columns: a list of (COLUMN
. VALUE), found by reading SENTENCE's arguments and then the decodings
backwards where they can be read so (an expression that is evaluated cannot;
such an argument is tested after the rows are fetched). :FAIL when ASENT
cannot be a case of SENTENCE at all."
  (let ((logical nil)
        ;; a stored function term (a NART) is matched as it is written
        (asent (or (ignore-errors (nart-expand asent)) asent)))
    (when (sksi-doomed-unbound? asent sentence)
      (return-from sksi-column-constraints :fail))
    ;; the logical values the bound arguments fix
    (loop for pattern in sentence
          for value in asent
          do (when (fully-bound-p value)
               (if (some-tree-find-if #'sksi-logical-value-p pattern)
                   (let ((matched (sksi-match pattern value #'sksi-logical-value-p logical)))
                     (unless (eq matched :fail)
                       (setf logical matched)))
                   (unless (sksi-values-equal? pattern value)
                     (return-from sksi-column-constraints :fail)))))
    ;; and from them the columns
    (let ((columns nil))
      (loop for (logical-value . value) in logical
            do (let ((expression (cdr (assoc logical-value decodings :test #'equal))))
                 (when (and expression (not (sksi-evaluated-expression? expression)))
                   (let ((matched (sksi-match expression value #'sksi-physical-value-p nil)))
                     (unless (eq matched :fail)
                       (loop for (physical . value) in matched
                             do (multiple-value-bind (column-value found?)
                                    (sksi-code-for (third physical) value decodings)
                                  ;; a coded column asked for what no code denotes
                                  (unless found? (return-from sksi-column-constraints :fail))
                                  (when (or (stringp column-value) (numberp column-value))
                                    (pushnew (cons (third physical) column-value) columns
                                             :test #'equal)))))))))
      ;; a column the KB gives an encoding for: its value reckoned from the
      ;; logical values, when all those the expression names are fixed. This
      ;; is how an argument whose decoding is evaluated (and so cannot be
      ;; read backwards) still narrows what is fetched.
      (loop for (column . expression) in (cdr (assoc :encodings decodings))
            do (unless (assoc column columns :test #'string=)
                 (let ((value
                         (catch :sksi-missing
                           (labels ((walk (object)
                                      (cond ((sksi-logical-value-p object)
                                             (let ((cell (assoc object logical :test #'equal)))
                                               (if cell (cdr cell) (throw :sksi-missing :missing))))
                                            ((consp object) (cons (walk (car object)) (walk (cdr object))))
                                            (t object))))
                             (ignore-errors (sksi-evaluate (walk expression)))))))
                   (when (or (stringp value) (numberp value))
                     (push (cons column (if (numberp value) (sksi-normal-number value) value)) columns)))))
      columns)))

(defun some-tree-find-if (test tree)
  (cond ((funcall test tree) t)
        ((consp tree) (or (some-tree-find-if test (car tree))
                          (some-tree-find-if test (cdr tree))))
        (t nil)))

(defun sksi-evaluated-expression? (expression)
  "Whether EXPRESSION has an evaluatable function in it, so that its value
does not show how it was made."
  (cond ((consp expression)
         (or (sksi-evaluating-function? (first expression))
             (some #'sksi-evaluated-expression? (rest expression))))
        (t nil)))

(defun sksi-ground (form decodings row)
  "FORM with every logical value replaced by its value in ROW; :MISSING when
one has no decoding or a column it needs is empty or absent."
  (catch :sksi-missing
    (let* ((mappings (cdr (assoc :mappings decodings)))
           (null-times (cdr (assoc :null-times decodings)))
           ;; an empty field of a column with #$temporalFieldNullMapsTo
           (row (if null-times
                    (loop for cell in row
                          for time = (and (or (null (cdr cell)) (equal (cdr cell) ""))
                                          (assoc (car cell) null-times :test #'string=))
                          collect (if time (cons (car cell) (cdr time)) cell))
                    row))
           ;; a column with a code mapping: its value is what the code
           ;; denotes; a code the mapping does not have says nothing
           (row (if mappings
                    (loop for cell in row
                          for mapping = (assoc (car cell) mappings :test #'string=)
                          if mapping
                            append (let ((pair (assoc (cdr cell) (cdr mapping) :test #'sksi-values-equal?)))
                                     (and pair (list (cons (car cell) (cdr pair)))))
                          else collect cell)
                    row)))
     (labels ((walk (object)
               (cond ((sksi-logical-value-p object)
                      (let ((cell (assoc object decodings :test #'equal)))
                        (if cell
                            (sksi-decode (cdr cell) row)
                            (throw :sksi-missing :missing))))
                     ((consp object)
                      (cons (walk (car object)) (walk (cdr object))))
                     (t object))))
      (walk form)))))

(defun sksi-code-for (column value decodings)
  "Two values: what the column COLUMN holds for VALUE, and whether there is
such a thing. A column with a code mapping holds the code that denotes VALUE
(none: nothing); any other holds VALUE itself."
  (let ((mapping (assoc column (cdr (assoc :mappings decodings)) :test #'string=)))
    (if mapping
        (let ((pair (rassoc value (cdr mapping) :test #'sksi-values-equal?)))
          (if pair (values (car pair) t) (values nil nil)))
        (values value t))))

(defun sksi-condition-conjuncts (condition)
  (cond ((null condition) nil)
        ((and (consp condition) (eq (first condition) #$and))
         (mapcan #'sksi-condition-conjuncts (copy-list (rest condition))))
        (t (list condition))))

(defun sksi-condition-constraints (condition decodings)
  "The column values CONDITION fixes: from each conjunct (#$equals LOGICAL-VALUE
VALUE), either way round, whose logical value is a column as it stands."
  (let ((constraints nil))
    (dolist (conjunct (sksi-condition-conjuncts condition))
      (when (and (consp conjunct) (eq (first conjunct) #$equals) (= 3 (length conjunct)))
        (destructuring-bind (a b) (rest conjunct)
          (when (sksi-logical-value-p b) (rotatef a b))
          (let ((expression (and (sksi-logical-value-p a)
                                 (cdr (assoc a decodings :test #'equal)))))
            (when (sksi-physical-value-p expression)
              (multiple-value-bind (column-value found?)
                  (sksi-code-for (third expression) b decodings)
                (when (and found? (or (stringp column-value) (numberp column-value)))
                  (push (cons (third expression) column-value) constraints))))))))
    (nreverse constraints)))

(defvar *sksi-condition-depth* 0
  "How many conditions of meaning sentences are being asked inside one another.")

(defun sksi-condition-holds? (condition decodings row cache)
  "Whether CONDITION is true of ROW. An #$equals between two values is
compared here; anything else is asked as a question in the microtheory in
view, once for each different sentence (CACHE)."
  (dolist (conjunct (sksi-condition-conjuncts condition) t)
    (let ((ground (sksi-ground conjunct decodings row)))
      (unless (and (consp ground)
                   (if (and (eq (first ground) #$equals) (= 3 (length ground))
                            (atom (second ground)) (atom (third ground)))
                       (sksi-values-equal? (second ground) (third ground))
                       (multiple-value-bind (answer found?) (gethash ground cache)
                         (if found?
                             answer
                             (setf (gethash ground cache)
                                   (and (< *sksi-condition-depth* 3)
                                        (let ((*sksi-condition-depth* (1+ *sksi-condition-depth*))
                                              (*currently-active-problem* nil)
                                              (*currently-executing-tactic* nil))
                                          (ignore-errors (removal-ask ground *mt*)))
                                        t))))))
        (return nil)))))

(defun sksi-sentences-for (asent)
  "The ground sentences that the active, visible sources give for the
literal ASENT, each with the source it came from: a list of (SENTENCE . KS)."
  (let ((results nil)
        (seen (make-hash-table :test #'equal))
        (conditions (make-hash-table :test #'equal)))
    (dolist (source *sksi-sources*)
      (when (and (sksi-source-active? source)
                 (or (null *sksi-only-source*) (eq *sksi-only-source* (sksi-source-ks source)))
                 (sksi-source-visible? (sksi-source-ks source)))
        (loop for (sentence decodings condition) in (sksi-source-description (sksi-source-ks source))
              do (when (and (eq (first sentence) (first asent))
                            (= (length sentence) (length asent)))
                   (let ((constraints (sksi-column-constraints asent sentence decodings)))
                     (unless (eq constraints :fail)
                       (dolist (row (sksi-source-matching-rows
                                     source
                                     (union constraints
                                            (sksi-condition-constraints condition decodings)
                                            :test #'equal)))
                         (let ((ground (sksi-ground sentence decodings row)))
                           (when (and (consp ground)
                                      (not (gethash ground seen))
                                      (or (null condition)
                                          (sksi-condition-holds? condition decodings row conditions)))
                             (setf (gethash ground seen) t)
                             ;; a function term the KB has stored is given
                             ;; as the stored term, so that it meets the
                             ;; facts about it
                             (push (cons (sksi-nart-substitute ground)
                                         (sksi-source-ks source))
                                   results))))))))))
    (nreverse results)))

;;; ------------------------------------------------------------------
;;; The removal module

(defun sksi-predicates ()
  "The predicates of the meaning sentences of the active sources."
  (let ((predicates nil))
    (dolist (source *sksi-sources*)
      (when (sksi-source-active? source)
        (loop for (sentence) in (ignore-errors (sksi-source-description (sksi-source-ks source)))
              do (pushnew (first sentence) predicates))))
    predicates))

(defun removal-clyc-sksi-pos-required (asent &optional sense)
  (declare (ignore sense))
  (and (clyc-extension-enabled? :sksi)
       *sksi-sources*
       (not *sksi-suppress?*)
       (member (atomic-sentence-predicate asent) (sksi-predicates))
       t))

(defvar *sksi-only-cache* (cons nil nil)
  "The KB state and, for it, a table from a predicate to whether it is an #$SKSIOnlyPredicate.")

(defun sksi-only-predicate? (predicate)
  "Whether PREDICATE is an #$SKSIOnlyPredicate; remembered until the KB
changes (the question is put for every literal of every join over a source,
and walking the hierarchy each time was most of such a join's time)."
  (let ((state (list (assertion-count) (id-index-next-id *assertion-from-id*))))
    (unless (equal state (car *sksi-only-cache*))
      (setf *sksi-only-cache* (cons state (make-hash-table :test #'eq))))
    (multiple-value-bind (value found?) (gethash predicate (cdr *sksi-only-cache*))
      (if found?
          value
          (setf (gethash predicate (cdr *sksi-only-cache*))
                (let ((collection (find-constant "SKSIOnlyPredicate")))
                  (and collection
                       (ignore-errors (with-every-mt-relevant (isa? predicate collection)))
                       t)))))))

(defun removal-clyc-sksi-only-exclusive (asent &optional sense)
  (declare (ignore sense))
  (let ((predicate (atomic-sentence-predicate asent)))
    (and (fort-p predicate)
         (removal-clyc-sksi-pos-required asent)
         (sksi-only-predicate? predicate))))

(defparameter *sksi-function-source-cost* '(10 . 1000)
  "What a question to a source behind a function is taken to cost: with a
column fixed, and with none. The function is not called to find out.")

(defparameter *sksi-cost-ceiling* 19999
  "The most a question to the sources is said to cost. The engine does not
run a tactic whose productivity (100 times its cost) is over the question's
productivity limit, 2,000,000 unless the question sets one, and says nothing
of it; a table of 20,000 rows or more would then give no answer at all to an
open question, where *SKSI-MAX-ROWS* is the limit meant for that.")

;;; (#$resultSetCardinality PS SELECT-SET WHERE-SET NUM): "NUM is the average
;;; cardinality of the result set returned from a query in which the fields
;;; in SELECT_SET [are] left unbound and the fields of WHERE_SET are bound".
;;; Used for a source whose rows are not here, where a question with columns
;;; fixed would otherwise cost a guess. A field is (#$PhysicalFieldFn PS
;;; "col"); the sets are #$TheSet terms.
(defun sksi-kb-cardinality (ks columns)
  "The KB's figure for a question to KS that fixes exactly COLUMNS, or NIL."
  (let ((schemas (sksi-kb-values "physicalSchemaSourceMap" ks 2 1))
        (field-fn (find-constant "PhysicalFieldFn")))
    (flet ((names (set)
             ;; the column names of a (#$TheSet FIELD ...), or :NONE
             (if (and (consp set) (eq (first set) #$TheSet)
                      (every (lambda (field)
                               (and (consp field) (eq (first field) field-fn) (stringp (third field))))
                             (rest set)))
                 (mapcar #'third (rest set))
                 :none)))
      (loop for fact in (sksi-kb-facts "resultSetCardinality")
            do (when (and (= 5 (length fact))
                          (member (second fact) schemas :test #'equal)
                          (integerp (fifth fact)) (not (minusp (fifth fact))))
                 (let ((where (names (fourth fact))))
                   (when (and (listp where)
                              (= (length where) (length columns))
                              (null (set-exclusive-or where columns :test #'string=)))
                     (return (fifth fact)))))))))

(defun sksi-cost-estimate (asent)
  "About how many sentences the sources give for ASENT. A source behind a
function is not asked (it would be asked again for the answer)."
  (let ((total 0))
    (dolist (source *sksi-sources*)
      (when (and (sksi-source-active? source)
                 (sksi-source-visible? (sksi-source-ks source)))
        (loop for (sentence decodings condition) in (sksi-source-description (sksi-source-ks source))
              do (when (and (eq (first sentence) (first asent))
                            (= (length sentence) (length asent)))
                   (let ((constraints (sksi-column-constraints asent sentence decodings)))
                     (unless (eq constraints :fail)
                       (setf constraints (union constraints
                                                (sksi-condition-constraints condition decodings)
                                                :test #'equal))
                       (incf total
                             (if (member (sksi-source-driver source)
                                         '(:function :sqlite :postgresql :mysql :sparql))
                                 (if constraints
                                     ;; the KB's own figure for these fixed
                                     ;; columns (#$resultSetCardinality), or a guess
                                     (or (sksi-kb-cardinality (sksi-source-ks source)
                                                              (mapcar #'car constraints))
                                         (car *sksi-function-source-cost*))
                                     ;; the whole table: the KB's count of
                                     ;; its rows (#$rowCount-SKS) if it has one
                                     (let ((count (sksi-kb-value "rowCount-SKS" (sksi-source-ks source))))
                                       (cond ((and (integerp count) (plusp count)) count)
                                             ;; or what the database says now
                                             ((and (member (sksi-source-driver source)
                                                           '(:sqlite :postgresql :mysql))
                                                   (sksi-db-table-count source)))
                                             (t (cdr *sksi-function-source-cost*)))))
                                 (length (sksi-source-matching-rows source constraints))))))))))
    (min total *sksi-cost-ceiling*)))

(defun removal-clyc-sksi-pos-cost (asent &optional sense)
  (declare (ignore sense))
  (max 1 (or (ignore-errors (sksi-cost-estimate asent)) 1)))

(defun removal-clyc-sksi-pos-expand (asent &optional sense)
  (declare (ignore sense))
  (loop for (sentence . ks) in (sksi-sentences-for asent)
        do (multiple-value-bind (v-bindings unify-justification) (term-unify asent sentence t t)
             (when v-bindings
               (removal-add-node (make-hl-support :opaque sentence)
                                 v-bindings
                                 (append unify-justification
                                         ;; the facts that tie the source to
                                         ;; where it is seen from
                                         (sksi-source-supports ks))))))
  nil)

(defun removal-clyc-sksi-sentence-required (asent &optional sense)
  (declare (ignore sense))
  (let ((sentence (atomic-sentence-arg1 asent)))
    (and (clyc-extension-enabled? :sksi)
         *sksi-sources*
         (consp sentence)
         (member (first sentence) (sksi-predicates))
         t)))

(defun removal-clyc-sksi-sentence-expand (asent &optional sense)
  "(#$sksiSentence SENTENCE): SENTENCE as a source gives it, and not as the KB does."
  (declare (ignore sense))
  (loop for (sentence . ks) in (sksi-sentences-for (atomic-sentence-arg1 asent))
        do (let ((answer (list #$sksiSentence sentence)))
             (multiple-value-bind (v-bindings unify-justification) (term-unify asent answer t t)
               (when v-bindings
                 (removal-add-node (make-hl-support :opaque answer)
                                   v-bindings
                                   (append unify-justification (sksi-source-supports ks)))))))
  nil)

(defun sksi-sentence-source (asent)
  "For (#$sourceSentence KS S) and (#$sourceUnknownSentence KS S): the
registered, active source KS, or NIL."
  (let ((source (and (clyc-extension-enabled? :sksi)
                     (not *sksi-suppress?*)
                     (sksi-find-source (atomic-sentence-arg1 asent)))))
    (and source (sksi-source-active? source) source)))

(defun removal-clyc-sksi-source-sentence-required (asent &optional sense)
  (declare (ignore sense))
  (and (sksi-sentence-source asent)
       (consp (atomic-sentence-arg2 asent))
       t))

(defun removal-clyc-sksi-source-sentence-expand (asent &optional sense)
  "(#$sourceSentence KS S): S as the source KS gives it."
  (declare (ignore sense))
  (let ((ks (atomic-sentence-arg1 asent)))
    (loop for (sentence . nil) in (let ((*sksi-only-source* ks))
                                    (sksi-sentences-for (atomic-sentence-arg2 asent)))
          do (let ((answer (list #$sourceSentence ks sentence)))
               (multiple-value-bind (v-bindings unify-justification) (term-unify asent answer t t)
                 (when v-bindings
                   (removal-add-node (make-hl-support :opaque answer) v-bindings
                                     (append unify-justification (sksi-source-supports ks))))))))
  nil)

;;; Rows as they are, without their meaning. (#$fieldValue INDEXICAL VALUE):
;;; "the value of the physical field referred to by INDEXICAL is VALUE in
;;; some row of some knowledge source in which the physical field is
;;; defined"; (#$rowInSourceClaims SOURCE SENTENCE): "SENTENCE is a CycL
;;; representation of one or more of the physical field values in some row
;;; of SOURCE", one #$fieldValue or a conjunction of them. INDEXICAL is
;;; (#$ThePhysicalFieldValueFn PS "col"). An empty field is no value.
(defun sksi-field-claims (sentence)
  "The (#$fieldValue (#$ThePhysicalFieldValueFn PS \"col\") VALUE) literals
SENTENCE is made of, each with the term expanded, or :NONE."
  (let* ((sentence (or (ignore-errors (nart-expand sentence)) sentence))
         (literals (cond ((and (consp sentence) (eq (first sentence) #$and)) (rest sentence))
                         ((consp sentence) (list sentence)))))
    (if (and literals
             (every (lambda (literal)
                      (and (consp literal) (= 3 (length literal))
                           (eq (first literal) (find-constant "fieldValue"))
                           (sksi-physical-value-p (second literal))
                           (= 3 (length (second literal)))))
                    literals))
        literals
        :none)))

(defun sksi-row-claims (claims &optional only-ks)
  "For each row of each active source in view that has the columns CLAIMS
name (of the one source ONLY-KS when given): (KS . GROUND-CLAIMS), the
claims with the row's values."
  (let ((results nil) (seen (make-hash-table :test #'equal)))
    (dolist (source *sksi-sources*)
      (let ((ks (sksi-source-ks source)))
        (when (and (sksi-source-active? source)
                   (or (null only-ks) (eq ks only-ks))
                   (sksi-source-visible? ks))
          (let ((schemas (sksi-kb-values "physicalSchemaSourceMap" ks 2 1))
                (columns (ignore-errors (sksi-source-column-names source))))
            (when (every (lambda (claim)
                           (and (member (second (second claim)) schemas :test #'equal)
                                (member (third (second claim)) columns :test #'string=)))
                         claims)
              (let ((constraints (loop for claim in claims
                                       when (fully-bound-p (third claim))
                                         collect (cons (third (second claim)) (third claim)))))
                (when (every (lambda (constraint) (atom (cdr constraint))) constraints)
                  (dolist (row (sksi-source-matching-rows
                                source (remove-duplicates constraints :test #'equal)))
                    (let ((ground
                            (loop for claim in claims
                                  for value = (cdr (assoc (third (second claim)) row :test #'string=))
                                  if (or (null value) (equal value ""))
                                    do (return nil)
                                  collect (list (first claim) (second claim) value))))
                      (when (and ground (not (gethash (cons ks ground) seen)))
                        (setf (gethash (cons ks ground) seen) t)
                        (push (cons ks ground) results)))))))))))
    (nreverse results)))

(defun sksi-claims-sentence (pattern ground)
  "GROUND in the shape of the sentence PATTERN: one literal or a conjunction."
  (if (and (consp pattern) (eq (first pattern) #$and))
      (cons #$and ground)
      (first ground)))

(defun removal-clyc-sksi-row-claims-required (asent &optional sense)
  (declare (ignore sense))
  (and (sksi-sentence-source asent)
       (listp (sksi-field-claims (atomic-sentence-arg2 asent)))
       t))

(defun removal-clyc-sksi-row-claims-expand (asent &optional sense)
  "(#$rowInSourceClaims KS S): S with the values of each row of the source KS."
  (declare (ignore sense))
  (let* ((ks (atomic-sentence-arg1 asent))
         (pattern (or (ignore-errors (nart-expand (atomic-sentence-arg2 asent)))
                      (atomic-sentence-arg2 asent)))
         (claims (sksi-field-claims pattern)))
    (when (listp claims)
      (loop for (nil . ground) in (sksi-row-claims claims ks)
            do (let ((answer (list (atomic-sentence-predicate asent) ks
                                   (sksi-claims-sentence pattern ground))))
                 (multiple-value-bind (v-bindings unify-justification)
                     (term-unify (list (atomic-sentence-predicate asent) ks pattern) answer t t)
                   (when v-bindings
                     (removal-add-node (make-hl-support :opaque answer) v-bindings
                                       (append unify-justification (sksi-source-supports ks)))))))))
  nil)

(defun removal-clyc-sksi-field-value-required (asent &optional sense)
  (declare (ignore sense))
  (and (clyc-extension-enabled? :sksi)
       *sksi-sources*
       (not *sksi-suppress?*)
       (listp (sksi-field-claims asent))
       t))

(defun removal-clyc-sksi-field-value-expand (asent &optional sense)
  "(#$fieldValue INDEXICAL VALUE): the values of that column in the rows of the active sources in view."
  (declare (ignore sense))
  (let* ((pattern (or (ignore-errors (nart-expand asent)) asent))
         (claims (sksi-field-claims pattern)))
    (when (listp claims)
      (let ((seen (make-hash-table :test #'equal)))
        (loop for (ks . ground) in (sksi-row-claims claims)
              do (let ((answer (first ground)))
                   (unless (gethash answer seen)
                     (setf (gethash answer seen) t)
                     (multiple-value-bind (v-bindings unify-justification) (term-unify pattern answer t t)
                       (when v-bindings
                         (removal-add-node (make-hl-support :opaque answer) v-bindings
                                           (append unify-justification (sksi-source-supports ks)))))))))))
  nil)

(defun sksi-sentence-unknown? (sentence)
  "T when the sources in view could say SENTENCE (one of them has a meaning
sentence of its predicate) and none does. NIL when it is no question for a
source at all."
  ;; (#$thereExists ?X S) asks whether S is said for any ?X
  (loop while (and (consp sentence) (eq (first sentence) #$thereExists) (= 3 (length sentence)))
        do (setf sentence (third sentence)))
  ;; a variable written by name stands for anything, as one of the engine's does
  (let ((names nil))
    (labels ((walk (object)
               (cond ((el-var? object) (pushnew object names))
                     ((consp object) (walk (car object)) (walk (cdr object))))))
      (walk sentence))
    (when names
      (setf sentence (sublis (loop for name in names
                                   for id from 80
                                   collect (cons name (find-variable-by-id id)))
                             sentence))))
  (and (consp sentence)
       (member (first sentence) (sksi-predicates-in-view))
       (notany (lambda (found) (term-unify sentence (car found) t t))
               (sksi-sentences-for sentence))))

(defun sksi-predicates-in-view ()
  (let ((predicates nil))
    (dolist (source *sksi-sources*)
      (when (and (sksi-source-active? source)
                 (or (null *sksi-only-source*) (eq *sksi-only-source* (sksi-source-ks source)))
                 (ignore-errors (sksi-source-visible? (sksi-source-ks source))))
        (loop for (sentence) in (ignore-errors (sksi-source-description (sksi-source-ks source)))
              do (pushnew (first sentence) predicates))))
    predicates))

(defun sksi-closed-but-for-quantified? (sentence)
  "T when SENTENCE has no variable but those a #$thereExists around it binds.
An unknown-sentence literal is answered only then: with a variable still to
be bound by another literal of the question, nothing can be said yet."
  (let ((quantified nil))
    (loop while (and (consp sentence) (eq (first sentence) #$thereExists) (= 3 (length sentence)))
          do (push (second sentence) quantified)
             (setf sentence (third sentence)))
    (labels ((closed? (object)
               (cond ((consp object) (and (closed? (car object)) (closed? (cdr object))))
                     ((or (el-var? object) (variable-p object))
                      (and (member object quantified) t))
                     (t t))))
      (closed? sentence))))

(defun removal-clyc-sksi-unknown-required (asent &optional sense)
  (declare (ignore sense))
  (and (clyc-extension-enabled? :sksi) *sksi-sources* (not *sksi-suppress?*)
       (consp (atomic-sentence-arg1 asent))
       (sksi-closed-but-for-quantified? (atomic-sentence-arg1 asent))
       t))

(defun removal-clyc-sksi-source-unknown-required (asent &optional sense)
  (declare (ignore sense))
  (and (sksi-sentence-source asent)
       (consp (atomic-sentence-arg2 asent))
       (sksi-closed-but-for-quantified? (atomic-sentence-arg2 asent))
       t))

(defun removal-clyc-sksi-registered-required (asent &optional sense)
  (declare (ignore asent sense))
  (and (clyc-extension-enabled? :sksi) t))

(defun removal-clyc-sksi-registered-expand (asent &optional sense)
  (declare (ignore sense))
  (dolist (source (reverse *sksi-sources*))
    (let ((sentence (list #$sksRegistered (sksi-source-ks source))))
      (multiple-value-bind (v-bindings unify-justification) (term-unify asent sentence t t)
        (when v-bindings
          (removal-add-node (make-hl-support :opaque sentence) v-bindings unify-justification)))))
  nil)

(defun removal-clyc-sksi-unknown-expand (asent &optional sense)
  "(#$sksiUnknownSentence S): the sources could say S and none does."
  (declare (ignore sense))
  (when (sksi-sentence-unknown? (atomic-sentence-arg1 asent))
    (removal-add-node (make-hl-support :opaque asent) nil nil))
  nil)

(defun removal-clyc-sksi-source-unknown-expand (asent &optional sense)
  "(#$sourceUnknownSentence KS S): the source KS could say S and does not."
  (declare (ignore sense))
  (when (let ((*sksi-only-source* (atomic-sentence-arg1 asent)))
          (sksi-sentence-unknown? (atomic-sentence-arg2 asent)))
    (removal-add-node (make-hl-support :opaque asent) nil
                      (sksi-source-supports (atomic-sentence-arg1 asent))))
  nil)

;;; What a source knows the whole of: (#$schemaCompleteExtentKnown LS P), or
;;; (#$contentSentenceOfSchema LS (#$completeExtentEnumerable P)). A closed
;;; sentence of P that neither the sources nor the KB give is then false.

(defun sksi-complete-predicate? (predicate)
  (some (lambda (source)
          (and (sksi-source-active? source)
               (ignore-errors (sksi-source-visible? (sksi-source-ks source)))
               (member predicate (nth-value 2 (sksi-source-description (sksi-source-ks source))))))
        *sksi-sources*))

(defun removal-clyc-sksi-neg-required (asent &optional sense)
  (declare (ignore sense))
  (and (clyc-extension-enabled? :sksi)
       *sksi-sources*
       (not *sksi-suppress?*)
       (fully-bound-p asent)
       (ignore-errors (sksi-complete-predicate? (atomic-sentence-predicate asent)))
       t))

(defun removal-clyc-sksi-neg-expand (asent &optional sense)
  (declare (ignore sense))
  (unless (or (sksi-sentences-for asent)
              (let ((*currently-active-problem* nil)
                    (*currently-executing-tactic* nil)
                    (*sksi-suppress?* t))
                (ignore-errors (removal-ask asent *mt*))))
    (removal-add-node (make-hl-support :opaque (list #$not asent)) nil nil))
  nil)

(defun sksi-source-supports (ks)
  (let ((predicate (find-constant "contentMt")))
    (and predicate
         (remove-if-not (lambda (assertion)
                          (eq ks (ignore-errors (gaf-arg1 assertion))))
                        (ignore-errors (with-every-mt-relevant (gather-predicate-extent-index predicate)))))))

(toplevel
  ;; (#$sksiModulesDoomedUnlessArgBound VALUE MEANING): the literal waits
  ;; until another has bound that place
  (inference-preference-module :clyc-sksi-doomed-unless-bound-pos
    (list :sense :pos
          :required-pattern (cons :fort :anything)
          :preference 'sksi-doomed-preference))
  (inference-removal-module :removal-clyc-sksi-pos
    (list :sense :pos
          :arity nil
          :required-pattern (cons :fort :anything)
          :required 'removal-clyc-sksi-pos-required
          :cost 'removal-clyc-sksi-pos-cost
          :completeness :grossly-incomplete
          :expand 'removal-clyc-sksi-pos-expand
          :documentation "[Clyc] EXTENSION :sksi. (<predicate> . <whatever>), from the rows of a registered and
activated source whose description in the KB (#$meaningSentenceOfSchema,
#$fieldDecoding) has a sentence of that predicate"
          :example "(#$age ?PERSON ?AGE), with a table of people attached by SKSI-REGISTER-SOURCE"))
  ;; A predicate the KB calls an #$SKSIOnlyPredicate ("the inference engine
  ;; will not attempt to apply any non-sksi modules to instances of this
  ;; collection"): the same answers through a module that is exclusive, so
  ;; that the KB's own index is not read for it.
  (inference-removal-module :removal-clyc-sksi-only-pos
    (list :sense :pos
          :arity nil
          :required-pattern (cons :fort :anything)
          :exclusive 'removal-clyc-sksi-only-exclusive
          :required 'removal-clyc-sksi-pos-required
          :cost 'removal-clyc-sksi-pos-cost
          :completeness :grossly-incomplete
          :expand 'removal-clyc-sksi-pos-expand
          :documentation "[Clyc] EXTENSION :sksi. (<predicate> . <whatever>) for an #$SKSIOnlyPredicate that an
activated source has: from the source alone, no other removal module is used"
          :example "(#$age ?PERSON ?AGE), with (#$isa #$age #$SKSIOnlyPredicate)"))
  ;; #$isa has modules of its own, and a predicate that has them is not given
  ;; the modules for every predicate; so one more, for #$isa alone.
  (inference-removal-module :removal-clyc-sksi-isa-pos
    (list :sense :pos
          :predicate #$isa
          :required-pattern (list #$isa :anything :fort)
          :required 'removal-clyc-sksi-pos-required
          :cost 'removal-clyc-sksi-pos-cost
          :completeness :grossly-incomplete
          :expand 'removal-clyc-sksi-pos-expand
          :documentation "[Clyc] EXTENSION :sksi. (#$isa <whatever> <collection>), from the rows of a registered and
activated source whose description in the KB has a meaning sentence
(#$isa <logical value> <collection>)"
          :example "(#$isa ?WHO #$Person), with a table of people attached by SKSI-REGISTER-SOURCE"))
  (inference-removal-module :removal-clyc-sksi-sentence-pos
    (list :sense :pos
          :predicate #$sksiSentence
          :required-pattern (list #$sksiSentence (cons :fort :anything))
          :required 'removal-clyc-sksi-sentence-required
          :cost-expression 1
          :completeness :grossly-incomplete
          :expand 'removal-clyc-sksi-sentence-expand
          :documentation "[Clyc] EXTENSION :sksi. (#$sksiSentence <sentence>): the sentence as a registered and activated
source gives it, leaving out what is only asserted in the KB"
          :example "(#$sksiSentence (#$age ?PERSON ?AGE))"))
  (inference-removal-module :removal-clyc-sksi-source-sentence-pos
    (list :sense :pos
          :predicate #$sourceSentence
          :required-pattern (list #$sourceSentence :fort (cons :fort :anything))
          :required 'removal-clyc-sksi-source-sentence-required
          :cost-expression 1
          :completeness :grossly-incomplete
          :expand 'removal-clyc-sksi-source-sentence-expand
          :documentation "[Clyc] EXTENSION :sksi. (#$sourceSentence <source> <sentence>): the sentence as that one registered and
activated source gives it"
          :example "(#$sourceSentence #$PeopleKS (#$age ?PERSON ?AGE))"))
  ;; Rows as they are: (#$rowInSourceClaims KS S) and (#$fieldValue INDEXICAL VALUE)
  (inference-removal-module :removal-clyc-sksi-row-claims-pos
    (list :sense :pos
          :predicate #$rowInSourceClaims
          :required-pattern (list #$rowInSourceClaims :fort (cons :fort :anything))
          :required 'removal-clyc-sksi-row-claims-required
          :cost-expression 1
          :completeness :grossly-incomplete
          :expand 'removal-clyc-sksi-row-claims-expand
          :documentation "[Clyc] EXTENSION :sksi. (#$rowInSourceClaims <source> <sentence>): the values of the
columns the sentence names, one #$fieldValue or a conjunction of them, in
each row of that registered and activated source"
          :example "(#$rowInSourceClaims #$PeopleKS (#$fieldValue (#$ThePhysicalFieldValueFn #$PeoplePS \"age\") ?AGE))"))
  (inference-removal-module :removal-clyc-sksi-field-value-pos
    (list :sense :pos
          :predicate #$fieldValue
          :required-pattern (list #$fieldValue :anything :anything)
          :required 'removal-clyc-sksi-field-value-required
          :cost-expression 1
          :completeness :grossly-incomplete
          :expand 'removal-clyc-sksi-field-value-expand
          :documentation "[Clyc] EXTENSION :sksi. (#$fieldValue <physical field value> <value>): the values of that
column in the rows of the registered and activated sources in view"
          :example "(#$fieldValue (#$ThePhysicalFieldValueFn #$PeoplePS \"age\") ?AGE)"))
  ;; (#$sksRegistered KS): "KS is currently registered in this Cyc image".
  ;; The one status predicate that can be asked open, so a query can list
  ;; the sources and go on to ask how each stands.
  (inference-removal-module :removal-clyc-sksi-registered
    (list :sense :pos
          :predicate #$sksRegistered
          :required-pattern (list #$sksRegistered :anything)
          :required 'removal-clyc-sksi-registered-required
          :cost-expression 1
          :completeness :complete
          :expand 'removal-clyc-sksi-registered-expand
          :documentation "[Clyc] EXTENSION :sksi. (#$sksRegistered <source>): the source has rows attached in this image
(SKSI-REGISTER-SOURCE); with a variable, each such source"
          :example "(#$sksRegistered ?SOURCE)"))
  (inference-removal-module :removal-clyc-sksi-unknown-sentence-pos
    (list :sense :pos
          :predicate #$sksiUnknownSentence
          ;; fully bound, as #$unknownSentence's module asks: by this pattern
          ;; the engine puts the literal off until the rest of a join has
          ;; bound its variables
          :required-pattern (list #$sksiUnknownSentence :fully-bound)
          :required 'removal-clyc-sksi-unknown-required
          :cost-expression 1
          :completeness :grossly-incomplete
          :expand 'removal-clyc-sksi-unknown-expand
          :documentation "[Clyc] EXTENSION :sksi. (#$sksiUnknownSentence <sentence>): a source in view has a meaning sentence of the
predicate, and no source gives the sentence"
          :example "(#$sksiUnknownSentence (#$age <someone not in the table> ?AGE))"))
  (inference-removal-module :removal-clyc-sksi-source-unknown-sentence-pos
    (list :sense :pos
          :predicate #$sourceUnknownSentence
          :required-pattern (list #$sourceUnknownSentence :fort :fully-bound)
          :required 'removal-clyc-sksi-source-unknown-required
          :cost-expression 1
          :completeness :grossly-incomplete
          :expand 'removal-clyc-sksi-source-unknown-expand
          :documentation "[Clyc] EXTENSION :sksi. (#$sourceUnknownSentence <source> <sentence>): that source has a meaning sentence
of the predicate and does not give the sentence"
          :example "(#$sourceUnknownSentence #$PeopleKS (#$age <someone not in the table> ?AGE))"))
  (inference-removal-module :removal-clyc-sksi-neg
    (list :sense :neg
          :arity nil
          :required-pattern (cons :fort :anything)
          :required 'removal-clyc-sksi-neg-required
          :cost-expression 1
          :completeness :grossly-incomplete
          :expand 'removal-clyc-sksi-neg-expand
          :documentation "[Clyc] EXTENSION :sksi. (#$not (<predicate> . <closed arguments>)), when a source in view is said to know
the whole of the predicate (#$schemaCompleteExtentKnown, or #$contentSentenceOfSchema with
#$completeExtentEnumerable) and neither it nor the KB gives the sentence"
          :example "(#$not (#$age <someone> 44)), with a table of people that is complete for #$age")))

;;; ------------------------------------------------------------------
;;; The four predicates of the KB that say how a source stands. The KB names
;;; these functions as their #$evaluationDefn; the OpenCyc server does not
;;; define them, so with the group off the sentences stay unanswered, as there.

(defun sksi-status-source (ks)
  (unless (clyc-extension-enabled? :sksi)
    (throw-unevaluatable))
  (sksi-find-source ks))

(defun sksi-source-accessible? (source)
  "Whether the rows of SOURCE can be had now: a file is there to be read; a
table in memory always; a function is taken to be (it is not called)."
  (and source
       (case (sksi-source-driver source)
         ((:csv :ntriples)
          (if (sksi-source-spec source)
              ;; on a web server: it is fetched
              (and (ignore-errors (sksi-web-refresh source t) t) t)
              (and (probe-file (sksi-source-file source)) t)))
         ;; a database: one row is asked for
         ((:sqlite :postgresql :mysql :sparql)
          (and (ignore-errors (sksi-db-ping source)) t))
         (t t))))

(defun cyc-sksi-source-registered (ks)
  "#$evaluationDefn for #$sksiSourceRegistered"
  (and (sksi-status-source ks) t))

(defun cyc-sksi-source-activated (ks)
  "#$evaluationDefn for #$sksiSourceActivated"
  (let ((source (sksi-status-source ks)))
    (and source (sksi-source-active? source) t)))

(defun cyc-sksi-source-accessible (ks)
  "#$evaluationDefn for #$sksiSourceAccessible"
  (sksi-source-accessible? (sksi-status-source ks)))

(defun cyc-sksi-source-queryable (ks)
  "#$evaluationDefn for #$sksiSourceQueryable"
  (let ((source (sksi-status-source ks)))
    (and source (sksi-source-active? source) (sksi-source-accessible? source) t)))

;;; ------------------------------------------------------------------
;;; The browser's page of sources (read only; sources are attached from Lisp)

(defparameter *sksi-browser-sample* 10 "The most rows the sources page shows as sentences.")

(defun browser-sksi-sources-page ()
  (browser-page
   "Sources outside the KB"
   (with-output-to-string (out)
     (format out "<h1>Sources outside the KB</h1>")
     (cond ((not (clyc-extension-enabled? :sksi))
            (format out "<p>The extension group <code>sksi</code> is off, so no source answers. Start Clyc with <code>--extensions=units,event-dates,sksi</code>.</p>"))
           ((null *sksi-sources*)
            (format out "<p>No source is attached. A source is described in the KB and attached from Lisp with <code>sksi-register-source</code>; see the user guide.</p>")))
     (dolist (source (reverse *sksi-sources*))
       (let* ((ks (sksi-source-ks source))
              (function? (and (member (sksi-source-driver source)
                                      '(:function :sqlite :postgresql :mysql :sparql))
                              t))
              (rows (and (not function?) (ignore-errors (sksi-source-all-rows source))))
              (columns (ignore-errors (sksi-source-column-names source))))
         (format out "<h2>~a</h2><table>" (browser-term-html ks))
         (format out "<tr><th>Rows from</th><td>~a</td></tr>"
                 (case (sksi-source-driver source)
                   ((:csv :ntriples)
                    (browser-escape
                     (if (sksi-source-spec source)
                         (sksi-web-describe source)
                         (format nil "the file ~a" (sksi-source-file source)))))
                   (:function "a Lisp function, asked for each question")
                   ((:sqlite :postgresql :mysql :sparql) (browser-escape (sksi-db-describe source)))
                   (t "a table in memory")))
         (format out "<tr><th>State</th><td>~a</td></tr>"
                 (if (sksi-source-active? source) "active" "attached, not active"))
         (format out "<tr><th>Columns</th><td>~a</td></tr>"
                 (browser-escape (format nil "~{~a~^, ~}" columns)))
         (unless function?
           (format out "<tr><th>Rows</th><td>~:d</td></tr>" (length rows)))
         (multiple-value-bind (meanings content-mts) (ignore-errors (sksi-source-description ks))
           (format out "<tr><th>Seen from</th><td>~a</td></tr>"
                   (if content-mts
                       (format nil "~{~a~^, ~}" (mapcar #'browser-term-html content-mts))
                       "nowhere: it has no #$contentMt fact"))
           (format out "<tr><th>Every row says</th><td>~a</td></tr></table>"
                   (if meanings
                       (format nil "~{~a~^<br>~}"
                               (mapcar (lambda (meaning)
                                         (if (third meaning)
                                             (format nil "~a, when ~a" (browser-term-html (first meaning))
                                                     (browser-term-html (third meaning)))
                                             (browser-term-html (first meaning))))
                                       meanings))
                       "nothing: it has no #$meaningSentenceOfSchema fact"))
           (when (and meanings rows)
             (format out "<p>The first rows as sentences:</p><ul>")
             (loop for row in rows
                   repeat *sksi-browser-sample*
                   do (let ((alist (mapcar #'cons columns row)))
                        (loop for (sentence decodings condition) in meanings
                              do (let ((ground (sksi-ground sentence decodings alist)))
                                   (when (and (consp ground)
                                              (or (null condition)
                                                  (ignore-errors
                                                   (sksi-condition-holds? condition decodings alist
                                                                          (make-hash-table :test #'equal)))))
                                     (format out "<li>~a</li>" (browser-term-html ground)))))))
             (format out "</ul>"))))))))

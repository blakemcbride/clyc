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

;;; [Clyc] EXTENSION :sksi. NEW, not ported. Databases as sources (Blake,
;;; 2026-12-31: SQLite, PostgreSQL and MySQL out of the box).
;;;
;;;   :sqlite      a database file, opened read only through libsqlite3
;;;   :postgresql  a server, spoken to over TCP in its own protocol (version 3)
;;;   :mysql       a server, spoken to over TCP in its own protocol (in
;;;                clyc-sksi-mysql.lisp)
;;;
;;; The rules these drivers keep:
;;;  - A connection is opened only to what SKSI-REGISTER-SOURCE was given, at
;;;    the Lisp prompt. Nothing asserted in the KB and nothing a client of the
;;;    API or the browser sends names a host, a file or a table.
;;;  - Only SELECT statements that Clyc writes itself are sent, one at a
;;;    time, and the session is set read only where the database can do that.
;;;  - A value from a question never becomes part of the statement's text
;;;    where the protocol can carry it apart (PostgreSQL, SQLite); for MySQL
;;;    it is written as a literal with the session set to standard quoting.
;;;  - Clyc starts no program: libsqlite3 is a library loaded into this one.
;;;  - There is no TLS here. A password is never sent in the clear to a host
;;;    that is not this machine unless the caller says so.
;;;  - A password is kept in memory only, is not shown by SKSI-SOURCES or the
;;;    browser, and is dropped (with the connection) before a world is saved.

;;; ------------------------------------------------------------------
;;; Bytes, base64, SHA-256, HMAC, PBKDF2 (for SCRAM-SHA-256), SHA-1 (MySQL)

(deftype sksi-octets () '(simple-array (unsigned-byte 8) (*)))

(defun sksi-octets (&rest parts)
  "One byte vector of PARTS: byte vectors, strings (as UTF-8) and single bytes."
  (let ((out (make-array 64 :element-type '(unsigned-byte 8) :adjustable t :fill-pointer 0)))
    (dolist (part parts)
      (etypecase part
        (integer (vector-push-extend part out))
        (string (loop for byte across (sb-ext:string-to-octets part :external-format :utf-8)
                      do (vector-push-extend byte out)))
        (vector (loop for byte across part do (vector-push-extend byte out)))))
    (coerce out 'sksi-octets)))

(defun sksi-utf8-string (octets &optional (start 0) (end (length octets)))
  (sb-ext:octets-to-string (coerce (subseq octets start end) 'sksi-octets)
                           :external-format :utf-8))

(defparameter *sksi-base64-characters*
  "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/")

(defun sksi-base64-encode (octets)
  (with-output-to-string (out)
    (loop for i from 0 below (length octets) by 3
          do (let* ((b0 (aref octets i))
                    (b1 (if (< (+ i 1) (length octets)) (aref octets (+ i 1)) nil))
                    (b2 (if (< (+ i 2) (length octets)) (aref octets (+ i 2)) nil))
                    (n (logior (ash b0 16) (ash (or b1 0) 8) (or b2 0))))
               (write-char (char *sksi-base64-characters* (ldb (byte 6 18) n)) out)
               (write-char (char *sksi-base64-characters* (ldb (byte 6 12) n)) out)
               (write-char (if b1 (char *sksi-base64-characters* (ldb (byte 6 6) n)) #\=) out)
               (write-char (if b2 (char *sksi-base64-characters* (ldb (byte 6 0) n)) #\=) out)))))

(defun sksi-base64-decode (string)
  (let ((out (make-array 16 :element-type '(unsigned-byte 8) :adjustable t :fill-pointer 0))
        (bits 0) (count 0))
    (loop for char across string
          do (unless (char= char #\=)
               (let ((value (or (position char *sksi-base64-characters*)
                                (error "No base64 text."))))
                 (setf bits (logior (ash bits 6) value))
                 (incf count 6)
                 (when (>= count 8)
                   (decf count 8)
                   (vector-push-extend (ldb (byte 8 count) bits) out)
                   (setf bits (ldb (byte count 0) bits))))))
    (coerce out 'sksi-octets)))

(defun sksi-hex (octets)
  (format nil "~(~{~2,'0x~}~)" (coerce octets 'list)))

(defparameter *sksi-sha256-k*
  (coerce
   '(#x428a2f98 #x71374491 #xb5c0fbcf #xe9b5dba5 #x3956c25b #x59f111f1 #x923f82a4 #xab1c5ed5
     #xd807aa98 #x12835b01 #x243185be #x550c7dc3 #x72be5d74 #x80deb1fe #x9bdc06a7 #xc19bf174
     #xe49b69c1 #xefbe4786 #x0fc19dc6 #x240ca1cc #x2de92c6f #x4a7484aa #x5cb0a9dc #x76f988da
     #x983e5152 #xa831c66d #xb00327c8 #xbf597fc7 #xc6e00bf3 #xd5a79147 #x06ca6351 #x14292967
     #x27b70a85 #x2e1b2138 #x4d2c6dfc #x53380d13 #x650a7354 #x766a0abb #x81c2c92e #x92722c85
     #xa2bfe8a1 #xa81a664b #xc24b8b70 #xc76c51a3 #xd192e819 #xd6990624 #xf40e3585 #x106aa070
     #x19a4c116 #x1e376c08 #x2748774c #x34b0bcb5 #x391c0cb3 #x4ed8aa4a #x5b9cca4f #x682e6ff3
     #x748f82ee #x78a5636f #x84c87814 #x8cc70208 #x90befffa #xa4506ceb #xbef9a3f7 #xc67178f2)
   '(simple-array (unsigned-byte 32) (64))))

(defun sksi-pad-message (octets big-endian-length?)
  "OCTETS with the padding SHA-1 and SHA-256 ask for (a 1 bit, zeros, the
length in bits as 64 bits)."
  (let* ((length (length octets))
         (padded-length (* 64 (ceiling (+ length 9) 64)))
         (padded (make-array padded-length :element-type '(unsigned-byte 8) :initial-element 0)))
    (declare (ignorable big-endian-length?))
    (replace padded octets)
    (setf (aref padded length) #x80)
    (let ((bits (* 8 length)))
      (loop for i from 0 below 8
            do (setf (aref padded (- padded-length 1 i)) (ldb (byte 8 (* 8 i)) bits))))
    padded))

(defun sksi-sha256 (octets)
  "The SHA-256 digest of the byte vector OCTETS, 32 bytes."
  (let ((h (list #x6a09e667 #xbb67ae85 #x3c6ef372 #xa54ff53a
                 #x510e527f #x9b05688c #x1f83d9ab #x5be0cd19))
        (padded (sksi-pad-message octets t))
        (w (make-array 64 :element-type '(unsigned-byte 32))))
    (flet ((rotr (x n) (logior (ash x (- n)) (ldb (byte 32 0) (ash x (- 32 n)))))
           (add (&rest xs) (ldb (byte 32 0) (apply #'+ xs))))
      (loop for block from 0 below (length padded) by 64
            do (dotimes (i 16)
                 (setf (aref w i)
                       (logior (ash (aref padded (+ block (* 4 i))) 24)
                               (ash (aref padded (+ block (* 4 i) 1)) 16)
                               (ash (aref padded (+ block (* 4 i) 2)) 8)
                               (aref padded (+ block (* 4 i) 3)))))
               (loop for i from 16 below 64
                     do (let* ((x (aref w (- i 15)))
                               (y (aref w (- i 2)))
                               (s0 (logxor (rotr x 7) (rotr x 18) (ash x -3)))
                               (s1 (logxor (rotr y 17) (rotr y 19) (ash y -10))))
                          (setf (aref w i) (add (aref w (- i 16)) s0 (aref w (- i 7)) s1))))
               (destructuring-bind (a b c d e f g hh) h
                 (dotimes (i 64)
                   (let* ((s1 (logxor (rotr e 6) (rotr e 11) (rotr e 25)))
                          (ch (logxor (logand e f) (logand (ldb (byte 32 0) (lognot e)) g)))
                          (t1 (add hh s1 ch (aref *sksi-sha256-k* i) (aref w i)))
                          (s0 (logxor (rotr a 2) (rotr a 13) (rotr a 22)))
                          (maj (logxor (logand a b) (logand a c) (logand b c)))
                          (t2 (add s0 maj)))
                     (setf hh g g f f e e (add d t1) d c c b b a a (add t1 t2))))
                 (setf h (mapcar #'add h (list a b c d e f g hh))))))
    (let ((out (make-array 32 :element-type '(unsigned-byte 8))))
      (loop for word in h
            for i from 0
            do (dotimes (j 4)
                 (setf (aref out (+ (* 4 i) j)) (ldb (byte 8 (- 24 (* 8 j))) word))))
      out)))

(defun sksi-sha1 (octets)
  "The SHA-1 digest of the byte vector OCTETS, 20 bytes."
  (let ((h (list #x67452301 #xEFCDAB89 #x98BADCFE #x10325476 #xC3D2E1F0))
        (padded (sksi-pad-message octets t))
        (w (make-array 80 :element-type '(unsigned-byte 32))))
    (flet ((rotl (x n) (ldb (byte 32 0) (logior (ash x n) (ash x (- n 32)))))
           (add (&rest xs) (ldb (byte 32 0) (apply #'+ xs))))
      (loop for block from 0 below (length padded) by 64
            do (dotimes (i 16)
                 (setf (aref w i)
                       (logior (ash (aref padded (+ block (* 4 i))) 24)
                               (ash (aref padded (+ block (* 4 i) 1)) 16)
                               (ash (aref padded (+ block (* 4 i) 2)) 8)
                               (aref padded (+ block (* 4 i) 3)))))
               (loop for i from 16 below 80
                     do (setf (aref w i)
                              (rotl (logxor (aref w (- i 3)) (aref w (- i 8))
                                            (aref w (- i 14)) (aref w (- i 16)))
                                    1)))
               (destructuring-bind (a b c d e) h
                 (dotimes (i 80)
                   (multiple-value-bind (f k)
                       (cond ((< i 20) (values (logior (logand b c)
                                                       (logand (ldb (byte 32 0) (lognot b)) d))
                                               #x5A827999))
                             ((< i 40) (values (logxor b c d) #x6ED9EBA1))
                             ((< i 60) (values (logior (logand b c) (logand b d) (logand c d))
                                               #x8F1BBCDC))
                             (t (values (logxor b c d) #xCA62C1D6)))
                     (let ((temp (add (rotl a 5) f e k (aref w i))))
                       (setf e d d c c (rotl b 30) b a a temp))))
                 (setf h (mapcar #'add h (list a b c d e))))))
    (let ((out (make-array 20 :element-type '(unsigned-byte 8))))
      (loop for word in h
            for i from 0
            do (dotimes (j 4)
                 (setf (aref out (+ (* 4 i) j)) (ldb (byte 8 (- 24 (* 8 j))) word))))
      out)))

(defun sksi-hmac-sha256 (key message)
  (let* ((key (if (> (length key) 64) (sksi-sha256 key) key))
         (inner (make-array 64 :element-type '(unsigned-byte 8) :initial-element #x36))
         (outer (make-array 64 :element-type '(unsigned-byte 8) :initial-element #x5c)))
    (dotimes (i (length key))
      (setf (aref inner i) (logxor (aref inner i) (aref key i))
            (aref outer i) (logxor (aref outer i) (aref key i))))
    (sksi-sha256 (sksi-octets outer (sksi-sha256 (sksi-octets inner message))))))

(defun sksi-pbkdf2-sha256 (password salt iterations)
  "The first block (32 bytes) of PBKDF2 with HMAC-SHA-256."
  (let* ((u (sksi-hmac-sha256 password (sksi-octets salt 0 0 0 1)))
         (result (copy-seq u)))
    (loop repeat (1- iterations)
          do (setf u (sksi-hmac-sha256 password u))
             (dotimes (i 32)
               (setf (aref result i) (logxor (aref result i) (aref u i)))))
    result))

(defun sksi-xor-octets (a b)
  (let ((out (make-array (length a) :element-type '(unsigned-byte 8))))
    (dotimes (i (length a) out)
      (setf (aref out i) (logxor (aref a i) (aref b i))))))

(defun sksi-random-octets (count)
  "COUNT bytes from the system's source of random numbers."
  (let ((out (make-array count :element-type '(unsigned-byte 8))))
    (with-open-file (in "/dev/urandom" :element-type '(unsigned-byte 8))
      (unless (= count (read-sequence out in))
        (error "The system gave no random numbers.")))
    out))

;;; ------------------------------------------------------------------
;;; What the drivers share

(define-condition sksi-data-error (error)
  ((message :initarg :message :reader sksi-data-error-message))
  (:report (lambda (condition stream)
             (format stream "~a" (sksi-data-error-message condition))))
  (:documentation "The database could not compare a value of the question with
a column (a word where the column holds numbers): no row has it."))

(defparameter *sksi-database-drivers* '(:sqlite :postgresql :mysql :sparql)
  "The drivers that ask a store outside for the rows of each question.")

(defparameter *sksi-connect-timeout* 10 "Seconds to wait for a database server to accept a connection.")
(defparameter *sksi-statement-timeout* 30 "Seconds a database server is given for one statement.")

(defun sksi-database-driver-p (driver)
  (and (member driver *sksi-database-drivers*) t))

(defun sksi-loopback-host-p (host)
  (and (stringp host)
       (or (string-equal host "localhost")
           (string= host "::1")
           (and (> (length host) 4) (string= "127." (subseq host 0 4))))))

(defun sksi-db-text-value (text number?)
  "A column's text as a value: a number when the column is of a number type
and the text is written as one, else the string."
  (let ((number (and number? (or (sksi-csv-number text) (sksi-exponent-number text)))))
    (if number (sksi-normal-number number) text)))

(defun sksi-exponent-number (text)
  "The number TEXT writes with an exponent (1.5e+20), or NIL."
  (let ((e (position-if (lambda (char) (char-equal char #\e)) text)))
    (when (and e (plusp e) (< (1+ e) (length text)))
      (let ((mantissa (sksi-csv-number (subseq text 0 e)))
            (exponent (let ((rest (subseq text (1+ e))))
                        (and (every (lambda (char) (or (digit-char-p char) (find char "+-"))) rest)
                             (ignore-errors (parse-integer rest))))))
        (and mantissa exponent (< (abs exponent) 300)
             (coerce (* (rational mantissa) (expt 10 exponent)) 'double-float))))))

(defun sksi-db-parameter-text (value)
  "VALUE, a string or a number of a question, as the text a database is sent."
  (cond ((stringp value)
         (when (find (code-char 0) value)
           (error "A string with a null character cannot be sent to a database."))
         value)
        ((integerp value) (format nil "~d" value))
        ;; 44.0 is asked for as 44, so that a column of whole numbers takes it
        ((and (realp value) (= value (round value)) (< (abs value) (expt 10 18)))
         (format nil "~d" (round value)))
        ((realp value) (sksi-sql-literal value))
        (t (error "~s cannot be sent to a database: only strings and numbers can." value))))

(defun sksi-db-open (source)
  "Open the connection of SOURCE and set its column names if it has none."
  (ecase (sksi-source-driver source)
    (:sqlite (sksi-sqlite-open source))
    (:postgresql (sksi-postgresql-open source))
    (:mysql (sksi-mysql-open source))
    (:sparql (sksi-sparql-open source))))

(defun sksi-db-close (source)
  (let ((handle (sksi-source-handle source)))
    (setf (sksi-source-handle source) nil)
    (when handle
      (ignore-errors
       (ecase (sksi-source-driver source)
         (:sqlite (sksi-sqlite-close handle))
         (:postgresql (sksi-postgresql-close handle))
         (:mysql (sksi-mysql-close handle))
         (:sparql nil))))
    nil))

(defun sksi-db-select (source constraints)
  "The rows of SOURCE's table that have CONSTRAINTS, each a list of values in
the order of the source's columns. At most *SKSI-MAX-ROWS*; more is an error."
  (ecase (sksi-source-driver source)
    (:sqlite (sksi-sqlite-select source constraints))
    (:postgresql (sksi-postgresql-select source constraints))
    (:mysql (sksi-mysql-select source constraints))
    (:sparql (sksi-sparql-select source constraints))))

(defun sksi-db-fetch (source constraints)
  "SKSI-DB-SELECT on the open connection of SOURCE, one caller at a time. A
connection that fails is closed, and the statement is tried once more on a
new one (a server may have dropped an idle connection)."
  (bt:with-lock-held ((sksi-source-lock source))
    (flet ((attempt ()
             (unless (sksi-source-handle source)
               (sksi-db-open source))
             (sksi-db-select source constraints)))
      (let ((rows (handler-case (attempt)
                    (sksi-data-error () nil)
                    (error ()
                      (sksi-db-close source)
                      (handler-case (attempt)
                        (sksi-data-error () nil)
                        (error (condition)
                          (sksi-db-close source)
                          (error condition)))))))
        (when (> (length rows) *sksi-max-rows*)
          (error "The table of ~a gives more than ~:d rows for one question."
                 (sksi-source-ks source) *sksi-max-rows*))
        rows))))

(defun sksi-db-describe (source)
  "What the browser and SKSI-SOURCES say of where the rows come from. Never the password."
  (let ((spec (sksi-source-spec source)))
    (ecase (sksi-source-driver source)
      (:sqlite (format nil "the table ~a of the SQLite file ~a"
                       (sksi-source-table source) (getf spec :file)))
      (:sparql (format nil "the SPARQL endpoint ~a://~a:~d~a~@[, graph ~a~]~@[, as ~a~], ~a"
                       (getf spec :scheme) (getf spec :host) (getf spec :port) (getf spec :path)
                       (getf spec :graph) (getf spec :user)
                       (cond ((string/= "https" (getf spec :scheme)) "not encrypted")
                             ((eq :verify (getf spec :tls)) "encrypted, the certificate checked")
                             (t "encrypted, the certificate not checked"))))
      ((:postgresql :mysql)
       (format nil "the table ~a of the ~a database ~a on ~a, port ~d, as ~a, ~a"
               (sksi-source-table source)
               (if (eq :mysql (sksi-source-driver source)) "MySQL" "PostgreSQL")
               (getf spec :database) (getf spec :host) (getf spec :port) (getf spec :user)
               (case (getf spec :tls)
                 (:verify "encrypted, the certificate checked")
                 (:no-verify "encrypted, the certificate not checked")
                 (t "not encrypted")))))))

(defun sksi-db-ping (source)
  "T when the database of SOURCE answers now; an error when it does not."
  (bt:with-lock-held ((sksi-source-lock source))
    (handler-case (progn (unless (sksi-source-handle source) (sksi-db-open source))
                         (sksi-db-probe source))
      (error ()
        (sksi-db-close source)
        (sksi-db-open source)
        (sksi-db-probe source))))
  t)

(defun sksi-db-probe (source)
  (let ((*sksi-max-rows* 0))
    (ecase (sksi-source-driver source)
      (:sqlite (sksi-sqlite-query (sksi-source-handle source) "SELECT 1" nil))
      (:postgresql (sksi-pg-query (sksi-source-handle source) "SELECT 1" nil))
      (:mysql (sksi-mysql-query (sksi-source-handle source) "SELECT 1"))
      (:sparql (sksi-sparql-select source nil)))))

(defun sksi-before-save-world ()
  "Close every database connection and forget the passwords: a saved world
holds neither. Such a source is registered again after the world starts."
  (dolist (source *sksi-sources*)
    ;; a file on a web server: its password goes too, and the source stops
    ;; answering, so that a world that is started later asks no server
    ;; until the source is activated again at the prompt
    (when (and (member (sksi-source-driver source) '(:csv :ntriples))
               (sksi-source-spec source))
      (setf (sksi-source-active? source) nil)
      (let ((spec (copy-list (sksi-source-spec source))))
        (remf spec :password)
        (setf (sksi-source-spec source) spec)))
    (when (sksi-database-driver-p (sksi-source-driver source))
      (ignore-errors (sksi-db-close source))
      (setf (sksi-source-active? source) nil)
      (let ((spec (copy-list (sksi-source-spec source))))
        (remf spec :password)
        (setf (sksi-source-spec source) spec))))
  nil)

(defun sksi-check-table-name (table)
  (unless (and (stringp table) (plusp (length table)) (not (find (code-char 0) table)))
    (error "Give :TABLE, the name of the table.")))

;;; ------------------------------------------------------------------
;;; SQLite, through libsqlite3. The library is looked for when the first
;;; SQLite source is registered, not when Clyc is built or started, and its
;;; functions are found by name then, so an image without it runs as before.

(defparameter *sksi-sqlite-library-names*
  '("libsqlite3.so.0" "libsqlite3.so" "libsqlite3.dylib" "sqlite3.dll"))

(defvar *sksi-sqlite-loaded?* nil)

(defun sksi-sqlite-load ()
  (unless (and *sksi-sqlite-loaded?*
               (sb-sys:find-foreign-symbol-address "sqlite3_open_v2"))
    (unless (sb-sys:find-foreign-symbol-address "sqlite3_open_v2")
      (or (some (lambda (name)
                  (ignore-errors (sb-alien:load-shared-object name :dont-save t) t))
                *sksi-sqlite-library-names*)
          (error "The SQLite library (libsqlite3) is not installed on this machine.")))
    (setf *sksi-sqlite-loaded?* t))
  t)

(defmacro sksi-sqlite-call (name type &rest args)
  "Call the function NAME of libsqlite3, found by name when called."
  `(sb-alien:alien-funcall
    (sb-alien:sap-alien
     (sb-sys:int-sap (or (sb-sys:find-foreign-symbol-address ,name)
                         (error "libsqlite3 has no ~a." ,name)))
     ,type)
    ,@args))

(defun sksi-sqlite-error (db what)
  (error "SQLite, ~a: ~a" what
         (or (ignore-errors
              (sksi-sqlite-call "sqlite3_errmsg"
                                (function (sb-alien:c-string :external-format :utf-8)
                                          sb-sys:system-area-pointer)
                                db))
             "no message")))

(defun sksi-sqlite-open (source)
  (sksi-sqlite-load)
  (let* ((file (getf (sksi-source-spec source) :file))
         (db (sb-alien:with-alien ((handle sb-sys:system-area-pointer))
               (let ((code (sksi-sqlite-call
                            "sqlite3_open_v2"
                            (function sb-alien:int
                                      (sb-alien:c-string :external-format :utf-8)
                                      (* sb-sys:system-area-pointer)
                                      sb-alien:int
                                      sb-sys:system-area-pointer)
                            (namestring file)
                            (sb-alien:addr handle)
                            1           ; SQLITE_OPEN_READONLY
                            (sb-sys:int-sap 0))))
                 (unless (zerop code)
                   (let ((db handle))
                     (unwind-protect (sksi-sqlite-error db "opening the file")
                       (ignore-errors (sksi-sqlite-close db)))))
                 handle))))
    (sksi-sqlite-call "sqlite3_busy_timeout"
                      (function sb-alien:int sb-sys:system-area-pointer sb-alien:int)
                      db (* 1000 *sksi-statement-timeout*))
    (setf (sksi-source-handle source) db)
    (unless (sksi-source-columns source)
      (setf (sksi-source-columns source)
            (or (nth-value 1 (sksi-sqlite-query
                              db (format nil "SELECT * FROM ~a LIMIT 0"
                                         (sksi-sql-identifier (sksi-source-table source)))
                              nil))
                (error "The table ~a has no columns." (sksi-source-table source)))))
    db))

(defun sksi-sqlite-close (db)
  (sksi-sqlite-call "sqlite3_close" (function sb-alien:int sb-sys:system-area-pointer) db))

(defun sksi-sqlite-query (db sql parameters)
  "Two values: the rows SQL gives with PARAMETERS bound to its ? places, and
the column names. One statement only: what follows a first statement in SQL
is not run."
  (let ((statement
          (sb-alien:with-alien ((handle sb-sys:system-area-pointer))
            (unless (zerop (sksi-sqlite-call
                            "sqlite3_prepare_v2"
                            (function sb-alien:int sb-sys:system-area-pointer
                                      (sb-alien:c-string :external-format :utf-8)
                                      sb-alien:int
                                      (* sb-sys:system-area-pointer)
                                      sb-sys:system-area-pointer)
                            db sql -1 (sb-alien:addr handle) (sb-sys:int-sap 0)))
              (sksi-sqlite-error db "preparing a statement"))
            handle))
        (rows nil) (names nil)
        ;; counted, not measured: the length of the list for every row made
        ;; a fetch of 200,000 rows take half a minute
        (count 0))
    (unwind-protect
         (progn
           (loop for value in parameters
                 for index from 1
                 do (unless (zerop
                             (cond ((integerp value)
                                    (unless (typep value '(signed-byte 64))
                                      (error 'sksi-data-error :message "A number too large for SQLite."))
                                    (sksi-sqlite-call
                                     "sqlite3_bind_int64"
                                     (function sb-alien:int sb-sys:system-area-pointer sb-alien:int
                                               (sb-alien:signed 64))
                                     statement index value))
                                   ((realp value)
                                    (sksi-sqlite-call
                                     "sqlite3_bind_double"
                                     (function sb-alien:int sb-sys:system-area-pointer sb-alien:int
                                               sb-alien:double)
                                     statement index (coerce value 'double-float)))
                                   (t
                                    (sksi-sqlite-call
                                     "sqlite3_bind_text"
                                     (function sb-alien:int sb-sys:system-area-pointer sb-alien:int
                                               (sb-alien:c-string :external-format :utf-8)
                                               sb-alien:int sb-sys:system-area-pointer)
                                     statement index (sksi-db-parameter-text value) -1
                                     ;; SQLITE_TRANSIENT: SQLite copies the text
                                     (sb-sys:int-sap (ldb (byte 64 0) -1))))))
                      (sksi-sqlite-error db "binding a value")))
           (let ((width (sksi-sqlite-call "sqlite3_column_count"
                                          (function sb-alien:int sb-sys:system-area-pointer)
                                          statement)))
             (setf names
                   (loop for i from 0 below width
                         collect (sksi-sqlite-call
                                  "sqlite3_column_name"
                                  (function (sb-alien:c-string :external-format :utf-8)
                                            sb-sys:system-area-pointer sb-alien:int)
                                  statement i)))
             (loop
               (let ((code (sksi-sqlite-call "sqlite3_step"
                                             (function sb-alien:int sb-sys:system-area-pointer)
                                             statement)))
                 (cond ((= code 101) (return)) ; SQLITE_DONE
                       ((/= code 100) (sksi-sqlite-error db "reading rows"))
                       (t
                        (push
                         (loop for i from 0 below width
                               collect
                               (case (sksi-sqlite-call
                                      "sqlite3_column_type"
                                      (function sb-alien:int sb-sys:system-area-pointer sb-alien:int)
                                      statement i)
                                 (1 (sksi-sqlite-call
                                     "sqlite3_column_int64"
                                     (function (sb-alien:signed 64) sb-sys:system-area-pointer
                                               sb-alien:int)
                                     statement i))
                                 (2 (sksi-normal-number
                                     (sksi-sqlite-call
                                      "sqlite3_column_double"
                                      (function sb-alien:double sb-sys:system-area-pointer sb-alien:int)
                                      statement i)))
                                 (3 (or (sksi-sqlite-call
                                         "sqlite3_column_text"
                                         (function (sb-alien:c-string :external-format :utf-8)
                                                   sb-sys:system-area-pointer sb-alien:int)
                                         statement i)
                                        ""))
                                 ;; NULL and a blob say nothing
                                 (t "")))
                         rows)
                        (when (> (incf count) (1+ *sksi-max-rows*))
                          (return))))))))
      (sksi-sqlite-call "sqlite3_finalize" (function sb-alien:int sb-sys:system-area-pointer)
                        statement))
    (values (nreverse rows) names)))

(defun sksi-sqlite-select (source constraints)
  (multiple-value-bind (sql values)
      (sksi-sql-select (sksi-source-table source) (sksi-source-columns source) constraints
                       :parameters? t)
    (values (sksi-sqlite-query (sksi-source-handle source)
                               (format nil "~a LIMIT ~d" sql (1+ *sksi-max-rows*))
                               values))))

;;; ------------------------------------------------------------------
;;; PostgreSQL: the frontend/backend protocol, version 3, on a TCP socket.
;;; Statements go by the extended protocol (Parse, Bind, Execute), in which
;;; there is one statement to a message and the values travel apart from it.

(defstruct (sksi-pg (:conc-name sksi-pg-))
  socket stream)

(defun sksi-pg-send (pg type &rest parts)
  "Send one message: the byte TYPE (NIL for the startup message), then the
length, then PARTS (see SKSI-OCTETS; a list (:INT32 N) or (:INT16 N) is a
number of that size)."
  (let* ((body (apply #'sksi-octets
                      (mapcar (lambda (part)
                                (if (consp part)
                                    (destructuring-bind (kind n) part
                                      (let ((n (ldb (byte 32 0) n)))
                                        (ecase kind
                                          (:int32 (vector (ldb (byte 8 24) n) (ldb (byte 8 16) n)
                                                          (ldb (byte 8 8) n) (ldb (byte 8 0) n)))
                                          (:int16 (vector (ldb (byte 8 8) n) (ldb (byte 8 0) n))))))
                                    part))
                              parts)))
         (length (+ 4 (length body)))
         (stream (sksi-pg-stream pg)))
    (when type (write-byte (char-code type) stream))
    (write-sequence (vector (ldb (byte 8 24) length) (ldb (byte 8 16) length)
                            (ldb (byte 8 8) length) (ldb (byte 8 0) length))
                    stream)
    (write-sequence body stream)
    nil))

(defparameter *sksi-pg-max-message* (* 256 1024 1024))

(defun sksi-pg-receive (pg)
  "Two values: the type of the next message, a character, and its body."
  (let* ((stream (sksi-pg-stream pg))
         (type (read-byte stream))
         (length (logior (ash (read-byte stream) 24) (ash (read-byte stream) 16)
                         (ash (read-byte stream) 8) (read-byte stream))))
    (unless (<= 4 length *sksi-pg-max-message*)
      (error "The PostgreSQL server sent a message of an impossible length."))
    (let ((body (make-array (- length 4) :element-type '(unsigned-byte 8))))
      (unless (= (length body) (read-sequence body stream))
        (error "The PostgreSQL server closed the connection."))
      (values (code-char type) body))))

(defun sksi-be-int (octets start size)
  (let ((n 0))
    (dotimes (i size n)
      (setf n (logior (ash n 8) (aref octets (+ start i)))))))

(defun sksi-be-signed (octets start size)
  (let ((n (sksi-be-int octets start size)))
    (if (logbitp (1- (* 8 size)) n) (- n (ash 1 (* 8 size))) n)))

(defun sksi-c-string-end (octets start)
  (or (position 0 octets :start start)
      (error "A database server sent text that does not end.")))

(defun sksi-pg-error-fields (body)
  "The fields of an ErrorResponse: an alist from the field's letter to its text."
  (let ((fields nil) (i 0))
    (loop while (and (< i (length body)) (/= 0 (aref body i)))
          do (let ((end (sksi-c-string-end body (1+ i))))
               (push (cons (code-char (aref body i)) (sksi-utf8-string body (1+ i) end)) fields)
               (setf i (1+ end))))
    fields))

(defun sksi-pg-signal (body)
  (let* ((fields (sksi-pg-error-fields body))
         (state (or (cdr (assoc #\C fields)) ""))
         (message (format nil "PostgreSQL: ~a" (or (cdr (assoc #\M fields)) "an error"))))
    ;; class 22, data exception (a word compared with a number column), and
    ;; 42883/42804, no such comparison for the two types: no row has the value
    (if (or (and (>= (length state) 2) (string= "22" (subseq state 0 2)))
            (member state '("42883" "42804") :test #'string=))
        (error 'sksi-data-error :message message)
        (error "~a" message))))

(defun sksi-pg-md5-hex (octets)
  (sksi-hex (funcall (intern "MD5SUM-SEQUENCE" (or (find-package "SB-MD5")
                                                   (progn (require :sb-md5) (find-package "SB-MD5"))))
                     (coerce octets 'sksi-octets))))

(defun sksi-pg-scram (pg password mechanisms)
  "Authenticate by SCRAM-SHA-256 (RFC 5802, 7677), and check the server's
own proof that it knows the password."
  (unless (member "SCRAM-SHA-256" mechanisms :test #'string=)
    (error "The PostgreSQL server offers no way of signing in that Clyc has (~{~a~^, ~})." mechanisms))
  (let* ((nonce (sksi-base64-encode (sksi-random-octets 18)))
         (client-first-bare (format nil "n=,r=~a" nonce))
         (client-first (sksi-octets "n,," client-first-bare)))
    (sksi-pg-send pg #\p "SCRAM-SHA-256" 0 (list :int32 (length client-first)) client-first)
    (finish-output (sksi-pg-stream pg))
    (flet ((next (code)
             (multiple-value-bind (type body) (sksi-pg-receive pg)
               (when (char= type #\E) (sksi-pg-signal body))
               (unless (and (char= type #\R) (= code (sksi-be-int body 0 4)))
                 (error "The PostgreSQL server did not go on with the sign-in."))
               (sksi-utf8-string body 4)))
           (field (text name)
             (let ((start (search (format nil "~a=" name) text)))
               (loop while (and start (plusp start) (char/= #\, (char text (1- start))))
                     do (setf start (search (format nil "~a=" name) text :start2 (1+ start))))
               (unless start (error "The PostgreSQL server's sign-in message lacks ~a." name))
               (subseq text (+ start 2) (or (position #\, text :start start) (length text))))))
      (let* ((server-first (next 11))
             (server-nonce (field server-first "r"))
             (salt (sksi-base64-decode (field server-first "s")))
             (iterations (parse-integer (field server-first "i"))))
        (unless (and (> (length server-nonce) (length nonce))
                     (string= nonce (subseq server-nonce 0 (length nonce))))
          (error "The PostgreSQL server answered another sign-in than ours."))
        (unless (<= 1 iterations 10000000)
          (error "The PostgreSQL server asks for an impossible number of rounds."))
        (let* ((salted (sksi-pbkdf2-sha256 (sksi-octets password) salt iterations))
               (client-key (sksi-hmac-sha256 salted (sksi-octets "Client Key")))
               (stored-key (sksi-sha256 client-key))
               (final-bare (format nil "c=biws,r=~a" server-nonce))
               (auth-message (sksi-octets client-first-bare "," server-first "," final-bare))
               (proof (sksi-xor-octets client-key (sksi-hmac-sha256 stored-key auth-message)))
               (server-key (sksi-hmac-sha256 salted (sksi-octets "Server Key")))
               (expected (sksi-base64-encode (sksi-hmac-sha256 server-key auth-message))))
          (sksi-pg-send pg #\p (format nil "~a,p=~a" final-bare (sksi-base64-encode proof)))
          (finish-output (sksi-pg-stream pg))
          (let ((server-final (next 12)))
            (unless (string= expected (field server-final "v"))
              (error "The PostgreSQL server did not prove that it knows the password."))))))))

(defun sksi-pg-authenticate (pg user password host allow-cleartext?)
  "ALLOW-CLEARTEXT? says that the password may go as it is: the caller said
so, the server is on this machine, or the connection is encrypted and its
certificate was checked."
  (loop
    (multiple-value-bind (type body) (sksi-pg-receive pg)
      (case type
        (#\E (sksi-pg-signal body))
        (#\R
         (let ((code (sksi-be-int body 0 4)))
           (case code
             (0 (return))
             (3 (unless allow-cleartext?
                  (error "The PostgreSQL server on ~a asks for the password in the clear, and the connection is not encrypted with a checked certificate. Give :TLS T, or :ALLOW-CLEARTEXT-PASSWORD T to send it all the same." host))
                (unless password (error "The PostgreSQL server asks for a password; give :PASSWORD."))
                (sksi-pg-send pg #\p password 0)
                (finish-output (sksi-pg-stream pg)))
             (5 (unless password (error "The PostgreSQL server asks for a password; give :PASSWORD."))
                (sksi-pg-send pg #\p
                              "md5"
                              (sksi-pg-md5-hex
                               (sksi-octets (sksi-pg-md5-hex (sksi-octets password user))
                                            (subseq body 4 8)))
                              0)
                (finish-output (sksi-pg-stream pg)))
             (10 (unless password (error "The PostgreSQL server asks for a password; give :PASSWORD."))
                 (sksi-pg-scram pg password
                                (let ((names nil) (i 4))
                                  (loop while (and (< i (length body)) (/= 0 (aref body i)))
                                        do (let ((end (sksi-c-string-end body i)))
                                             (push (sksi-utf8-string body i end) names)
                                             (setf i (1+ end))))
                                  names)))
             (t (error "The PostgreSQL server asks for a way of signing in that Clyc has not (~d)." code)))))
        (t (error "The PostgreSQL server sent ~a before the sign-in was over." type))))))

(defun sksi-pg-until-ready (pg)
  "Read to ReadyForQuery; an error the server reported on the way is signalled after it."
  (let ((failure nil))
    (loop
      (multiple-value-bind (type body) (sksi-pg-receive pg)
        (case type
          (#\E (setf failure (or failure body)))
          (#\Z (return)))))
    (when failure (sksi-pg-signal failure))))

(defparameter *sksi-pg-number-types* '(20 21 23 26 700 701 1700)
  "The type numbers of int8, int2, int4, oid, float4, float8 and numeric.")

(defun sksi-pg-query (pg sql parameters)
  "Two values: the rows of the one statement SQL with PARAMETERS (texts) for
its $1, $2 ... places, and the column names."
  (let ((stream (sksi-pg-stream pg)))
    (sksi-pg-send pg #\P 0 sql 0 (list :int16 0))
    (apply #'sksi-pg-send pg #\B 0 0 (list :int16 0) (list :int16 (length parameters))
           (append (loop for parameter in parameters
                         for octets = (sksi-octets parameter)
                         append (list (list :int32 (length octets)) octets))
                   (list (list :int16 0))))
    (sksi-pg-send pg #\D (char-code #\P) 0)
    (sksi-pg-send pg #\E 0 (list :int32 0))
    (sksi-pg-send pg #\S)
    (finish-output stream)
    (let ((names nil) (numbers nil) (rows nil) (count 0) (failure nil))
      (loop
        (multiple-value-bind (type body) (sksi-pg-receive pg)
          (case type
            (#\E (setf failure (or failure body)))
            (#\Z (return))
            (#\T
             (let ((i 2))
               (dotimes (k (sksi-be-int body 0 2))
                 (let ((end (sksi-c-string-end body i)))
                   (push (sksi-utf8-string body i end) names)
                   (push (and (member (sksi-be-int body (+ end 1 6) 4) *sksi-pg-number-types*) t)
                         numbers)
                   (setf i (+ end 1 18))))
               (setf names (nreverse names) numbers (nreverse numbers))))
            (#\D
             (when (<= (incf count) (1+ *sksi-max-rows*))
               (let ((i 2) (row nil))
                 (loop for number? in numbers
                       do (let ((length (sksi-be-signed body i 4)))
                            (incf i 4)
                            (cond ((minusp length) (push "" row)) ; NULL says nothing
                                  (t (push (sksi-db-text-value
                                            (sksi-utf8-string body i (+ i length)) number?)
                                           row)
                                     (incf i length)))))
                 (push (nreverse row) rows)))))))
      (when failure (sksi-pg-signal failure))
      (values (nreverse rows) names))))

(defun sksi-pg-simple (pg sql)
  "Run the statements SQL, which Clyc wrote itself, and drop what they return."
  (sksi-pg-send pg #\Q sql 0)
  (finish-output (sksi-pg-stream pg))
  (sksi-pg-until-ready pg))

(defun sksi-postgresql-open (source)
  (let* ((spec (sksi-source-spec source))
         (host (getf spec :host)) (port (getf spec :port))
         (user (getf spec :user)) (database (getf spec :database))
         (socket (usocket:socket-connect host port :element-type '(unsigned-byte 8)
                                                   :timeout *sksi-connect-timeout*))
         (pg (make-sksi-pg :socket socket :stream (usocket:socket-stream socket)))
         (done? nil))
    (unwind-protect
         (progn
           (when (getf spec :tls)
             ;; SSLRequest; the server answers with one byte, S or N
             (sksi-pg-send pg nil (list :int32 80877103))
             (finish-output (sksi-pg-stream pg))
             (let ((answer (read-byte (sksi-pg-stream pg))))
               (unless (= answer (char-code #\S))
                 (error "The PostgreSQL server on ~a does not offer an encrypted connection." host))
               ;; nothing may follow that byte before the encryption starts
               (when (listen (sksi-pg-stream pg))
                 (error "The PostgreSQL server on ~a sent data before the encryption started." host)))
             (setf (sksi-pg-stream pg)
                   (sksi-tls-wrap socket host (getf spec :tls) (getf spec :tls-ca-file))))
           (sksi-pg-send pg nil (list :int32 196608)
                         "user" 0 user 0 "database" 0 database 0
                         "client_encoding" 0 "UTF8" 0 "application_name" 0 "Clyc" 0 0)
           (finish-output (sksi-pg-stream pg))
           (sksi-pg-authenticate pg user (getf spec :password) host
                                 (or (getf spec :allow-cleartext-password)
                                     (sksi-loopback-host-p host)
                                     (sksi-stream-verified-tls? (sksi-pg-stream pg))))
           (sksi-pg-until-ready pg)
           ;; read only, standard quoting, numbers and dates in a fixed form,
           ;; and a limit on how long a statement may run
           (sksi-pg-simple pg (format nil "SET default_transaction_read_only = on; ~
                                           SET standard_conforming_strings = on; ~
                                           SET client_encoding = 'UTF8'; ~
                                           SET datestyle = 'ISO'; ~
                                           SET extra_float_digits = 3; ~
                                           SET statement_timeout = ~d"
                                      (* 1000 *sksi-statement-timeout*)))
           (setf (sksi-source-handle source) pg)
           (unless (sksi-source-columns source)
             (setf (sksi-source-columns source)
                   (or (nth-value 1 (sksi-pg-query
                                     pg (format nil "SELECT * FROM ~a LIMIT 0"
                                                (sksi-postgresql-table-name (sksi-source-table source)))
                                     nil))
                       (error "The table ~a has no columns." (sksi-source-table source)))))
           (setf done? t)
           pg)
      (unless done?
        (setf (sksi-source-handle source) nil)
        (when (typep (sksi-pg-stream pg) 'sksi-tls-stream)
          (ignore-errors (close (sksi-pg-stream pg) :abort t)))
        (ignore-errors (usocket:socket-close socket))))))

(defun sksi-postgresql-table-name (table)
  "TABLE quoted; a name with one dot is a schema and a table."
  (let ((dot (position #\. table)))
    (if (and dot (plusp dot) (< (1+ dot) (length table))
             (not (find #\. table :start (1+ dot))))
        (format nil "~a.~a" (sksi-sql-identifier (subseq table 0 dot))
                (sksi-sql-identifier (subseq table (1+ dot))))
        (sksi-sql-identifier table))))

(defun sksi-postgresql-close (pg)
  (ignore-errors
   (sksi-pg-send pg #\X)
   (finish-output (sksi-pg-stream pg)))
  (when (typep (sksi-pg-stream pg) 'sksi-tls-stream)
    (ignore-errors (close (sksi-pg-stream pg))))
  (ignore-errors (usocket:socket-close (sksi-pg-socket pg))))

(defun sksi-postgresql-select (source constraints)
  (let ((columns (sksi-source-columns source)))
    (values
     (sksi-pg-query
      (sksi-source-handle source)
      (format nil "SELECT ~{~a~^, ~} FROM ~a~@[ WHERE ~{~a~^ AND ~}~] LIMIT ~d"
              (mapcar #'sksi-sql-identifier columns)
              (sksi-postgresql-table-name (sksi-source-table source))
              (loop for (name) in constraints
                    for index from 1
                    collect (format nil "~a = $~d" (sksi-sql-identifier name) index))
              (1+ *sksi-max-rows*))
      (mapcar (lambda (constraint) (sksi-db-parameter-text (cdr constraint))) constraints)))))

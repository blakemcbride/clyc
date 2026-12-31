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

;;; [Clyc] EXTENSION :sksi. NEW, not ported. MySQL and MariaDB as sources: the
;;; client/server protocol on a TCP socket. The rules are those at the head
;;; of clyc-sksi-db.lisp. In particular:
;;;  - the client does not ask for the multi-statement capability, so the
;;;    server refuses a second statement in one request;
;;;  - the session is set to standard quoting (ANSI_QUOTES and
;;;    NO_BACKSLASH_ESCAPES, UTF-8), which is what SKSI-SQL-SELECT writes: a
;;;    name in double quotes, a string in single quotes with a quote doubled
;;;    and no other character special;
;;;  - the session is set read only.
;;; Signing in: mysql_native_password and caching_sha2_password (also its
;;; full form, in which the password goes encrypted with the server's RSA
;;; key), and mysql_clear_password. The last two can give the password to
;;; whoever sits on the network path, so they are used only with a server on
;;; this machine unless the caller allows it.

(defstruct (sksi-my (:conc-name sksi-my-))
  socket stream (sequence 0))

(defparameter *sksi-my-max-packet* (* 256 1024 1024))

(defun sksi-my-read-packet (my)
  "The payload of the next packet (the pieces of a long one put together)."
  (let ((stream (sksi-my-stream my))
        (parts nil) (total 0))
    (loop
      (let* ((length (logior (read-byte stream) (ash (read-byte stream) 8) (ash (read-byte stream) 16)))
             (sequence (read-byte stream))
             (payload (make-array length :element-type '(unsigned-byte 8))))
        (unless (= length (read-sequence payload stream))
          (error "The MySQL server closed the connection."))
        (setf (sksi-my-sequence my) (ldb (byte 8 0) (1+ sequence)))
        (push payload parts)
        (incf total length)
        (when (> total *sksi-my-max-packet*)
          (error "The MySQL server sent a packet that is too long."))
        (when (< length #xffffff) (return))))
    (if (null (rest parts))
        (first parts)
        (apply #'sksi-octets (nreverse parts)))))

(defun sksi-my-write-packet (my payload)
  (let ((stream (sksi-my-stream my))
        (length (length payload)))
    (unless (< length #xffffff)
      (error "A statement too long for one MySQL packet."))
    (write-byte (ldb (byte 8 0) length) stream)
    (write-byte (ldb (byte 8 8) length) stream)
    (write-byte (ldb (byte 8 16) length) stream)
    (write-byte (sksi-my-sequence my) stream)
    (setf (sksi-my-sequence my) (ldb (byte 8 0) (1+ (sksi-my-sequence my))))
    (write-sequence payload stream)
    (finish-output stream)
    nil))

(defun sksi-le-int (octets start size)
  (let ((n 0))
    (dotimes (i size n)
      (setf n (logior n (ash (aref octets (+ start i)) (* 8 i)))))))

(defun sksi-le-octets (n size)
  (let ((out (make-array size :element-type '(unsigned-byte 8))))
    (dotimes (i size out)
      (setf (aref out i) (ldb (byte 8 (* 8 i)) n)))))

(defun sksi-my-lenenc (octets start)
  "Two values: the length-encoded number at START (NIL for the NULL mark) and where the next thing starts."
  (let ((first (aref octets start)))
    (cond ((< first #xfb) (values first (1+ start)))
          ((= first #xfb) (values nil (1+ start)))
          ((= first #xfc) (values (sksi-le-int octets (1+ start) 2) (+ start 3)))
          ((= first #xfd) (values (sksi-le-int octets (1+ start) 3) (+ start 4)))
          ((= first #xfe) (values (sksi-le-int octets (1+ start) 8) (+ start 9)))
          (t (error "The MySQL server sent a length that is none.")))))

(defun sksi-my-signal (payload)
  "Signal the error of an ERR packet."
  (let* ((code (sksi-le-int payload 1 2))
         (marked? (and (> (length payload) 3) (= (aref payload 3) (char-code #\#))))
         (message (sksi-utf8-string payload (if marked? 9 3))))
    (error "MySQL (~d): ~a" code message)))

(defun sksi-my-err-p (payload) (and (plusp (length payload)) (= #xff (aref payload 0))))
(defun sksi-my-eof-p (payload)
  (and (plusp (length payload)) (= #xfe (aref payload 0)) (< (length payload) 9)))

;;; RSA encryption with OAEP padding (SHA-1), for the full form of
;;; caching_sha2_password. The key is the server's public key, sent as PEM.

(defun sksi-expt-mod (base exponent modulus)
  (let ((result 1) (base (mod base modulus)))
    (loop while (plusp exponent)
          do (when (oddp exponent)
               (setf result (mod (* result base) modulus)))
             (setf base (mod (* base base) modulus)
                   exponent (ash exponent -1)))
    result))

(defun sksi-der-element (octets start)
  "Three values: the tag at START, where its content starts and where it ends."
  (let* ((tag (aref octets start))
         (first (aref octets (1+ start))))
    (if (< first #x80)
        (values tag (+ start 2) (+ start 2 first))
        (let* ((count (logand first #x7f))
               (length (sksi-be-int octets (+ start 2) count)))
          (values tag (+ start 2 count) (+ start 2 count length))))))

(defun sksi-rsa-public-key (pem)
  "Two values, the modulus and the exponent of the RSA public key PEM (the
text between the BEGIN PUBLIC KEY and END PUBLIC KEY lines is base64 of a
SubjectPublicKeyInfo)."
  (let* ((lines (remove-if (lambda (line) (or (zerop (length line)) (char= #\- (char line 0))))
                           (mapcar (lambda (line) (string-trim '(#\Space #\Return #\Tab) line))
                                   (let ((lines nil) (start 0))
                                     (loop for end = (position #\Newline pem :start start)
                                           do (push (subseq pem start (or end (length pem))) lines)
                                              (if end (setf start (1+ end)) (return)))
                                     (nreverse lines)))))
         (der (sksi-base64-decode (apply #'concatenate 'string lines))))
    (multiple-value-bind (tag start) (sksi-der-element der 0)
      (unless (= tag #x30) (error "The MySQL server's key is no public key."))
      (multiple-value-bind (tag2 start2 end2) (sksi-der-element der start)
        (declare (ignore start2))
        (unless (= tag2 #x30) (error "The MySQL server's key is no public key."))
        (multiple-value-bind (tag3 start3) (sksi-der-element der end2)
          (unless (= tag3 #x03) (error "The MySQL server's key is no public key."))
          ;; a bit string: one byte of unused bits, then the key itself
          (multiple-value-bind (tag4 start4) (sksi-der-element der (1+ start3))
            (unless (= tag4 #x30) (error "The MySQL server's key is no RSA key."))
            (multiple-value-bind (tag5 start5 end5) (sksi-der-element der start4)
              (multiple-value-bind (tag6 start6 end6) (sksi-der-element der end5)
                (unless (and (= tag5 #x02) (= tag6 #x02))
                  (error "The MySQL server's key is no RSA key."))
                (values (sksi-be-int der start5 (- end5 start5))
                        (sksi-be-int der start6 (- end6 start6)))))))))))

(defun sksi-mgf1-sha1 (seed length)
  (let ((out (make-array 0 :element-type '(unsigned-byte 8) :adjustable t :fill-pointer 0)))
    (loop for counter from 0
          while (< (length out) length)
          do (loop for byte across (sksi-sha1 (sksi-octets seed (ldb (byte 8 24) counter)
                                                           (ldb (byte 8 16) counter)
                                                           (ldb (byte 8 8) counter)
                                                           (ldb (byte 8 0) counter)))
                   do (vector-push-extend byte out)))
    (subseq (coerce out 'sksi-octets) 0 length)))

(defun sksi-rsa-oaep-encrypt (message modulus exponent)
  (let* ((k (ceiling (integer-length modulus) 8))
         (hash-length 20)
         (padding (- k (length message) (* 2 hash-length) 2)))
    (when (minusp padding)
      (error "The password is too long for the MySQL server's key."))
    (let* ((db (sksi-octets (sksi-sha1 (sksi-octets))
                            (make-array padding :element-type '(unsigned-byte 8) :initial-element 0)
                            1 message))
           (seed (sksi-random-octets hash-length))
           (masked-db (sksi-xor-octets db (sksi-mgf1-sha1 seed (length db))))
           (masked-seed (sksi-xor-octets seed (sksi-mgf1-sha1 masked-db hash-length)))
           (em (sksi-octets 0 masked-seed masked-db))
           (c (sksi-expt-mod (sksi-be-int em 0 (length em)) exponent modulus))
           (out (make-array k :element-type '(unsigned-byte 8))))
      (dotimes (i k out)
        (setf (aref out i) (ldb (byte 8 (* 8 (- k 1 i))) c))))))

;;; Signing in

(defun sksi-my-native-scramble (password nonce)
  "SHA1(password) XOR SHA1(nonce, SHA1(SHA1(password)))"
  (if (or (null password) (string= password ""))
      (sksi-octets)
      (let ((stage1 (sksi-sha1 (sksi-octets password))))
        (sksi-xor-octets stage1 (sksi-sha1 (sksi-octets nonce (sksi-sha1 stage1)))))))

(defun sksi-my-sha2-scramble (password nonce)
  "SHA256(password) XOR SHA256(SHA256(SHA256(password)), nonce)"
  (if (or (null password) (string= password ""))
      (sksi-octets)
      (let ((stage1 (sksi-sha256 (sksi-octets password))))
        (sksi-xor-octets stage1 (sksi-sha256 (sksi-octets (sksi-sha256 stage1) nonce))))))

(defun sksi-my-nonce (data)
  "The 20 bytes of the server's challenge in DATA (which may end in a zero)."
  (subseq data 0 (min 20 (length data))))

(defun sksi-my-auth-response (plugin password nonce exposed-ok? host)
  (cond ((string= plugin "mysql_native_password") (sksi-my-native-scramble password nonce))
        ((string= plugin "caching_sha2_password") (sksi-my-sha2-scramble password nonce))
        ((string= plugin "mysql_clear_password")
         (unless exposed-ok?
           (error "The MySQL server on ~a asks for the password in the clear, and the connection is not encrypted. Give :ALLOW-CLEARTEXT-PASSWORD T to send it all the same." host))
         (sksi-octets (or password "") 0))
        (t (error "The MySQL server asks for a way of signing in that Clyc has not (~a)." plugin))))

(defun sksi-my-finish-sign-in (my plugin password nonce exposed-ok? host)
  (loop
   (tagbody
    (let ((payload (sksi-my-read-packet my)))
      (cond ((sksi-my-err-p payload) (sksi-my-signal payload))
            ((zerop (length payload)) (error "The MySQL server sent an empty packet."))
            ((= 0 (aref payload 0)) (return))
            ;; change to another way of signing in
            ((= #xfe (aref payload 0))
             (let ((end (sksi-c-string-end payload 1)))
               (setf plugin (sksi-utf8-string payload 1 end)
                     nonce (sksi-my-nonce (subseq payload (1+ end))))
               (sksi-my-write-packet my (sksi-my-auth-response plugin password nonce exposed-ok? host))))
            ;; more to say in caching_sha2_password
            ((and (= 1 (aref payload 0)) (string= plugin "caching_sha2_password"))
             (cond ((and (= 2 (length payload)) (= 3 (aref payload 1)))) ; the server knew us: OK follows
                   ((and (= 2 (length payload)) (= 4 (aref payload 1)))
                    ;; the full form: the password, encrypted with the
                    ;; server's key, which it sends on request
                    (unless exposed-ok?
                      (error "The MySQL server on ~a asks for the full sign-in, which gives the password to whoever the other end is, and the connection is not encrypted with a checked certificate. Give :TLS T, or :ALLOW-CLEARTEXT-PASSWORD T to do that all the same." host))
                    ;; on an encrypted connection the password goes as it is
                    (when (typep (sksi-my-stream my) 'sksi-tls-stream)
                      (sksi-my-write-packet my (sksi-octets (or password "") 0))
                      (go :next))
                    (sksi-my-write-packet my (sksi-octets 2))
                    (let ((key (sksi-my-read-packet my)))
                      (when (sksi-my-err-p key) (sksi-my-signal key))
                      (unless (and (plusp (length key)) (= 1 (aref key 0)))
                        (error "The MySQL server did not send its key."))
                      (multiple-value-bind (modulus exponent)
                          (sksi-rsa-public-key (sksi-utf8-string key 1))
                        (let* ((clear (sksi-octets (or password "") 0))
                               (mixed (make-array (length clear) :element-type '(unsigned-byte 8))))
                          (dotimes (i (length clear))
                            (setf (aref mixed i)
                                  (logxor (aref clear i) (aref nonce (mod i (length nonce))))))
                          (sksi-my-write-packet my (sksi-rsa-oaep-encrypt mixed modulus exponent))))))
                   (t (error "The MySQL server went on with the sign-in in a way Clyc does not know."))))
            (t (error "The MySQL server went on with the sign-in in a way Clyc does not know."))))
    :next)))

(defun sksi-mysql-open (source)
  (let* ((spec (sksi-source-spec source))
         (host (getf spec :host)) (port (getf spec :port))
         (user (getf spec :user)) (database (getf spec :database))
         (password (getf spec :password))
         (tls (getf spec :tls))
         (exposed-ok? (or (getf spec :allow-cleartext-password) (sksi-loopback-host-p host)
                          ;; the certificate will be checked before anything is sent
                          (eq tls :verify)))
         (socket (usocket:socket-connect host port :element-type '(unsigned-byte 8)
                                                   :timeout *sksi-connect-timeout*))
         (my (make-sksi-my :socket socket :stream (usocket:socket-stream socket)))
         (done? nil))
    (unwind-protect
         (let ((greeting (sksi-my-read-packet my)))
           (when (sksi-my-err-p greeting) (sksi-my-signal greeting))
           (unless (= 10 (aref greeting 0))
             (error "The MySQL server speaks a protocol Clyc does not (~d)." (aref greeting 0)))
           (let* ((i (1+ (sksi-c-string-end greeting 1))) ; after the version text
                  (part1 (subseq greeting (+ i 4) (+ i 12)))
                  (i (+ i 4 8 1))
                  (capabilities (logior (sksi-le-int greeting i 2)
                                        (if (> (length greeting) (+ i 5))
                                            (ash (sksi-le-int greeting (+ i 5) 2) 16)
                                            0)))
                  (auth-length (if (> (length greeting) (+ i 7)) (aref greeting (+ i 7)) 0))
                  (i (+ i 2 1 2 2 1 10))
                  (part2-length (max 13 (- auth-length 8)))
                  (part2 (if (< i (length greeting))
                             (subseq greeting i (min (length greeting) (+ i part2-length)))
                             (sksi-octets)))
                  (i (+ i part2-length))
                  (plugin (if (and (logbitp 19 capabilities) (< i (length greeting)))
                              (sksi-utf8-string greeting i (or (position 0 greeting :start i)
                                                               (length greeting)))
                              "mysql_native_password"))
                  (nonce (sksi-my-nonce (sksi-octets part1 part2)))
                  (response (sksi-my-auth-response plugin password nonce exposed-ok? host)))
             (unless (logbitp 9 capabilities)
               (error "The MySQL server is too old (it has not protocol 4.1)."))
             (when tls
               (unless (logbitp 11 capabilities)
                 (error "The MySQL server on ~a does not offer an encrypted connection." host))
               ;; the short form of the answer, with the SSL capability, and
               ;; then the encryption starts
               (sksi-my-write-packet
                my
                (sksi-octets (sksi-le-octets (logior #x1 #x8 #x200 #x800 #x2000 #x8000 #x80000) 4)
                             (sksi-le-octets #xffffff 4)
                             45
                             (make-array 23 :element-type '(unsigned-byte 8) :initial-element 0)))
               (when (listen (sksi-my-stream my))
                 (error "The MySQL server on ~a sent data before the encryption started." host))
               (setf (sksi-my-stream my)
                     (sksi-tls-wrap socket host tls (getf spec :tls-ca-file))))
             ;; long password, with a database, protocol 4.1, transactions,
             ;; secure connection, plugin authentication. Not multi-statements.
             (sksi-my-write-packet
              my
              (sksi-octets (sksi-le-octets (logior #x1 #x8 #x200 (if tls #x800 0)
                                                   #x2000 #x8000 #x80000)
                                           4)
                           (sksi-le-octets #xffffff 4)
                           45           ; utf8mb4
                           (make-array 23 :element-type '(unsigned-byte 8) :initial-element 0)
                           user 0
                           (length response) response
                           database 0
                           plugin 0))
             (sksi-my-finish-sign-in my plugin password nonce exposed-ok? host))
           (setf (sksi-source-handle source) my)
           (sksi-mysql-query my "SET NAMES utf8mb4")
           (sksi-mysql-query my "SET SESSION sql_mode = CONCAT(@@sql_mode, ',ANSI_QUOTES,NO_BACKSLASH_ESCAPES')")
           (sksi-mysql-query my "SET SESSION TRANSACTION READ ONLY")
           ;; the limit on a statement's time has another name in each of the two
           (or (ignore-errors
                (sksi-mysql-query my (format nil "SET SESSION max_execution_time = ~d"
                                             (* 1000 *sksi-statement-timeout*)))
                t)
               (ignore-errors
                (sksi-mysql-query my (format nil "SET SESSION max_statement_time = ~d"
                                             *sksi-statement-timeout*))))
           ;; the settings the quoting rests on are checked, not assumed
           (let ((mode (first (first (sksi-mysql-query my "SELECT @@SESSION.sql_mode")))))
             (unless (and (stringp mode) (search "ANSI_QUOTES" mode) (search "NO_BACKSLASH_ESCAPES" mode))
               (error "The MySQL server did not take the standard quoting.")))
           (unless (sksi-source-columns source)
             (setf (sksi-source-columns source)
                   (or (nth-value 1 (sksi-mysql-query
                                     my (format nil "SELECT * FROM ~a LIMIT 0"
                                                (sksi-postgresql-table-name (sksi-source-table source)))))
                       (error "The table ~a has no columns." (sksi-source-table source)))))
           (setf done? t)
           my)
      (unless done?
        (setf (sksi-source-handle source) nil)
        (when (typep (sksi-my-stream my) 'sksi-tls-stream)
          (ignore-errors (close (sksi-my-stream my) :abort t)))
        (ignore-errors (usocket:socket-close socket))))))

(defun sksi-mysql-close (my)
  (ignore-errors
   (setf (sksi-my-sequence my) 0)
   (sksi-my-write-packet my (sksi-octets 1))) ; COM_QUIT
  (when (typep (sksi-my-stream my) 'sksi-tls-stream)
    (ignore-errors (close (sksi-my-stream my))))
  (ignore-errors (usocket:socket-close (sksi-my-socket my))))

(defparameter *sksi-my-number-types* '(0 1 2 3 4 5 8 9 13 246)
  "DECIMAL, TINY, SHORT, LONG, FLOAT, DOUBLE, LONGLONG, INT24, YEAR, NEWDECIMAL.")

(defun sksi-mysql-query (my sql)
  "Two values: the rows of the one statement SQL (text Clyc wrote), and the column names."
  (when (find (code-char 0) sql)
    (error "A statement with a null character."))
  (setf (sksi-my-sequence my) 0)
  (sksi-my-write-packet my (sksi-octets 3 sql)) ; COM_QUERY
  (let ((first (sksi-my-read-packet my)))
    (cond ((sksi-my-err-p first) (sksi-my-signal first))
          ((= 0 (aref first 0)) (values nil nil)) ; OK: a statement with no rows
          (t
           (let ((width (sksi-my-lenenc first 0))
                 (names nil) (numbers nil) (rows nil) (count 0))
             (dotimes (k width)
               (let ((definition (sksi-my-read-packet my))
                     (i 0) (name nil))
                 ;; catalog, schema, table, original table, name, original name
                 (dotimes (field 6)
                   (multiple-value-bind (length next) (sksi-my-lenenc definition i)
                     (when (= field 4)
                       (setf name (sksi-utf8-string definition next (+ next length))))
                     (setf i (+ next length))))
                 (push name names)
                 ;; a mark, the character set (2), the length (4), the type
                 (push (and (member (aref definition (+ i 1 2 4)) *sksi-my-number-types*) t)
                       numbers)))
             (setf names (nreverse names) numbers (nreverse numbers))
             (let ((end (sksi-my-read-packet my)))
               (when (sksi-my-err-p end) (sksi-my-signal end))
               (unless (sksi-my-eof-p end)
                 (error "The MySQL server did not end the list of columns.")))
             (loop
               (let ((packet (sksi-my-read-packet my)))
                 (cond ((sksi-my-err-p packet) (sksi-my-signal packet))
                       ((sksi-my-eof-p packet) (return))
                       ((<= (incf count) (1+ *sksi-max-rows*))
                        (let ((i 0) (row nil))
                          (dolist (number? numbers)
                            (multiple-value-bind (length next) (sksi-my-lenenc packet i)
                              (cond ((null length) (push "" row) (setf i next)) ; NULL says nothing
                                    (t (push (sksi-db-text-value
                                              (sksi-utf8-string packet next (+ next length)) number?)
                                             row)
                                       (setf i (+ next length))))))
                          (push (nreverse row) rows))))))
             (values (nreverse rows) names))))))

(defun sksi-mysql-select (source constraints)
  (values
   (sksi-mysql-query
    (sksi-source-handle source)
    (format nil "SELECT ~{~a~^, ~} FROM ~a~@[ WHERE ~{~a~^ AND ~}~] LIMIT ~d"
            (mapcar #'sksi-sql-identifier (sksi-source-columns source))
            (sksi-postgresql-table-name (sksi-source-table source))
            (loop for (name . value) in constraints
                  collect (format nil "~a = ~a" (sksi-sql-identifier name)
                                  (sksi-sql-literal (if (stringp value)
                                                        value
                                                        (let ((text (sksi-db-parameter-text value)))
                                                          (or (sksi-csv-number text) value))))))
            (1+ *sksi-max-rows*)))))

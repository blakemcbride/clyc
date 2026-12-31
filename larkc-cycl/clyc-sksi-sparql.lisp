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

;;; [Clyc] EXTENSION :sksi. NEW, not ported. A SPARQL endpoint as a source:
;;; the triples of an RDF store somewhere on the network, as rows of the
;;; columns "s", "p", "o" and "otype" (the same as an N-Triples file gives).
;;; A question becomes one SELECT over one triple pattern, sent by HTTP POST
;;; (the SPARQL 1.1 protocol), and the answer is read as SPARQL JSON results.
;;;
;;; The rules are those of the database drivers (clyc-sksi-db.lisp): the
;;; endpoint is the one SKSI-REGISTER-SOURCE was given at the Lisp prompt and
;;; no other (a redirect to somewhere else is not followed); only SELECTs that
;;; Clyc writes are sent; an https address is encrypted with the certificate
;;; checked unless the caller says otherwise; a password (HTTP Basic) goes
;;; only to this machine or over such a connection. The HTTP client and the
;;; JSON reader are written here and do nothing but this.

;;; ------------------------------------------------------------------
;;; JSON, read without the Lisp reader. Objects are alists with string keys,
;;; arrays are vectors, true :TRUE, false :FALSE, null :NULL.

(defparameter *sksi-json-max-depth* 64)

(defun sksi-json-parse (text)
  (let ((i 0) (length (length text)))
    (labels ((fail (what) (error "No JSON (~a at character ~d)." what i))
             (skip ()
               (loop while (and (< i length) (member (char text i) '(#\Space #\Tab #\Newline #\Return)))
                     do (incf i)))
             (expect (word value)
               (if (and (<= (+ i (length word)) length)
                        (string= word text :start2 i :end2 (+ i (length word))))
                   (progn (incf i (length word)) value)
                   (fail "an unknown word")))
             (hex4 ()
               (unless (<= (+ i 4) length) (fail "a short escape"))
               (prog1 (or (ignore-errors (parse-integer text :start i :end (+ i 4) :radix 16))
                          (fail "a bad escape"))
                 (incf i 4)))
             (parse-string ()
               (incf i)
               (let ((out (make-string-output-stream)))
                 (loop
                   (when (>= i length) (fail "a string that does not end"))
                   (let ((char (char text i)))
                     (incf i)
                     (cond ((char= char #\") (return))
                           ((char= char #\\)
                            (when (>= i length) (fail "an escape at the end"))
                            (let ((kind (char text i)))
                              (incf i)
                              (case kind
                                (#\n (write-char #\Newline out))
                                (#\t (write-char #\Tab out))
                                (#\r (write-char #\Return out))
                                (#\b (write-char #\Backspace out))
                                (#\f (write-char #\Page out))
                                ((#\" #\\ #\/) (write-char kind out))
                                (#\u
                                 (let ((code (hex4)))
                                   ;; two halves of one character
                                   (when (and (<= #xD800 code #xDBFF)
                                              (< (1+ i) length)
                                              (char= (char text i) #\\) (char= (char text (1+ i)) #\u))
                                     (incf i 2)
                                     (let ((low (hex4)))
                                       (if (<= #xDC00 low #xDFFF)
                                           (setf code (+ #x10000 (ash (- code #xD800) 10) (- low #xDC00)))
                                           (fail "half a character"))))
                                   (when (<= #xD800 code #xDFFF) (fail "half a character"))
                                   (write-char (code-char code) out)))
                                (t (fail "an escape that is none")))))
                           (t (write-char char out)))))
                 (get-output-stream-string out)))
             (parse-number ()
               (let ((start i))
                 (loop while (and (< i length) (find (char text i) "+-0123456789.eE"))
                       do (incf i))
                 (let ((token (subseq text start i)))
                   (or (sksi-csv-number token)
                       (sksi-exponent-number token)
                       (fail "a number that is none")))))
             (value (depth)
               (when (> depth *sksi-json-max-depth*) (fail "nesting too deep"))
               (skip)
               (when (>= i length) (fail "the end"))
               (let ((char (char text i)))
                 (cond ((char= char #\{)
                        (incf i)
                        (let ((pairs nil))
                          (skip)
                          (if (and (< i length) (char= (char text i) #\}))
                              (incf i)
                              (loop
                                (skip)
                                (unless (and (< i length) (char= (char text i) #\")) (fail "a key that is no string"))
                                (let ((key (parse-string)))
                                  (skip)
                                  (unless (and (< i length) (char= (char text i) #\:)) (fail "no colon"))
                                  (incf i)
                                  (push (cons key (value (1+ depth))) pairs))
                                (skip)
                                (cond ((and (< i length) (char= (char text i) #\,)) (incf i))
                                      ((and (< i length) (char= (char text i) #\})) (incf i) (return))
                                      (t (fail "an object that does not end")))))
                          (nreverse pairs)))
                       ((char= char #\[)
                        (incf i)
                        (let ((items nil))
                          (skip)
                          (if (and (< i length) (char= (char text i) #\]))
                              (incf i)
                              (loop
                                (push (value (1+ depth)) items)
                                (skip)
                                (cond ((and (< i length) (char= (char text i) #\,)) (incf i))
                                      ((and (< i length) (char= (char text i) #\])) (incf i) (return))
                                      (t (fail "an array that does not end")))))
                          (coerce (nreverse items) 'vector)))
                       ((char= char #\") (parse-string))
                       ((char= char #\t) (expect "true" :true))
                       ((char= char #\f) (expect "false" :false))
                       ((char= char #\n) (expect "null" :null))
                       (t (parse-number))))))
      (prog1 (value 0)
        (skip)
        (when (< i length) (fail "something after the value"))))))

(defun sksi-json-get (object key)
  (and (listp object) (cdr (assoc key object :test #'string=))))

;;; ------------------------------------------------------------------
;;; HTTP: one POST, one answer, the connection closed after it

(defparameter *sksi-http-max-response* (* 256 1024 1024))

(defun sksi-parse-url (url)
  "A plist of :SCHEME (\"http\" or \"https\"), :HOST, :PORT and :PATH for URL."
  (let* ((scheme-end (or (search "://" url) (error "~s is no address: it must begin http:// or https://." url)))
         (scheme (string-downcase (subseq url 0 scheme-end)))
         (rest-start (+ scheme-end 3))
         (path-start (or (position #\/ url :start rest-start) (length url)))
         (authority (subseq url rest-start path-start))
         (path (if (< path-start (length url)) (subseq url path-start) "/")))
    (unless (member scheme '("http" "https") :test #'string=)
      (error "~s is no address Clyc can ask: only http and https." url))
    (when (or (find #\@ authority) (zerop (length authority)))
      (error "~s: give the host without a user name; a password goes in :PASSWORD." url))
    (when (some (lambda (char) (or (char<= char #\Space) (char= char (code-char 127)))) url)
      (error "An address has no spaces or control characters."))
    (when (find #\# path)
      (setf path (subseq path 0 (position #\# path))))
    (let* ((bracket (and (plusp (length authority)) (char= #\[ (char authority 0))
                         (position #\] authority)))
           (colon (position #\: authority :from-end t :start (or bracket 0)))
           (host (cond (bracket (subseq authority 1 bracket))
                       (colon (subseq authority 0 colon))
                       (t authority)))
           (port (if colon
                     (or (ignore-errors (parse-integer authority :start (1+ colon)))
                         (error "~s has a port that is no number." url))
                     (if (string= scheme "https") 443 80))))
      (unless (typep port '(integer 1 65535)) (error "~s has an impossible port." url))
      (list :scheme scheme :host host :port port :path path))))

(defun sksi-percent-encode (string)
  (with-output-to-string (out)
    (loop for byte across (sb-ext:string-to-octets string :external-format :utf-8)
          do (let ((char (code-char byte)))
               (if (and (< byte 128) (or (alphanumericp char) (find char "-._~")))
                   (write-char char out)
                   (format out "%~2,'0X" byte))))))

(defun sksi-http-read-line (stream)
  "The next line of a header, without its line end, as a string of the bytes."
  (let ((out (make-string-output-stream)) (count 0))
    (loop
      (let ((byte (read-byte stream nil nil)))
        (cond ((null byte) (return))
              ((= byte 10) (return))
              ((= byte 13))
              (t (when (> (incf count) 16384) (error "A header line of the answer is too long."))
                 (write-char (code-char byte) out)))))
    (get-output-stream-string out)))

(defun sksi-http-read-body (stream headers)
  (let ((out (make-array 4096 :element-type '(unsigned-byte 8) :adjustable t :fill-pointer 0)))
    (flet ((take (count)
             (let ((buffer (make-array (min count 65536) :element-type '(unsigned-byte 8))))
               (loop while (plusp count)
                     do (let ((got (read-sequence buffer stream :end (min count (length buffer)))))
                          (when (zerop got) (error "The answer stopped before its end."))
                          (when (> (+ (length out) got) *sksi-http-max-response*)
                            (error "The answer is longer than ~:d bytes." *sksi-http-max-response*))
                          (loop for k from 0 below got do (vector-push-extend (aref buffer k) out))
                          (decf count got))))))
      (cond ((search "chunked" (string-downcase (or (cdr (assoc "transfer-encoding" headers :test #'string=)) "")))
             (loop
               (let* ((line (sksi-http-read-line stream))
                      (size (or (ignore-errors
                                 (parse-integer line :end (or (position #\; line) (length line)) :radix 16))
                                (error "The answer is cut into pieces in a way that cannot be read."))))
                 (when (zerop size)
                   (loop until (string= "" (sksi-http-read-line stream)))
                   (return))
                 (take size)
                 (sksi-http-read-line stream))))
            ((assoc "content-length" headers :test #'string=)
             (let ((length (or (ignore-errors (parse-integer (string-trim " " (cdr (assoc "content-length" headers :test #'string=)))))
                               (error "The answer has a length that is no number."))))
               (when (> length *sksi-http-max-response*)
                 (error "The answer is longer than ~:d bytes." *sksi-http-max-response*))
               (take length)))
            (t
             (let ((buffer (make-array 65536 :element-type '(unsigned-byte 8))))
               (loop for got = (read-sequence buffer stream)
                     while (plusp got)
                     do (when (> (+ (length out) got) *sksi-http-max-response*)
                          (error "The answer is longer than ~:d bytes." *sksi-http-max-response*))
                        (loop for k from 0 below got do (vector-push-extend (aref buffer k) out)))))))
    (coerce out 'sksi-octets)))

(defun sksi-http-post (spec body content-type accept)
  "POST BODY (a string) to the address of SPEC. Two values: the status and
the body of the answer as a string. A redirect is not followed."
  (let* ((host (getf spec :host)) (port (getf spec :port))
         (https? (string= "https" (getf spec :scheme)))
         (octets (sb-ext:string-to-octets body :external-format :utf-8))
         (socket (usocket:socket-connect host port :element-type '(unsigned-byte 8)
                                                   :timeout *sksi-connect-timeout*))
         (stream (usocket:socket-stream socket)))
    (unwind-protect
         (handler-case
             (sb-ext:with-timeout (* 2 *sksi-statement-timeout*)
               (when https?
                 (setf stream (sksi-tls-wrap socket host (getf spec :tls) (getf spec :tls-ca-file))))
               (let ((head
                       (with-output-to-string (out)
                         (flet ((line (control &rest args)
                                  (apply #'format out control args)
                                  (write-char #\Return out) (write-char #\Newline out)))
                           (line "POST ~a HTTP/1.1" (getf spec :path))
                           (line "Host: ~a~@[:~d~]" (if (find #\: host) (format nil "[~a]" host) host)
                                 (and (/= port (if https? 443 80)) port))
                           (line "User-Agent: Clyc")
                           (line "Accept: ~a" accept)
                           (line "Accept-Encoding: identity")
                           (line "Content-Type: ~a" content-type)
                           (line "Content-Length: ~d" (length octets))
                           (when (getf spec :user)
                             (unless (or (getf spec :allow-cleartext-password)
                                         (sksi-loopback-host-p host)
                                         (sksi-stream-verified-tls? stream))
                               (error "The password for ~a would go in the clear: the connection is not encrypted with a checked certificate. Use an https address, or give :ALLOW-CLEARTEXT-PASSWORD T." host))
                             (line "Authorization: Basic ~a"
                                   (sksi-base64-encode
                                    (sksi-octets (getf spec :user) ":" (or (getf spec :password) "")))))
                           (line "Connection: close")
                           (line "")))))
                 (write-sequence (sb-ext:string-to-octets head :external-format :latin-1) stream)
                 (write-sequence octets stream)
                 (finish-output stream))
               (let* ((status-line (sksi-http-read-line stream))
                      (status (or (and (> (length status-line) 12)
                                       (string= "HTTP/1." status-line :end2 7)
                                       (ignore-errors (parse-integer status-line :start 9 :end 12)))
                                  (error "~a did not answer in HTTP." host)))
                      (headers (loop for line = (sksi-http-read-line stream)
                                     for count from 0
                                     until (string= line "")
                                     do (when (> count 500) (error "The answer has too many header lines."))
                                     collect (let ((colon (or (position #\: line) (length line))))
                                               (cons (string-downcase (subseq line 0 colon))
                                                     (string-trim " " (subseq line (min (length line) (1+ colon)))))))))
                 (values status
                         (sb-ext:octets-to-string (sksi-http-read-body stream headers)
                                                  :external-format :utf-8))))
           (sb-ext:timeout ()
             (error "~a did not answer in ~d seconds." host (* 2 *sksi-statement-timeout*))))
      (when (typep stream 'sksi-tls-stream)
        (ignore-errors (close stream :abort t)))
      (ignore-errors (usocket:socket-close socket)))))

;;; ------------------------------------------------------------------
;;; SPARQL

(defparameter *sksi-sparql-columns* '("s" "p" "o" "otype"))

(defun sksi-sparql-iri (string)
  "STRING written as an IRI, or NIL when it cannot be one."
  (and (stringp string)
       (plusp (length string))
       (notany (lambda (char) (or (char<= char #\Space) (find char "<>\"{}|^`\\"))) string)
       (find #\: string)
       (format nil "<~a>" string)))

(defun sksi-sparql-string (string)
  (with-output-to-string (out)
    (write-char #\" out)
    (loop for char across string
          do (case char
               (#\" (write-string "\\\"" out))
               (#\\ (write-string "\\\\" out))
               (#\Newline (write-string "\\n" out))
               (#\Return (write-string "\\r" out))
               (#\Tab (write-string "\\t" out))
               (t (if (< (char-code char) 32)
                      (format out "\\u~4,'0X" (char-code char))
                      (write-char char out)))))
    (write-char #\" out)))

(defun sksi-sparql-number (number)
  (if (integerp number)
      (format nil "~d" number)
      (let ((text (sksi-sql-literal number)))
        ;; SPARQL writes an exponent with e, and a double needs one or a point
        (substitute #\e #\d text))))

(defun sksi-sparql-query (constraints &optional graph (limit (1+ *sksi-max-rows*)))
  "The SELECT for the triples that have CONSTRAINTS (on the columns s, p, o
and otype), or :NONE when no triple can have them."
  (let ((s (assoc "s" constraints :test #'string=))
        (p (assoc "p" constraints :test #'string=))
        (o (assoc "o" constraints :test #'string=))
        (otype (cdr (assoc "otype" constraints :test #'string=)))
        (values nil) (filters nil))
    (flet ((bound-iri (variable value)
             (cond ((and (stringp value) (> (length value) 2) (string= "_:" value :end2 2))
                    ;; a blank node has no name to ask by: tested on the rows
                    (push (format nil "isBlank(~a)" variable) filters))
                   ((sksi-sparql-iri value)
                    (push (format nil "VALUES ~a { ~a }" variable (sksi-sparql-iri value)) values))
                   (t (return-from sksi-sparql-query :none)))))
      (when s (bound-iri "?s" (cdr s)))
      (when p
        (if (sksi-sparql-iri (cdr p))
            (push (format nil "VALUES ?p { ~a }" (sksi-sparql-iri (cdr p))) values)
            (return-from sksi-sparql-query :none)))
      (when (and otype (not (member otype '("iri" "bnode" "literal") :test #'equal)))
        (return-from sksi-sparql-query :none))
      (cond ((and o (equal otype "iri")) (bound-iri "?o" (cdr o)))
            ((and o (equal otype "bnode")) (push "isBlank(?o)" filters))
            ((and o (numberp (cdr o)))
             (push (format nil "?o = ~a" (sksi-sparql-number (cdr o))) filters))
            ((and o (stringp (cdr o)))
             (push (format nil "str(?o) = ~a" (sksi-sparql-string (cdr o))) filters)
             (when (equal otype "literal") (push "isLiteral(?o)" filters)))
            (o (return-from sksi-sparql-query :none))
            ((equal otype "iri") (push "isIRI(?o)" filters))
            ((equal otype "bnode") (push "isBlank(?o)" filters))
            ((equal otype "literal") (push "isLiteral(?o)" filters))))
    (format nil "SELECT ?s ?p ?o~@[ FROM ~a~] WHERE { ~{~a ~}?s ?p ?o .~{ FILTER(~a)~} } LIMIT ~d"
            (and graph (or (sksi-sparql-iri graph) (error "~s is no IRI of a graph." graph)))
            (nreverse values) (nreverse filters) limit)))

(defparameter *sksi-xsd* "http://www.w3.org/2001/XMLSchema#")

(defun sksi-sparql-term (binding)
  "Two values for one term of a JSON result: the value, and \"iri\", \"bnode\" or \"literal\"."
  (let ((type (sksi-json-get binding "type"))
        (value (sksi-json-get binding "value")))
    (unless (and (stringp type) (stringp value))
      (error "The endpoint's answer has a term that is none."))
    (cond ((string= type "uri") (values value "iri"))
          ((string= type "bnode") (values (format nil "_:~a" value) "bnode"))
          ((member type '("literal" "typed-literal") :test #'string=)
           (let ((datatype (sksi-json-get binding "datatype")))
             (values
              (or (and (stringp datatype)
                       (> (length datatype) (length *sksi-xsd*))
                       (string= *sksi-xsd* datatype :end2 (length *sksi-xsd*))
                       (member (subseq datatype (length *sksi-xsd*)) *sksi-xsd-number-types*
                               :test #'string=)
                       (let ((number (or (sksi-csv-number value) (sksi-exponent-number value))))
                         (and number (sksi-normal-number number))))
                  value)
              "literal")))
          (t (error "The endpoint's answer has a term of an unknown kind (~a)." type)))))

(defun sksi-sparql-rows (text)
  "The rows of the SPARQL JSON results TEXT."
  (let* ((json (sksi-json-parse text))
         (bindings (sksi-json-get (sksi-json-get json "results") "bindings")))
    (unless (vectorp bindings)
      (error "The endpoint's answer is no table of results."))
    (loop for binding across bindings
          for s = (sksi-json-get binding "s")
          for p = (sksi-json-get binding "p")
          for o = (sksi-json-get binding "o")
          when (and s p o)
            collect (multiple-value-bind (object kind) (sksi-sparql-term o)
                      (list (sksi-sparql-term s) (sksi-sparql-term p) object kind)))))

(defun sksi-sparql-select (source constraints)
  (let* ((spec (sksi-source-spec source))
         (query (sksi-sparql-query constraints (getf spec :graph))))
    (if (eq query :none)
        nil
        (multiple-value-bind (status body)
            (sksi-http-post spec (format nil "query=~a" (sksi-percent-encode query))
                            "application/x-www-form-urlencoded"
                            "application/sparql-results+json")
          (unless (= status 200)
            (error "The endpoint ~a answered ~d~@[: ~a~]." (getf spec :host) status
                   (and (plusp (length body))
                        (remove #\Newline (subseq body 0 (min 200 (length body)))))))
          (sksi-sparql-rows body)))))

(defun sksi-sparql-open (source)
  "Nothing stays open between questions; the endpoint is asked for one triple to see that it answers."
  (setf (sksi-source-columns source) (copy-list *sksi-sparql-columns*))
  (let ((*sksi-max-rows* 0))
    (sksi-sparql-select source nil))
  (setf (sksi-source-handle source) :sparql)
  t)

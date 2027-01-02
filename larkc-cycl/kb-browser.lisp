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

;;; [Clyc] A KB browser over HTTP. NEW: Cyc's own browser (the cb- files) was
;;; not in the LarKC release, and this is not a port of it. It serves pages
;;; for a term (its assertions by argument place and predicate, and the rules
;;; that mention it), an assertion (its microtheory, strength, direction and
;;; what it rests on), a search of constant names, a query form, and forms
;;; that create, assert, unassert and kill.
;;;
;;; Start it with (start-browser-server) or tools/clyc.sh --browser. It
;;; listens where the other servers do, on *TCP-SERVER-BIND-HOST* (127.0.0.1),
;;; at *BASE-TCP-PORT* + 2, the port of Cyc's own browser. Because a page in
;;; any web browser on this machine can send requests to that port:
;;;   - a request whose Host header is not this machine's loopback name is
;;;     refused, which stops a foreign site reaching it by a DNS trick;
;;;   - a request that changes the KB must be a POST carrying a token that is
;;;     made at start-up and appears only in this browser's own forms;
;;;   - text from a form is read with *READ-EVAL* off, and a constant name
;;;     that the KB lacks is an error and is not created.

(defparameter *browser-port-offset* 2)

(defvar *browser-token* nil
  "Made when the server starts; a request that changes the KB must carry it.")

(defparameter *browser-page-size* 200
  "The most assertions listed on one page.")

(defparameter *browser-inline-count* 12
  "The most assertions shown for one predicate on a term's page.")

(defparameter *browser-query-seconds* 60)

;;; HTTP

(defun browser-octets (string)
  (sb-ext:string-to-octets string :external-format :utf-8))

(defun browser-read-line (stream)
  "The next line of the request, without its line end, or NIL at end of file."
  (let ((bytes (make-array 80 :element-type '(unsigned-byte 8) :adjustable t :fill-pointer 0)))
    (loop for byte = (read-byte stream nil nil)
          do (cond ((null byte)
                    (return (and (plusp (length bytes))
                                 (sb-ext:octets-to-string bytes :external-format :latin-1))))
                   ((= byte 10)
                    (return (string-right-trim '(#\Return)
                                               (sb-ext:octets-to-string bytes :external-format :latin-1))))
                   ((> (length bytes) 16000) (return nil))
                   (t (vector-push-extend byte bytes))))))

(defun browser-url-decode (string)
  (let ((bytes (make-array (length string) :element-type '(unsigned-byte 8) :fill-pointer 0))
        (i 0))
    (loop while (< i (length string))
          do (let ((c (char string i)))
               (cond ((char= c #\+) (vector-push 32 bytes) (incf i))
                     ((and (char= c #\%) (< (+ i 2) (length string))
                           (digit-char-p (char string (+ i 1)) 16)
                           (digit-char-p (char string (+ i 2)) 16))
                      (vector-push (parse-integer string :start (+ i 1) :end (+ i 3) :radix 16) bytes)
                      (incf i 3))
                     (t (loop for byte across (browser-octets (string c))
                              do (vector-push-extend byte bytes))
                        (incf i)))))
    (handler-case (sb-ext:octets-to-string bytes :external-format :utf-8)
      (error () (sb-ext:octets-to-string bytes :external-format :latin-1)))))

(defun browser-url-encode (string)
  (with-output-to-string (out)
    (loop for byte across (browser-octets string)
          for c = (code-char byte)
          do (if (or (alphanumericp c) (find c "-_.~"))
                 (if (< byte 128) (write-char c out) (format out "%~2,'0X" byte))
                 (format out "%~2,'0X" byte)))))

(defun browser-parse-parameters (string)
  "An alist of the name=value pairs of a query string or form body."
  (loop with start = 0
        while (< start (length string))
        for end = (or (position #\& string :start start) (length string))
        for equals = (position #\= string :start start :end end)
        when (< start end)
          collect (cons (browser-url-decode (subseq string start (or equals end)))
                        (if equals (browser-url-decode (subseq string (1+ equals) end)) ""))
        do (setf start (1+ end))))

(defun browser-parameter (name parameters)
  (let ((value (cdr (assoc name parameters :test #'string=))))
    (and value (plusp (length value)) value)))

(defun browser-host-allowed? (host)
  "HOST, a Host header, names this machine's loopback interface."
  (and host
       (let* ((host (string-trim " " host))
              (name (cond ((and (plusp (length host)) (char= (char host 0) #\[))
                           (subseq host 0 (1+ (or (position #\] host) (1- (length host))))))
                          (t (subseq host 0 (or (position #\: host) (length host)))))))
         (member name '("localhost" "127.0.0.1" "[::1]") :test #'string-equal))))

(defun browser-respond (stream status content &optional (type "text/html; charset=utf-8") location)
  (let ((body (browser-octets content)))
    (write-sequence
     (browser-octets
      (format nil "HTTP/1.0 ~a~c~cContent-Type: ~a~c~cContent-Length: ~d~c~c~@[Location: ~a~c~c~]~
                   Cache-Control: no-store~c~cX-Frame-Options: DENY~c~cConnection: close~c~c~c~c"
              status #\Return #\Newline type #\Return #\Newline (length body) #\Return #\Newline
              location #\Return #\Newline
              #\Return #\Newline #\Return #\Newline #\Return #\Newline #\Return #\Newline))
     stream)
    (write-sequence body stream)
    (finish-output stream)))

(define-condition browser-not-found (error)
  ((text :initarg :text :reader browser-not-found-text))
  (:report (lambda (condition stream)
             (write-string (browser-not-found-text condition) stream))))

(defun browser-server-top-level (in-stream out-stream)
  "Serve one HTTP request."
  (let ((request (browser-read-line in-stream))
        (host nil)
        (content-length 0))
    (when request
      (loop for line = (browser-read-line in-stream)
            while (and line (plusp (length line)))
            do (let ((colon (position #\: line)))
                 (when colon
                   (let ((name (subseq line 0 colon))
                         (value (string-trim " " (subseq line (1+ colon)))))
                     (cond ((string-equal name "Host") (setf host value))
                           ((string-equal name "Content-Length")
                            (setf content-length (or (parse-integer value :junk-allowed t) 0))))))))
      (let* ((space-1 (position #\Space request))
             (space-2 (and space-1 (position #\Space request :start (1+ space-1))))
             (http-method (and space-1 (subseq request 0 space-1)))
             (target (and space-1 (subseq request (1+ space-1) space-2)))
             (question (and target (position #\? target)))
             (path (and target (subseq target 0 question)))
             (parameters (and question (browser-parse-parameters (subseq target (1+ question))))))
        (cond ((not (browser-host-allowed? host))
               (browser-respond out-stream "403 Forbidden"
                                "This server answers only to requests addressed to localhost."
                                "text/plain"))
              ((null path)
               (browser-respond out-stream "400 Bad Request" "Bad request." "text/plain"))
              ((> content-length 1000000)
               (browser-respond out-stream "413 Payload Too Large" "Too large." "text/plain"))
              (t
               (when (and (string= http-method "POST") (plusp content-length))
                 (let ((body (make-array content-length :element-type '(unsigned-byte 8))))
                   (read-sequence body in-stream)
                   (setf parameters
                         (append (browser-parse-parameters
                                  (sb-ext:octets-to-string body :external-format :latin-1))
                                 parameters))))
               (multiple-value-bind (status content type location)
                   (handler-case (browser-dispatch http-method path parameters)
                     ;; a term or assertion that does not exist is not a
                     ;; fault of the server, and nor is a number that is not one
                     (browser-not-found (e)
                       (values "404 Not Found"
                               (browser-page "Not found"
                                             (format nil "<p class=err>~a</p>"
                                                     (browser-escape (princ-to-string e))))))
                     (parse-error (e)
                       (values "400 Bad Request"
                               (browser-page "Bad request"
                                             (format nil "<p class=err>~a</p>"
                                                     (browser-escape (princ-to-string e))))))
                     ;; [Clyc] 2026-12-30: also a stack that ran out (a
                     ;; query text of deeply nested parentheses)
                     ((or error storage-condition) (e)
                       (values "500 Internal Server Error"
                               (browser-page "Error"
                                             (format nil "<p class=err>~a</p>"
                                                     (browser-escape (princ-to-string e)))))))
                 (browser-respond out-stream status content
                                  (or type "text/html; charset=utf-8") location))))))))

(defun browser-port ()
  ;; [Clyc] 3600 when the system parameters have not been set (a bare
  ;; image): (http-port) was a type error there
  (+ (if (integerp *base-tcp-port*) *base-tcp-port* 3600) *browser-port-offset*))

(defun start-browser-server (&optional (port (progn (default-unset-system-parameters) (browser-port))))
  "Start the KB browser. Returns the port; open http://localhost:PORT/ ."
  (unless *browser-token*
    (setf *browser-token*
          (with-open-file (random "/dev/urandom" :element-type '(unsigned-byte 8))
            (format nil "~(~{~2,'0x~}~)" (loop repeat 16 collect (read-byte random))))))
  (start-tcp-server port 'browser-server-top-level '(unsigned-byte 8))
  port)

;;; HTML

(defun browser-escape (string)
  (with-output-to-string (out)
    (loop for c across string
          do (case c
               (#\< (write-string "&lt;" out))
               (#\> (write-string "&gt;" out))
               (#\& (write-string "&amp;" out))
               (#\" (write-string "&quot;" out))
               (t (write-char c out))))))

(defparameter *browser-style*
  "body{font:15px/1.45 system-ui,sans-serif;margin:0;color:#1c1c1c;background:#fafafa}
header{background:#22303c;color:#fff;padding:.5em 1em;display:flex;gap:1em;align-items:center;flex-wrap:wrap}
header a{color:#fff;text-decoration:none;font-weight:600}
header form{margin:0;display:flex;gap:.3em}
main{padding:1em;max-width:75em}
a{color:#0b57a4;text-decoration:none}a:hover{text-decoration:underline}
h1{font-size:1.4em;margin:.2em 0 .5em}h2{font-size:1.1em;margin:1.2em 0 .3em;border-bottom:1px solid #ccc}
h3{font-size:1em;margin:.8em 0 .2em}
.cycl{font-family:ui-monospace,Menlo,Consolas,monospace;font-size:.92em}
.mt{color:#666;font-size:.85em}.mt a{color:#666}
.n{color:#888;font-size:.85em}
ul{margin:.2em 0;padding-left:1.4em}li{margin:.1em 0}
table{border-collapse:collapse}td,th{border:1px solid #ccc;padding:.2em .5em;text-align:left;vertical-align:top}
input[type=text],textarea,select{font:inherit;padding:.2em}textarea{width:100%;box-sizing:border-box}
.err{color:#a40000;font-weight:600}.ok{color:#1a6b1a;font-weight:600}
.str{color:#7a3e00}
@media (prefers-color-scheme:dark){body{color:#ddd;background:#16191c}a{color:#8ab4f8}
h2{border-color:#444}td,th{border-color:#444}.mt,.mt a{color:#999}.str{color:#e0a060}
input,textarea,select{background:#22262a;color:#ddd;border:1px solid #555}}")

;; [Clyc] 2026-12-31: the names that start with what is being typed in the
;; search box, from /complete (kb-browser-tools.lisp), as the box's list.
(defparameter *browser-completion-script*
  "(function(){var i=document.querySelector('input[name=q]'),d=document.getElementById('cn'),t;if(!i||!d||!window.fetch)return;i.addEventListener('input',function(){clearTimeout(t);t=setTimeout(function(){if(i.value.length<2)return;fetch('/complete?q='+encodeURIComponent(i.value)).then(function(r){return r.text()}).then(function(s){d.textContent='';s.split('\\n').forEach(function(n){if(n){var o=document.createElement('option');o.value=n;d.appendChild(o)}})})},150)})})()")

(defun browser-page (title body)
  (format nil "<!DOCTYPE html><html lang=en><head><meta charset=utf-8>~
               <meta name=viewport content=\"width=device-width,initial-scale=1\">~
               <title>~a - Clyc</title><style>~a</style></head><body>~
               <header><a href=\"/\">Clyc</a>~
               <form action=\"/search\"><input type=text name=q size=28 placeholder=\"constant name\" aria-label=\"Constant name\" list=cn autocomplete=off>~
               <datalist id=cn></datalist><input type=submit value=Find></form>~
               <a href=\"/query\">Query</a><a href=\"/edit\">Edit</a><a href=\"/journal\">Changes</a>~
               <a href=\"/history\">History</a><a href=\"/tools\">Tools</a></header>~
               <main>~a</main><script>~a</script></body></html>"
          (browser-escape title) *browser-style* body *browser-completion-script*))

(defun browser-term-url (term)
  (cond ((constant-p term) (format nil "/term?c=~a" (browser-url-encode (constant-name term))))
        ((nart-p term) (format nil "/term?n=~d" (nart-id term)))))

(defun browser-term-html (term)
  "TERM, any CycL object, as HTML with links to the pages of what it names."
  (with-output-to-string (out)
    (browser-write-term term out)))

(defun browser-write-term (term out)
  (cond ((constant-p term)
         (format out "<a href=\"~a\">~a</a>" (browser-term-url term)
                 (browser-escape (or (constant-name term) "?"))))
        ((nart-p term)
         (browser-write-term (nart-el-formula term) out)
         (format out "<a class=n href=\"~a\" title=\"this function term\">&#9702;</a>"
                 (browser-term-url term)))
        ((assertion-p term)
         (format out "<a href=\"/assertion?id=~d\">[assertion ~d]</a>"
                 (assertion-id term) (assertion-id term)))
        ((consp term)
         (write-char #\( out)
         (loop for rest on term
               for first? = t then nil
               do (unless first? (write-char #\Space out))
                  (browser-write-term (car rest) out)
                  (when (and (cdr rest) (atom (cdr rest)))
                    (write-string " . " out)
                    (browser-write-term (cdr rest) out)))
         (write-char #\) out))
        ((stringp term)
         (format out "<span class=str>&quot;~a&quot;</span>" (browser-escape term)))
        (t (write-string (browser-escape (let ((*print-pretty* nil)) (prin1-to-string term))) out))))

(defun browser-cycl (term)
  (format nil "<span class=cycl>~a</span>" (browser-term-html term)))

;;; Reading CycL typed into a form

;; [Clyc] 2026-12-30 (tools/tests/browser-ill-test.sh): what a request gets
;; wrong is answered 400, not 500. A number beyond any id, a negative start
;; and a query text that the reader cannot finish were errors inside Clyc.
(define-condition browser-bad-request (parse-error)
  ((text :initarg :text :reader browser-bad-request-text))
  (:report (lambda (condition stream)
             (write-string (browser-bad-request-text condition) stream))))

(defun browser-refuse (control &rest arguments)
  "Signal that the request asks for what cannot be done (answered 400)."
  (error 'browser-bad-request :text (apply #'format nil control arguments)))

(defun browser-integer (string)
  "The number a request parameter gives, from 0 to a thousand million."
  (let ((number (parse-integer string)))
    (unless (<= 0 number 1000000000)
      (error 'browser-bad-request :text (format nil "~a is not a number this page can use." string)))
    number))

(defun browser-read-cycl (string)
  "The CycL expression in STRING. A constant the KB lacks is an error."
  (let ((start 0))
    (loop for position = (search "#$" string :start2 start)
          while position
          do (let* ((end (or (position-if-not (lambda (c) (or (alphanumericp c) (find c "-_?")))
                                              string :start (+ position 2))
                             (length string)))
                    (name (subseq string (+ position 2) end)))
               (unless (find-constant name)
                 (browser-refuse "There is no constant named ~a." name))
               (setf start end))))
  (let ((*read-eval* nil)
        (*package* (find-package :clyc)))
    (multiple-value-bind (form position)
        (handler-case (read-from-string string)
          (end-of-file ()
            (error 'browser-bad-request
                   :text "The text is not a complete expression (a parenthesis or a quotation mark is missing)."))
          ;; the reader's own words stay (a #. form: "can't read #. while
          ;; *READ-EVAL* is NIL")
          (reader-error (e)
            (error 'browser-bad-request
                   :text (substitute #\Space #\Newline (princ-to-string e)))))
      (unless (every (lambda (c) (member c '(#\Space #\Tab #\Newline #\Return)))
                     (subseq string position))
        (error 'browser-bad-request :text "There is more than one expression."))
      form)))

(defun browser-read-mt (string)
  (if string
      (let ((mt (browser-read-cycl (if (or (search "#$" string) (find #\( string))
                                       string
                                       (concatenate 'string "#$" string)))))
        mt)
      #$EverythingPSC))

;;; Pages

(defmacro with-browser-kb (&body body)
  "Run BODY seeing every microtheory, and not while an API request is running."
  `(with-api-request-lock
     (let ((*mt* #$EverythingPSC)
           (*relevant-mt-function* #'relevant-mt-is-everything))
       ,@body)))

(defun browser-dispatch (http-method path parameters)
  "The status, page, content type and redirect location for a request."
  (browser-note-history path parameters)
  (cond ((string= path "/") (values "200 OK" (browser-home-page)))
        ;; [Clyc] 2027-01-01: the link GENERATE-PHRASE-FOR-JAVA puts round a
        ;; term, in the form of the Cyc browser: cg?CB-CF&ID with a
        ;; constant's internal id, or minus the id of a function term. It
        ;; leads to the term's page. Read only, as every GET here.
        ((and (member path '("/cg" "/cgi-bin/cg") :test #'string=)
              (consp (first parameters)) (consp (second parameters))
              (string-equal (car (first parameters)) "cb-cf"))
         (let* ((id (ignore-errors (parse-integer (car (second parameters)))))
                (term (and id (< -1000000000 id 1000000000)
                           (with-browser-kb
                             (if (minusp id)
                                 (find-nart-by-id (- id))
                                 (find-constant-by-internal-id id))))))
           (if term
               (values "303 See Other" "" "text/plain" (browser-term-url term))
               (error 'browser-not-found :text "No such term."))))
        ((string= path "/term") (values "200 OK" (with-browser-kb (browser-term-page parameters))))
        ((string= path "/gafs") (values "200 OK" (with-browser-kb (browser-gafs-page parameters))))
        ((string= path "/rules") (values "200 OK" (with-browser-kb (browser-rules-page parameters))))
        ((string= path "/hier") (values "200 OK" (with-browser-kb (browser-hierarchy-page parameters))))
        ((string= path "/all") (values "200 OK" (with-browser-kb (browser-closure-page parameters))))
        ((string= path "/mt") (values "200 OK" (with-browser-kb (browser-mt-page parameters))))
        ((string= path "/assertion")
         (values "200 OK" (with-browser-kb (browser-assertion-page parameters))))
        ((string= path "/search") (browser-search parameters))
        ((string= path "/query")
         ;; a page, or with out=text or out=xml the answers themselves
         (multiple-value-bind (first-value content type) (browser-query-page parameters)
           (if content
               (values first-value content type)
               (values "200 OK" first-value))))
        ((string= path "/journal") (values "200 OK" (browser-journal-page)))
        ((string= path "/edit")
         (cond ((string= http-method "POST")
                (unless (equal (browser-parameter "token" parameters) *browser-token*)
                  (error "The form's token is missing or wrong; reload the page and try again."))
                (values "200 OK" (browser-edit-page parameters (browser-do-edit parameters))))
               (t (values "200 OK" (browser-edit-page parameters nil)))))
        ;; the tools of kb-browser-tools.lisp, which also answers 404
        (t (browser-tools-dispatch http-method path parameters))))

(defun browser-home-page ()
  (browser-page
   "Home"
   (format nil "<h1>Clyc knowledge base</h1>~
                <p>~:d constants, ~:d function terms (NARTs), ~:d assertions.</p>~
                <p>Find a constant by the start of its name with the box above, ask a ~
                <a href=\"/query\">query</a>, or <a href=\"/edit\">change the KB</a>.</p>~
                <h2>Starting points</h2><p class=cycl>~{~a~^ &nbsp; ~}</p>~
                <h2>Browsing</h2><p><a href=\"/alpha\">Alphabetical index</a> | ~
                <a href=\"/hb\">Hierarchy browser</a> | <a href=\"/history\">History</a> | ~
                <a href=\"/when\">Display by date</a> | <a href=\"/overlap\">Index overlap</a></p>~
                <h2>Asking</h2><p><a href=\"/query\">Query</a> | <a href=\"/sentence\">Examine a sentence</a> | ~
                <a href=\"/find\">Find assertion</a> | <a href=\"/wff\">WFF check</a></p>~
                <h2>Editing</h2><p><a href=\"/edit\">Assert, create, rename, merge, kill</a> | ~
                <a href=\"/compose\">Compose KE text</a> | <a href=\"/toe\">Template-based entry</a> | ~
                <a href=\"/hypothesize\">Hypothesize</a> | <a href=\"/journal\">Changes</a></p>~
                <h2>System</h2><p><a href=\"/system\">System</a> | <a href=\"/options\">Options</a> | ~
                <a href=\"/tools\">All tools</a></p>"
           (constant-count) (nart-count) (assertion-count)
           (loop for name in '("Thing" "Collection" "Individual" "Predicate" "Microtheory"
                               "isa" "genls" "BaseKB" "UniversalVocabularyMt" "Dog" "PlanetMars")
                 for constant = (find-constant name)
                 when constant collect (browser-term-html constant)))))

(defun browser-requested-term (parameters)
  (let ((name (browser-parameter "c" parameters))
        (nart-id (browser-parameter "n" parameters)))
    (or (and name (find-constant name))
        (and nart-id (find-nart-by-id (browser-integer nart-id)))
        (error 'browser-not-found
               :text (format nil "No such term: ~a" (or name nart-id "none given"))))))

(defun browser-term-parameters (term)
  "The query-string part that names TERM."
  (if (constant-p term)
      (format nil "c=~a" (browser-url-encode (constant-name term)))
      (format nil "n=~d" (nart-id term))))

(defun browser-gaf-html (assertion &optional omit-term omit-argnum)
  "One list item for ASSERTION. For a binary GAF about OMIT-TERM only the other
argument is shown."
  (let* ((formula (ignore-errors (assertion-el-formula assertion)))
         (shown (if (and omit-term (consp formula) (= 3 (length formula))
                         (member omit-argnum '(1 2)))
                    (nth (- 3 omit-argnum) formula)
                    formula)))
    (format nil "<li><span class=cycl>~a</span> <span class=mt>in ~a <a href=\"/assertion?id=~d\">detail</a></span>~a</li>"
            (browser-term-html shown)
            (browser-term-html (assertion-mt assertion))
            (assertion-id assertion)
            (browser-english-html assertion))))

(defun browser-predicate-order (pred)
  (let ((position (position pred (list #$isa #$genls #$comment #$genlMt #$genlPreds))))
    (if position
        (format nil " ~d" position)
        (if (constant-p pred) (string-downcase (constant-name pred)) "~"))))

;; A relation's argument constraints laid out as a table: one row for each
;; argument place, with the collections an argument must be an instance of
;; (#$argNIsa), a spec of (#$argNGenl), and the place's format.
(defun browser-terms-html (terms)
  (format nil "~{~a~^<br>~}" (mapcar #'browser-term-html terms)))

(defun browser-relation-table-html (term)
  (if (not (and (fort-p term) (ignore-errors (relation? term))))
      ""
      (let* ((arity (ignore-errors (arity term)))
             (places (or arity
                         (loop for n from 5 downto 1
                               when (or (ignore-errors (argn-isa term n))
                                        (ignore-errors (argn-genl term n)))
                                 return n)
                         0))
             (out (make-string-output-stream)))
        (format out "<h2>Arguments</h2><p>~a</p>"
                (if arity
                    (format nil "Arity ~d." arity)
                    (format nil "Variable arity~@[, at least ~d~]~@[, at most ~d~]."
                            (ignore-errors (arity-min term)) (ignore-errors (arity-max term)))))
        (when (plusp places)
          (write-string "<table><tr><th>Place</th><th>Instance of</th><th>Spec of</th><th>Format</th></tr>" out)
          (loop for n from 1 to places
                do (format out "<tr><th>~d</th><td class=cycl>~a</td><td class=cycl>~a</td><td class=cycl>~a</td></tr>"
                           n
                           (browser-terms-html (ignore-errors (argn-isa term n)))
                           (browser-terms-html (ignore-errors (argn-genl term n)))
                           (browser-terms-html
                            (ignore-errors (pred-values term (argn-format-pred n) 1 2)))))
          (write-string "</table>" out))
        (let ((rest-isa (ignore-errors (pred-values term #$argsIsa 1 2))))
          (when rest-isa
            (format out "<p>Every argument is an instance of <span class=cycl>~a</span>.</p>"
                    (browser-terms-html rest-isa))))
        (when (ignore-errors (function? term))
          (let ((result-isa (ignore-errors (result-isa term)))
                (result-genl (ignore-errors (result-genl term))))
            (when result-isa
              (format out "<p>Its value is an instance of <span class=cycl>~{~a~^, ~}</span>.</p>"
                      (mapcar #'browser-term-html result-isa)))
            (when result-genl
              (format out "<p>Its value is a spec of <span class=cycl>~{~a~^, ~}</span>.</p>"
                      (mapcar #'browser-term-html result-genl)))))
        (get-output-stream-string out))))

;; The contents of a microtheory, a page at a time. A broad microtheory
;; (#$BaseKB, #$UniversalVocabularyMt) has no index of its own, so for one
;; whose index gives nothing every assertion is looked at; that takes about
;; a second.
(defvar *browser-broad-mt-cache* nil
  "(MT COUNT NEXT-ID ASSERTIONS) for the broad microtheory last listed, so
that paging through it scans the KB once.")

(defun browser-mt-assertions (mt)
  (or (ignore-errors (gather-mt-index mt))
      (let ((count (assertion-count))
            (next-id (id-index-next-id *assertion-from-id*)))
        (destructuring-bind (&optional cached-mt cached-count cached-next-id assertions)
            *browser-broad-mt-cache*
          (if (and (eq mt cached-mt) (eql count cached-count) (eql next-id cached-next-id))
              assertions
              (let ((result nil))
                (loop for id from 0 below next-id
                      for assertion = (find-assertion-by-id id)
                      do (when (and assertion (eq mt (assertion-mt assertion)))
                           (push assertion result)))
                (setf result (nreverse result))
                (setf *browser-broad-mt-cache* (list mt count next-id result))
                result))))))

(defun browser-mt-page (parameters)
  (let* ((term (browser-requested-term parameters))
         (start (browser-integer (or (browser-parameter "start" parameters) "0")))
         ;; [Clyc] 2026-12-31: only the facts or only the rules (Cyc's
         ;; browser: "Mt GAFs", "Mt Rules")
         (kind (let ((text (browser-parameter "kind" parameters)))
                 (cond ((equal text "gafs") :gafs) ((equal text "rules") :rules))))
         (assertions (let ((all (browser-mt-assertions term)))
                       (case kind
                         (:gafs (remove-if-not (lambda (a) (ignore-errors (gaf-assertion? a))) all))
                         (:rules (remove-if (lambda (a) (ignore-errors (gaf-assertion? a))) all))
                         (t all))))
         (count (length assertions))
         (body (make-string-output-stream)))
    (format body "<h1>~:d ~a in <span class=cycl>~a</span></h1>~
                  <p class=mt><a href=\"/mt?~a\">all</a> | <a href=\"/mt?~a&amp;kind=gafs\">facts</a> | ~
                  <a href=\"/mt?~a&amp;kind=rules\">rules</a></p>"
            count
            (format nil "~a~:[s~;~]" (case kind (:gafs "fact") (:rules "rule") (t "assertion")) (= count 1))
            (browser-term-html term)
            (browser-term-parameters term) (browser-term-parameters term) (browser-term-parameters term))
    (let ((genl-mts (ignore-errors (pred-values term #$genlMt 1 2)))
          (spec-mts (ignore-errors (pred-values term #$genlMt 2 1))))
      (when genl-mts
        (format body "<p>It sees what is in: <span class=cycl>~{~a~^, ~}</span></p>"
                (mapcar #'browser-term-html genl-mts)))
      (when spec-mts
        (format body "<p>It is seen from: <span class=cycl>~{~a~^, ~}</span></p>"
                (mapcar #'browser-term-html
                        (if (> (length spec-mts) 100) (subseq spec-mts 0 100) spec-mts)))))
    (write-string "<ul>" body)
    (loop for assertion in (nthcdr start assertions)
          repeat *browser-page-size*
          do (format body "<li>~a</li>" (browser-support-html assertion)))
    (write-string "</ul>" body)
    (when (> count (+ start *browser-page-size*))
      (format body "<p><a href=\"/mt?~a~@[&amp;kind=~(~a~)~]&amp;start=~d\">next ~d</a></p>"
              (browser-term-parameters term) kind
              (+ start *browser-page-size*) *browser-page-size*))
    (browser-page "Microtheory" (get-output-stream-string body))))

(defun browser-seen-mts (parameters)
  "A table of the microtheories that the one named by the mt parameter sees, itself among them; NIL without the parameter."
  (let ((name (browser-parameter "mt" parameters)))
    (when (and name (plusp (length name)))
      (let ((mt (if (or (search "#$" name) (find #\( name))
                    (ignore-errors (browser-read-mt name))
                    (find-constant name)))
            (table (make-hash-table :test #'equal)))
        (unless (and (fort-p mt) (ignore-errors (isa? mt #$Microtheory)))
          (error 'browser-not-found :text (format nil "No such microtheory: ~a" name)))
        (setf (gethash mt table) t)
        (dolist (genl (ignore-errors (all-genl-mts mt)))
          (setf (gethash genl table) t))
        table))))

;; [Clyc] 2026-12-31: beside each predicate of a term's page a link that
;; asks (PRED ... TERM ... ?X) of every microtheory, which also gives what is
;; inferred and not stored (Cyc's browser: the literal query, cb-lq).
(defun browser-literal-query-link (term argnum pred)
  (let ((arity (ignore-errors (arity pred))))
    (if (and (integerp arity) (<= 2 arity 5) (<= 1 argnum arity) (fort-p pred))
        (let* ((variables '(?A ?B ?C ?D ?E))
               (sentence (cons pred
                               (loop for i from 1 to arity
                                     collect (if (= i argnum)
                                                 (if (nart-p term) (nart-el-formula term) term)
                                                 (nth (1- i) variables))))))
          (format nil " <a class=n href=\"/query?s=~a&amp;mt=EverythingPSC\" title=\"ask this of every microtheory\">ask</a>"
                  (browser-url-encode (let ((*print-pretty* nil)
                                            (*package* (find-package :clyc)))
                                        (prin1-to-string sentence)))))
        "")))

(defun browser-term-page (parameters)
  (let* ((term (browser-requested-term parameters))
         (term-parameters (browser-term-parameters term))
         (body (make-string-output-stream)))
    (format body "<h1 class=cycl>~a</h1>"
            (if (constant-p term)
                (browser-escape (constant-name term))
                (browser-term-html (nart-el-formula term))))
    (let ((english (ignore-errors (generate-phrase term))))
      (when (and english (not (and (constant-p term) (string= english (constant-name term)))))
        (format body "<p>In English: ~a</p>" (browser-escape english))))
    (when (constant-p term)
      (format body "<p class=mt>GUID ~a</p>" (string-downcase (guid-to-string (constant-guid term)))))
    (dolist (comment (ignore-errors (pred-values term #$comment 1 2)))
      (when (stringp comment)
        (format body "<p>~a</p>" (browser-escape comment))))
    (let ((total (ignore-errors (num-index term))))
      (format body "<p class=mt>~:d assertion~:p indexed on this term.</p>" (or total 0)))
    ;; [Clyc] 2026-12-31: the actions Cyc's browser has at the top of a term's index
    (when (constant-p term)
      (let ((name (browser-url-encode (constant-name term))))
        (format body "<p class=mt><a href=\"/similar?c=~a\">create similar</a>~
                      ~:[~; | <a href=\"/create?c=~a&amp;kind=instance\">create instance</a>~]~
                      ~:[~; | <a href=\"/create?c=~a&amp;kind=spec\">create spec</a>~] | ~
                      <a href=\"/edit?name=~a\">rename, merge or kill</a> | ~
                      <a href=\"/recreate?c=~a\">recreate</a> | ~
                      <a href=\"/chronology?c=~a\">assertion history</a> | ~
                      <a href=\"/applicable?c=~a\">applicable relations</a> | ~
                      <a href=\"/similarity?c=~a\">similar terms</a> | ~
                      <a href=\"/describe?c=~a\">HL data</a></p>"
                name
                (ignore-errors (isa? term #$Collection)) name
                (browser-hierarchy-kind term) name
                name name name name name name)))
    (write-string (browser-relation-table-html term) body)
    (when (and (fort-p term) (browser-hierarchy-kind term))
      (format body "<p><a href=\"/hier?~a\">Its place in the hierarchy</a> | ~
                    <a href=\"/inherited?~a\">What it has from what is above it</a></p>"
              term-parameters term-parameters))
    (when (fort-p term)
      (format body "<p><a href=\"/doc?~a\">Documentation</a> | <a href=\"/facets?~a\">Definition and facets</a> | ~
                    <a href=\"/index?~a\">The whole index</a></p>"
              term-parameters term-parameters term-parameters))
    (when (and (fort-p term) (ignore-errors (isa? term #$Microtheory)))
      (format body "<p><a href=\"/mt?~a\">The assertions in this microtheory</a></p>"
              term-parameters))
    ;; [Clyc] A microtheory to look from (&mt=NAME): only the assertions
    ;; made in it or in one it sees are listed and counted.
    (format body "<form action=\"/term\"><input type=hidden name=~a value=\"~a\">~
                  <label class=mt>Seen from microtheory <input type=text name=mt size=28 value=\"~a\"></label> ~
                  <input type=submit value=Show></form>"
            (if (constant-p term) "c" "n")
            (if (constant-p term) (browser-escape (constant-name term)) (nart-id term))
            (browser-escape (or (browser-parameter "mt" parameters) "")))
    ;; [Clyc] 2026-12-31: an index of what follows, as the left frame of
    ;; Cyc's browser gives: each argument place with its predicates and
    ;; their counts, each a link to its list further down
    (unless (browser-seen-mts parameters)
      (let ((argnums (sort (copy-list (ignore-errors (key-gaf-arg-index term))) #'<)))
        (when argnums
          (write-string "<div class=mt style=\"border:1px solid #8884;padding:.4em .7em;margin:.6em 0\"><b>Index</b>" body)
          (dolist (argnum argnums)
            (format body "<br>Arg ~d: " argnum)
            (loop for pred in (sort (copy-list (key-gaf-arg-index term argnum)) #'string<
                                    :key #'browser-predicate-order)
                  for first? = t then nil
                  do (format body "~:[, ~;~]<a class=cycl href=\"#a~d-~a\">~a</a> (~:d)"
                             first? argnum
                             (browser-url-encode (if (constant-p pred) (constant-name pred) (princ-to-string (nart-id pred))))
                             (browser-escape (if (constant-p pred)
                                                 (constant-name pred)
                                                 (let ((*print-pretty* nil)) (princ-to-string (nart-el-formula pred)))))
                             (num-gaf-arg-index term argnum pred))))
          (write-string "</div>" body))))
    ;; GAFs by the argument place the term fills and then by predicate
    (dolist (argnum (sort (copy-list (ignore-errors (key-gaf-arg-index term))) #'<))
      (format body "<h2>As argument ~d</h2>" argnum)
      (dolist (pred (sort (copy-list (key-gaf-arg-index term argnum)) #'string<
                          :key #'browser-predicate-order))
        (let* ((seen-mts (browser-seen-mts parameters))
               (assertions (and seen-mts
                                (remove-if-not (lambda (assertion)
                                                 (gethash (assertion-mt assertion) seen-mts))
                                               (gather-gaf-arg-index term argnum pred))))
               (count (if seen-mts (length assertions) (num-gaf-arg-index term argnum pred))))
         (when (plusp count)
          (format body "<h3 class=cycl id=\"a~d-~a\">~a <span class=n>~:d</span>~a</h3><ul>"
                  argnum
                  (browser-url-encode (if (constant-p pred) (constant-name pred) (princ-to-string (nart-id pred))))
                  (browser-term-html pred) count
                  (browser-literal-query-link term argnum pred))
          (loop for assertion in (if seen-mts assertions (gather-gaf-arg-index term argnum pred))
                repeat (if seen-mts *browser-page-size* *browser-inline-count*)
                do (write-string (browser-gaf-html assertion term argnum) body))
          (when (and (null seen-mts) (> count *browser-inline-count*))
            (format body "<li><a href=\"/gafs?~a&amp;arg=~d&amp;pred=~a\">all ~:d</a></li>"
                    term-parameters argnum
                    (browser-url-encode (if (constant-p pred) (constant-name pred) ""))
                    count))
          (write-string "</ul>" body)))))
    ;; what else is indexed
    (when (and (fort-p term) (ignore-errors (predicate? term)))
      (format body "<h2>As predicate</h2><p><a href=\"/gafs?~a&amp;arg=0\">~:d assertion~:p</a> with this predicate.</p>"
              term-parameters (num-predicate-extent-index term)))
    (let ((nart-count (ignore-errors (num-nart-arg-index term))))
      (when (and nart-count (plusp nart-count))
        (format body "<h2>Function terms that mention it <span class=n>~:d</span></h2><ul>" nart-count)
        (let ((shown 0))
          (dolist (argnum (key-nart-arg-index term))
            (dolist (tou (gather-nart-arg-index term argnum))
              (when (< shown 50)
                (incf shown)
                (format body "<li class=cycl>~a</li>"
                        (browser-term-html (if (assertion-p tou) (gaf-arg1 tou) tou)))))))
        (write-string "</ul>" body)))
    (format body "<h2>Rules</h2><p><a href=\"/rules?~a\">Rules that mention this term</a></p>"
            term-parameters)
    ;; [Clyc] 2026-12-31: what mentions the term inside another term or in
    ;; a place no other index covers (Cyc's browser: "Miscellaneous
    ;; References"), and who made the term and when
    (let ((other-count (ignore-errors (num-other-index term))))
      (when (and other-count (plusp other-count))
        (format body "<h2>Other references <span class=n>~:d</span></h2><ul>" other-count)
        (loop for assertion in (ignore-errors (gather-other-index term))
              repeat 50
              do (when (assertion-p assertion)
                   (format body "<li>~a</li>" (browser-support-html assertion))))
        (when (> other-count 50)
          (write-string "<li class=mt>The first 50 are shown.</li>" body))
        (write-string "</ul>" body)))
    (when (constant-p term)
      (let ((who (ignore-errors (creator term)))
            (date (ignore-errors (creation-time term))))
        (when (or who date)
          (format body "<h2>Bookkeeping</h2><p class=mt>Created~@[ by ~a~]~@[ on ~a~].</p>"
                  (and who (browser-term-html who))
                  (and date
                       (browser-escape
                        (if (and (integerp date) (<= 10000101 date 99991231))
                            (format nil "~d-~2,'0d-~2,'0d"
                                    (floor date 10000) (mod (floor date 100) 100) (mod date 100))
                            (princ-to-string date))))))))
    (browser-page (if (constant-p term) (constant-name term) "Function term")
                  (get-output-stream-string body))))

;;; The hierarchy page: what is above a term and what is directly below it,
;;; by #$genls for a collection, #$genlPreds for a predicate and #$genlMt for
;;; a microtheory. (Cyc's browser has a hierarchy browser; this is Clyc's own
;;; plain form of it.)

(defparameter *browser-hierarchy-depth* 14)
(defparameter *browser-hierarchy-list-count* 200)

(defun browser-hierarchy-kind (term)
  (cond ((ignore-errors (isa? term #$Microtheory)) :mt)
        ((ignore-errors (predicate? term)) :predicate)
        ((ignore-errors (collection? term)) :collection)))

(defun browser-hierarchy-up (term kind)
  (remove term
          (remove-if-not #'fort-p
                         (ignore-errors
                          (ecase kind
                            (:collection (min-genls term))
                            (:predicate (min-genl-predicates term))
                            (:mt (min-genl-mts term)))))))

(defun browser-hierarchy-down (term kind)
  (remove term
          (remove-if-not #'fort-p
                         (ignore-errors
                          (ecase kind
                            (:collection (max-specs term))
                            (:predicate (max-spec-predicates term))
                            (:mt (pred-values term #$genlMt 2 1)))))))

(defun browser-hierarchy-sort (terms)
  (sort (copy-list terms) #'string<
        :key (lambda (term) (if (constant-p term) (constant-name term) (princ-to-string term)))))

(defun browser-write-hierarchy-up (term kind depth seen out)
  "The terms above TERM as nested lists, each term written out once."
  (let ((ups (browser-hierarchy-sort (browser-hierarchy-up term kind))))
    (when ups
      (write-string "<ul>" out)
      (dolist (up ups)
        (format out "<li class=cycl>~a" (browser-term-html up))
        (cond ((gethash up seen)
               (when (browser-hierarchy-up up kind)
                 (write-string " <span class=n>(above)</span>" out)))
              ((>= depth *browser-hierarchy-depth*)
               (format out " <a class=n href=\"/hier?~a\">more</a>" (browser-term-parameters up)))
              (t
               (setf (gethash up seen) t)
               (browser-write-hierarchy-up up kind (1+ depth) seen out)))
        (write-string "</li>" out))
      (write-string "</ul>" out))))

(defun browser-hierarchy-page (parameters)
  (let* ((term (browser-requested-term parameters))
         (kind (browser-hierarchy-kind term))
         (body (make-string-output-stream))
         (link (ecase (or kind :collection)
                 (:collection "genls") (:predicate "genlPreds") (:mt "genlMt"))))
    (format body "<h1 class=cycl>~a</h1><p><a href=\"~a\">The term's page</a> | ~
                  <a href=\"/hb?~a\">Hierarchy browser</a> (any predicate, chosen height and depth)</p>"
            (browser-term-html term) (browser-term-url term) (browser-term-parameters term))
    (if (null kind)
        (write-string "<p>This term is no collection, predicate or microtheory: it has no place in a hierarchy of its own.</p>" body)
        (let ((ups (browser-hierarchy-up term kind))
              (downs (browser-hierarchy-sort (browser-hierarchy-down term kind))))
          (format body "<h2>Above it <span class=n>by #$~a, the nearest first</span></h2>" link)
          (if ups
              (let ((seen (make-hash-table :test #'eq)))
                (setf (gethash term seen) t)
                (browser-write-hierarchy-up term kind 1 seen body)
                (format body "<p class=mt>~:d in all. <a href=\"/all?~a&amp;what=genls\">As a plain list</a></p>"
                        (max 0 (1- (hash-table-count seen)))
                        (browser-term-parameters term)))
              (write-string "<p>Nothing.</p>" body))
          (format body "<h2>Directly below it <span class=n>~:d</span></h2>" (length downs))
          (if downs
              (progn
                (write-string "<ul>" body)
                (loop for down in downs
                      repeat *browser-hierarchy-list-count*
                      do (format body "<li class=cycl>~a <a class=n href=\"/hier?~a\">~:[~;asserted below it: ~:*~:d~]</a></li>"
                                 (browser-term-html down) (browser-term-parameters down)
                                 ;; the asserted links only: the nearest ones
                                 ;; of every term in a long list take seconds
                                 (let ((n (or (ignore-errors
                                               (num-gaf-arg-index down 2
                                                                  (ecase kind
                                                                    (:collection #$genls)
                                                                    (:predicate #$genlPreds)
                                                                    (:mt #$genlMt))))
                                              0)))
                                   (and (plusp n) n))))
                (when (> (length downs) *browser-hierarchy-list-count*)
                  (format body "<li class=n>and ~:d more</li>"
                          (- (length downs) *browser-hierarchy-list-count*)))
                (write-string "</ul>" body)
                (format body "<p><a href=\"/all?~a&amp;what=specs\">Everything below it</a></p>"
                        (browser-term-parameters term)))
              (write-string "<p>Nothing.</p>" body))
          (when (eq kind :collection)
            (let* ((types (browser-hierarchy-sort (remove-if-not #'fort-p (ignore-errors (min-isa term)))))
                   (instances (ignore-errors (pred-values term #$isa 2 1)))
                   (shown (browser-hierarchy-sort (remove-if-not #'fort-p instances))))
              (format body "<h2>It is an instance of</h2><p class=cycl>~a</p><p><a href=\"/all?~a&amp;what=isa\">every collection it is an instance of</a>, <a href=\"/all?~a&amp;what=instances\">all its instances, those of its specs too</a></p>"
                      (browser-terms-html types) (browser-term-parameters term) (browser-term-parameters term))
              (format body "<h2>Its asserted instances <span class=n>~:d</span></h2>" (length instances))
              (if shown
                  (progn
                    (format body "<p class=cycl>~a</p>"
                            (browser-terms-html (subseq shown 0 (min (length shown) *browser-hierarchy-list-count*))))
                    (when (> (length shown) *browser-hierarchy-list-count*)
                      (format body "<p><a href=\"/gafs?~a&amp;arg=2&amp;pred=isa\">all ~:d</a></p>"
                              (browser-term-parameters term) (length instances))))
                  (write-string "<p>None.</p>" body))))))
    (browser-page (format nil "Hierarchy of ~a" (if (constant-p term) (constant-name term) "a function term"))
                  (get-output-stream-string body))))

;;; Everything above or below a term, worked out and not only what is
;;; asserted: /all?c=Dog&what=genls (or specs, instances, isa).

(defun browser-closure (term kind what)
  (remove term
          (ignore-errors
           (cond ((string= what "isa") (all-isa term))
                 ((string= what "instances") (all-instances term))
                 ((string= what "genls")
                  (ecase kind
                    (:collection (all-genls term))
                    (:predicate (all-genl-predicates term))
                    (:mt (all-genl-mts term))))
                 ((string= what "specs")
                  (ecase kind
                    (:collection (all-specs term))
                    (:predicate (all-spec-predicates term))
                    (:mt (all-spec-mts term))))))))

(defun browser-closure-page (parameters)
  (let* ((term (browser-requested-term parameters))
         (kind (or (browser-hierarchy-kind term) :collection))
         (what (or (browser-parameter "what" parameters) "genls"))
         (start (browser-integer (or (browser-parameter "start" parameters) "0")))
         (terms (browser-hierarchy-sort (browser-closure term kind what)))
         (count (length terms))
         (body (make-string-output-stream)))
    (format body "<h1>~:d ~a <span class=cycl>~a</span></h1><p><a href=\"/hier?~a\">Its place in the hierarchy</a></p>"
            count
            (cond ((string= what "isa") "collections it is an instance of:")
                  ((string= what "instances") "instances of")
                  ((string= what "specs") "below")
                  (t "above"))
            (browser-term-html term) (browser-term-parameters term))
    (format body "<p class=cycl>~a</p>"
            (browser-terms-html (subseq terms (min start count)
                                        (min count (+ start *browser-page-size*)))))
    (when (> count (+ start *browser-page-size*))
      (format body "<p><a href=\"/all?~a&amp;what=~a&amp;start=~d\">next ~d</a></p>"
              (browser-term-parameters term) (browser-url-encode what)
              (+ start *browser-page-size*) *browser-page-size*))
    (browser-page "All" (get-output-stream-string body))))

(defun browser-gafs-page (parameters)
  (let* ((term (browser-requested-term parameters))
         (argnum (browser-integer (or (browser-parameter "arg" parameters) "1")))
         (pred-name (browser-parameter "pred" parameters))
         (pred (and pred-name (find-constant pred-name)))
         (start (browser-integer (or (browser-parameter "start" parameters) "0")))
         (assertions (if (zerop argnum)
                         (gather-predicate-extent-index term)
                         (gather-gaf-arg-index term argnum pred)))
         (count (length assertions))
         (body (make-string-output-stream)))
    (format body "<h1>~:d assertion~:p: <span class=cycl>~a</span> ~a</h1>"
            count (browser-term-html term)
            (if (zerop argnum)
                "as predicate"
                (format nil "as argument ~d~@[ of <span class=cycl>~a</span>~]"
                        argnum (and pred (browser-term-html pred)))))
    (write-string "<ul>" body)
    (loop for assertion in (nthcdr start assertions)
          repeat *browser-page-size*
          do (write-string (browser-gaf-html assertion) body))
    (write-string "</ul>" body)
    (when (> count (+ start *browser-page-size*))
      (format body "<p><a href=\"/gafs?~a&amp;arg=~d~@[&amp;pred=~a~]&amp;start=~d\">next ~d</a></p>"
              (browser-term-parameters term) argnum
              (and pred-name (browser-url-encode pred-name))
              (+ start *browser-page-size*) *browser-page-size*))
    (browser-page "Assertions" (get-output-stream-string body))))

(defun browser-rules-page (parameters)
  (let* ((term (browser-requested-term parameters))
         (rules nil)
         (body (make-string-output-stream)))
    ;; A rule is indexed by the predicates of its literals, by the collection
    ;; of an #$isa or #$genls literal, by a function it uses, and otherwise
    ;; under "other".
    (flet ((note (assertions)
             (dolist (assertion assertions)
               (when (and (assertion-p assertion) (rule-assertion? assertion))
                 (pushnew assertion rules)))))
      (dolist (sense '(:pos :neg))
        (note (ignore-errors (gather-predicate-rule-index term sense)))
        (note (ignore-errors (gather-isa-rule-index term sense)))
        (note (ignore-errors (gather-genls-rule-index term sense)))
        (note (ignore-errors (gather-genl-mt-rule-index term sense))))
      (note (ignore-errors (gather-function-rule-index term)))
      (note (ignore-errors (gather-other-index term))))
    (setf rules (nreverse rules))
    (format body "<h1>~:d rule~:p that mention <span class=cycl>~a</span></h1><ul>"
            (length rules) (browser-term-html term))
    (loop for assertion in rules
          repeat *browser-page-size*
          do (write-string (browser-gaf-html assertion) body))
    (write-string "</ul>" body)
    (when (> (length rules) *browser-page-size*)
      (format body "<p class=mt>The first ~d are shown.</p>" *browser-page-size*))
    (browser-page "Rules" (get-output-stream-string body))))

;; [Clyc] 2026-12-31: as the assert tool of Cyc's browser (KE-ASSERT) does,
;; an assertion made here is stamped with the cyclist of the options page
;; and the time. With no cyclist set nothing is stamped.
(defun browser-stamp (sentence mt)
  (let ((cyclist (ignore-errors (the-cyclist))))
    (when (fort-p cyclist)
      (ignore-errors
       (let ((*fi-last-assertions-asserted*
               (remove-if #'asserted-assertion-timestamped?
                          (remove-if-not #'asserted-assertion?
                                         (with-browser-kb (browser-find-assertions sentence mt))))))
         (when *fi-last-assertions-asserted*
           (fi-timestamp-assertion-int cyclist (the-date) nil (the-second))))))))

(defun browser-differ-in-strings-only? (old new)
  "True when NEW is OLD with one or more of its strings changed and nothing else."
  (let ((changed? nil))
    (labels ((same? (a b)
               (cond ((and (stringp a) (stringp b))
                      (unless (string= a b) (setf changed? t))
                      t)
                     ((and (consp a) (consp b))
                      (and (same? (car a) (car b)) (same? (cdr a) (cdr b))))
                     (t (equal a b)))))
      (and (same? old new) changed?))))

;; [Clyc] 2026-12-31: Cyc's "Show Assertions in English", set on /options
(defvar *browser-show-english?* nil
  "When true, each listed assertion has its English paraphrase beneath it.")

(defun browser-english-html (assertion)
  "The English of ASSERTION as a line to put under it, or the empty string."
  (if *browser-show-english?*
      (let ((english (ignore-errors (generate-sentence (assertion-el-formula assertion)))))
        (if (and (stringp english) (plusp (length english)))
            (format nil "<br><span class=mt>~a</span>" (browser-escape english))
            ""))
      ""))

(defun browser-support-html (support)
  (cond ((assertion-p support)
         (format nil "<span class=cycl>~a</span> <span class=mt>in ~a <a href=\"/assertion?id=~d\">detail</a></span>~a"
                 (browser-term-html (ignore-errors (assertion-el-formula support)))
                 (browser-term-html (assertion-mt support))
                 (assertion-id support)
                 (browser-english-html support)))
        ((and (consp support) (keywordp (first support)))
         (format nil "<span class=mt>~(~a~)</span> <span class=cycl>~a</span>"
                 (first support) (browser-term-html (second support))))
        (t (format nil "<span class=cycl>~a</span>"
                   (browser-term-html (or (ignore-errors (support-sentence support)) support))))))

(defun browser-assertion-page (parameters)
  (let* ((id (browser-integer (or (browser-parameter "id" parameters) "")))
         (assertion (or (find-assertion-by-id id) (error 'browser-not-found :text (format nil "There is no assertion ~d." id))))
         (formula (assertion-el-formula assertion))
         (body (make-string-output-stream)))
    (format body "<h1>Assertion ~d</h1><p class=cycl>~a</p>" id (browser-term-html formula))
    (let ((english (ignore-errors (generate-sentence formula))))
      (when english
        (format body "<p>~a</p>" (browser-escape english))))
    (format body "<table><tr><th>Microtheory</th><td class=cycl>~a</td></tr>~
                  <tr><th>Truth</th><td>~(~a~)</td></tr><tr><th>Strength</th><td>~(~a~)</td></tr>~
                  <tr><th>Direction</th><td>~(~a~)</td></tr>~@[<tr><th>Asserted by</th><td class=cycl>~a</td></tr>~]~
                  ~@[<tr><th>Asserted on</th><td>~a</td></tr>~]~@[<tr><th>HL formula</th><td class=cycl>~a</td></tr>~]</table>"
            (browser-term-html (assertion-mt assertion))
            (assertion-truth assertion) (assertion-strength assertion)
            (assertion-direction assertion)
            ;; [Clyc] 2026-12-31: who asserted it and when, and the stored
            ;; form where it is not the sentence itself, as Cyc's browser shows
            (let ((who (ignore-errors (asserted-by assertion))))
              (and who (browser-term-html who)))
            (let ((date (ignore-errors (asserted-when assertion))))
              (and (integerp date) (<= 10000101 date 99991231)
                   (format nil "~d-~2,'0d-~2,'0d"
                           (floor date 10000) (mod (floor date 100) 100) (mod date 100))))
            (let ((hl (ignore-errors (assertion-formula assertion))))
              (and hl (not (equal hl formula)) (browser-term-html hl))))
    ;; the tools that take this sentence
    (let ((sentence-text (browser-url-encode (let ((*print-pretty* nil)) (prin1-to-string formula))))
          (mt-text (browser-url-encode (let ((*print-pretty* nil)) (prin1-to-string (assertion-mt assertion))))))
      (format body "<p><a href=\"/wff?s=~a&amp;mt=~a\">WFF check</a> | ~
                    <a href=\"/find?s=~a\">Find similar</a> (the same sentence in any microtheory) | ~
                    <a href=\"/query?s=~a&amp;mt=~a\">Query similar</a> | ~
                    <a href=\"/edit?sentence=~a&amp;mt=~a\">Assert similar</a> | ~
                    <a href=\"/edit?sentence=~a&amp;mt=~a\">Assert meta</a> (a sentence about this assertion) | ~
                    <a href=\"/diagnose?id=~d\">Diagnose</a></p>"
              sentence-text mt-text sentence-text sentence-text mt-text sentence-text mt-text
              (browser-url-encode
               (let ((*print-pretty* nil))
                 (format nil "(#$comment (#$ist ~s ~s) \"\")" (assertion-mt assertion) formula)))
              mt-text id))
    ;; [Clyc] 2026-12-31: the assertions about this assertion (meta-assertions)
    (let ((meta (remove assertion (ignore-errors (with-every-mt-relevant (gather-index assertion t))))))
      (when meta
        (format body "<h2>Said about it <span class=n>~:d</span></h2><ul>" (length meta))
        (loop for other in meta
              repeat *browser-page-size*
              do (format body "<li>~a</li>" (browser-support-html other)))
        (write-string "</ul>" body)))
    (format body "<h2>Why it is in the KB</h2>~:[~;<p class=mt><a href=\"/justify?id=~d\">Justify</a>: the whole chain, down to what was asserted</p>~]<ul>"
            (notevery #'asserted-argument-p (assertion-arguments assertion)) id)
    (dolist (argument (assertion-arguments assertion))
      (if (asserted-argument-p argument)
          (write-string "<li>It was asserted.</li>" body)
          (progn
            (write-string "<li>It follows from:<ul>" body)
            (dolist (support (ignore-errors (deduction-supports argument)))
              (format body "<li>~a</li>" (browser-support-html support)))
            (write-string "</ul></li>" body))))
    (write-string "</ul>" body)
    (let ((dependents (ignore-errors (assertion-dependents assertion))))
      (when dependents
        (format body "<h2>What rests on it <span class=n>~:d</span></h2><ul>" (length dependents))
        (loop for deduction in dependents
              repeat 100
              do (let ((conclusion (ignore-errors (deduction-assertion deduction))))
                   (when (assertion-p conclusion)
                     (format body "<li>~a</li>" (browser-support-html conclusion)))))
        (write-string "</ul>" body)))
    ;; [Clyc] 2026-12-31: edit, change microtheory, strength or direction
    ;; (one form; CYC-EDIT does it), and reassert, as Cyc's browser has them
    (when (some #'asserted-argument-p (assertion-arguments assertion))
      (let ((sentence-text (browser-escape (let ((*print-pretty* nil)) (prin1-to-string formula))))
            (mt-text (browser-escape (let ((*print-pretty* nil)) (prin1-to-string (assertion-mt assertion))))))
        (format body "<h2>Change</h2><form method=post action=\"/edit\">~
                      <input type=hidden name=token value=\"~a\"><input type=hidden name=action value=change>~
                      <input type=hidden name=oldsentence value=\"~a\"><input type=hidden name=oldmt value=\"~a\">~
                      <p><label>Sentence<br><textarea name=sentence rows=3 class=cycl>~a</textarea></label></p>~
                      <p><label>Microtheory <input type=text name=mt size=40 value=\"~a\"></label> ~
                      <label>Strength <select name=strength>~
                      <option value=default~:[~; selected~]>default</option>~
                      <option value=monotonic~:[~; selected~]>monotonic</option></select></label> ~
                      <label>Direction <select name=direction>~
                      <option value=backward~:[~; selected~]>backward</option>~
                      <option value=forward~:[~; selected~]>forward</option>~
                      <option value=code~:[~; selected~]>code</option></select></label> ~
                      <input type=submit value=\"Change it\"></p>~
                      <p><label><input type=checkbox name=typo value=1> it is only a typo in a string: keep who asserted it and when</label></p></form>~
                      <form method=post action=\"/edit\">~
                      <input type=hidden name=token value=\"~a\"><input type=hidden name=action value=reassert>~
                      <input type=hidden name=sentence value=\"~a\"><input type=hidden name=mt value=\"~a\">~
                      <input type=submit value=\"Reassert\"> <span class=mt>takes it away and asserts it afresh, so that what follows from it is worked out again</span></form>"
                *browser-token* sentence-text mt-text sentence-text mt-text
                (eq :default (assertion-strength assertion))
                (eq :monotonic (assertion-strength assertion))
                (eq :backward (assertion-direction assertion))
                (eq :forward (assertion-direction assertion))
                (eq :code (assertion-direction assertion))
                *browser-token* sentence-text mt-text)))
    (when (some #'asserted-argument-p (assertion-arguments assertion))
      (format body "<h2>Remove</h2><form method=post action=\"/edit\">~
                    <input type=hidden name=token value=\"~a\"><input type=hidden name=action value=unassert>~
                    <input type=hidden name=sentence value=\"~a\"><input type=hidden name=mt value=\"~a\">~
                    <input type=submit value=\"Unassert this\"></form>"
              *browser-token*
              (browser-escape (let ((*print-pretty* nil)) (prin1-to-string formula)))
              (browser-escape (let ((*print-pretty* nil)) (prin1-to-string (assertion-mt assertion))))))
    ;; [Clyc] 2026-12-31: Cyc's "Rename Variables" for a rule
    (let ((variables (browser-sentence-variables formula)))
      (when (and variables (some #'asserted-argument-p (assertion-arguments assertion)))
        (format body "<form method=post action=\"/edit\">~
                      <input type=hidden name=token value=\"~a\"><input type=hidden name=action value=renamevars>~
                      <input type=hidden name=sentence value=\"~a\"><input type=hidden name=mt value=\"~a\">~
                      <p>Rename variables: ~{<label>~a <input type=text name=\"v~a\" size=12 value=\"~a\"></label> ~}~
                      <input type=submit value=\"Rename\"></p></form>"
                *browser-token*
                (browser-escape (let ((*print-pretty* nil)) (prin1-to-string formula)))
                (browser-escape (let ((*print-pretty* nil)) (prin1-to-string (assertion-mt assertion))))
                (loop for variable in variables
                      for name = (browser-escape (symbol-name variable))
                      collect name collect (subseq name 1) collect name))))
    ;; [Clyc] 2026-12-31: Cyc's "Repropagate": run forward inference from
    ;; this assertion again
    (format body "<form method=post action=\"/edit\">~
                  <input type=hidden name=token value=\"~a\"><input type=hidden name=action value=repropagate>~
                  <input type=hidden name=sentence value=\"~a\"><input type=hidden name=mt value=\"~a\">~
                  <input type=submit value=\"Repropagate\"> <span class=mt>forward inference from this assertion once more</span></form>"
            *browser-token*
            (browser-escape (let ((*print-pretty* nil)) (prin1-to-string formula)))
            (browser-escape (let ((*print-pretty* nil)) (prin1-to-string (assertion-mt assertion)))))
    ;; [Clyc] 2026-12-31: Cyc's "Perform TMS": look at each argument again
    ;; and drop one that rests on something no longer in the KB
    (format body "<form method=post action=\"/edit\">~
                  <input type=hidden name=token value=\"~a\"><input type=hidden name=action value=tms>~
                  <input type=hidden name=sentence value=\"~a\"><input type=hidden name=mt value=\"~a\">~
                  <input type=submit value=\"Reconsider\"> <span class=mt>truth maintenance: drops an argument that rests on what is no longer there</span></form>"
            *browser-token*
            (browser-escape (let ((*print-pretty* nil)) (prin1-to-string formula)))
            (browser-escape (let ((*print-pretty* nil)) (prin1-to-string (assertion-mt assertion)))))
    ;; [Clyc] 2026-12-31: Cyc's "Blast": take the assertion out whatever it
    ;; rests on (FI-BLAST), for one that follows from others too
    (format body "<form method=post action=\"/edit\">~
                  <input type=hidden name=token value=\"~a\"><input type=hidden name=action value=blast>~
                  <input type=hidden name=sentence value=\"~a\"><input type=hidden name=mt value=\"~a\">~
                  <input type=submit value=\"Blast\"> <span class=mt>removes it with all it rests on here, asserted or deduced; what it follows from stays, so a rule may put it back</span></form>"
            *browser-token*
            (browser-escape (let ((*print-pretty* nil)) (prin1-to-string formula)))
            (browser-escape (let ((*print-pretty* nil)) (prin1-to-string (assertion-mt assertion)))))
    (browser-page (format nil "Assertion ~d" id) (get-output-stream-string body))))

;; [Clyc] 2026-12-31: a term by its English name, as the box of Cyc's browser
;; finds "dog": the strings the KB gives terms with #$prettyString,
;; #$prettyString-Canonical, #$nameString and #$termStrings, read once into a
;; table (made again when the number of assertions has changed).
(defvar *browser-name-table* nil "(assertion-count . table from a lower-case string to terms)")

(defun browser-name-table ()
  (unless (and *browser-name-table* (= (car *browser-name-table*) (assertion-count)))
    (let ((table (make-hash-table :test #'equal)))
      (dolist (name '("prettyString" "prettyString-Canonical" "nameString" "termStrings" "preferredNameString"))
        (let ((pred (find-constant name)))
          (when pred
            (dolist (assertion (ignore-errors (gather-predicate-extent-index pred)))
              (let ((term (ignore-errors (gaf-arg1 assertion)))
                    (string (ignore-errors (gaf-arg2 assertion))))
                (when (and (fort-p term) (stringp string))
                  (pushnew term (gethash (string-downcase string) table))))))))
      (setf *browser-name-table* (cons (assertion-count) table))))
  (cdr *browser-name-table*))

(defun browser-terms-named (text)
  (and (plusp (length text))
       (with-browser-kb (gethash (string-downcase text) (browser-name-table)))))

(defun browser-search (parameters)
  (let* ((text (or (browser-parameter "q" parameters) ""))
         (text (string-trim " " (if (and (> (length text) 2) (string= "#$" text :end2 2))
                                    (subseq text 2)
                                    text)))
         (exact (and (plusp (length text)) (find-constant text))))
    (if exact
        (values "303 See Other" "" "text/plain" (browser-term-url exact))
        (let ((body (make-string-output-stream)))
          (let ((named (browser-terms-named text)))
            (when named
              (format body "<h2>~:d term~:p with the English name &quot;~a&quot;</h2><p class=cycl>~{~a~^<br>~}</p>"
                      (length named) (browser-escape text)
                      (mapcar #'browser-term-html (if (> (length named) 200) (subseq named 0 200) named)))))
          (multiple-value-bind (starting containing)
              (if (plusp (length text)) (constants-with-name-matching text) (values nil nil))
            (loop for (matches where) in (list (list starting "starts with")
                                               (list containing "contains"))
                  do (format body "<h2>~:d constant~:p whose name ~a &quot;~a&quot;</h2><p class=cycl>"
                             (length matches) where (browser-escape text))
                     (loop for constant in matches
                           repeat 500
                           do (format body "~a<br>" (browser-term-html constant)))
                     (when (> (length matches) 500)
                       (write-string "<span class=mt>The first 500 are shown.</span>" body))
                     (write-string "</p>" body)))
          (values "200 OK" (browser-page "Search" (get-output-stream-string body)))))))

;; [Clyc] 2026-12-31. Returns the multiple values BROWSER-DISPATCH expects.
(defun browser-query-answers-export (answers why? format)
  (flet ((bindings (answer) (if why? (first answer) answer))
         (value-text (value) (let ((*print-pretty* nil)) (prin1-to-string value))))
    (if (equal format "text")
        (values "200 OK"
                (with-output-to-string (out)
                  (dolist (answer answers)
                    (loop for (nil . value) in (bindings answer)
                          for first? = t then nil
                          do (unless first? (write-char #\Tab out))
                             (write-string (substitute #\Space #\Tab
                                                       (substitute #\Space #\Newline (value-text value)))
                                           out))
                    (terpri out)))
                "text/plain; charset=utf-8")
        (values "200 OK"
                (with-output-to-string (out)
                  (format out "<?xml version=\"1.0\" encoding=\"UTF-8\"?>~%<results>~%")
                  (dolist (answer answers)
                    (format out " <binding>~%")
                    (loop for (variable . value) in (bindings answer)
                          do (let ((name (remove-if-not #'alphanumericp (princ-to-string variable))))
                               (format out "  <~a>~a</~a>~%"
                                       (if (string= name "") "value" name)
                                       (browser-escape (value-text value))
                                       (if (string= name "") "value" name))))
                    (format out " </binding>~%"))
                  (format out "</results>~%"))
                "application/xml; charset=utf-8"))))

(defun browser-query-page (parameters)
  (let* ((text (browser-parameter "s" parameters))
         (mt-text (browser-parameter "mt" parameters))
         (depth (parse-integer (or (browser-parameter "depth" parameters) "0") :junk-allowed t))
         (max-number (parse-integer (or (browser-parameter "max" parameters) "") :junk-allowed t))
         (why? (and (browser-parameter "why" parameters) t))
         (body (make-string-output-stream)))
    (format body "<h1>Query</h1><form action=\"/query\">~
                  <p><label>Sentence<br><textarea name=s rows=4 class=cycl>~a</textarea></label></p>~
                  <p><label>Microtheory <input type=text name=mt size=30 value=\"~a\"></label> ~
                  <label>Rule depth <input type=text name=depth size=2 value=\"~d\"></label> ~
                  <label>At most <input type=text name=max size=5 value=\"~@[~d~]\"> answers</label> ~
                  <label><input type=checkbox name=why value=1~:[~; checked~]> show why</label> ~
                  <input type=submit value=Ask></p>~a</form>~
                  <p class=mt>Example: (#$and (#$isa ?X #$Planet) (#$comment ?X ?C)). ~
                  The microtheory defaults to EverythingPSC, which sees all of them.</p>"
            (browser-escape (or text "")) (browser-escape (or mt-text "EverythingPSC"))
            (or depth 0) max-number why?
            ;; [Clyc] 2026-12-31: more of the parameters of Cyc's query tool
            (browser-query-extra-form parameters))
    (when text
      (let* ((sentence (browser-read-cycl text))
             (mt (browser-read-mt mt-text))
             (properties (append (list :max-transformation-depth (or depth 0))
                                 (and max-number (list :max-number max-number))
                                 (and why? (list :return :bindings-and-supports))
                                 (browser-query-extra-properties parameters)))
             (start (get-internal-real-time)))
        (multiple-value-bind (answers halt-reason)
            (with-api-request-lock
              (sb-ext:with-timeout *browser-query-seconds*
                (new-cyc-query sentence mt properties)))
          ;; [Clyc] 2026-12-31: the answers as text or XML to save, as Cyc's
          ;; "Save Answers" gives them
          (let ((out (browser-parameter "out" parameters)))
            (when (member out '("text" "xml") :test #'equal)
              (return-from browser-query-page
                (browser-query-answers-export answers why? out))))
          (format body "<h2>~:d answer~:p <span class=n>~(~a~), ~,2f s</span></h2>"
                  (length answers) halt-reason
                  (/ (- (get-internal-real-time) start) internal-time-units-per-second))
          (format body "<p class=mt><a href=\"/inference?s=~a&amp;mt=~a&amp;depth=~d\">Examine the inference tree</a></p>"
                  (browser-url-encode text) (browser-url-encode (or mt-text "EverythingPSC")) (or depth 0))
          (when answers
            (let ((link (format nil "/query?~{~a=~a~^&amp;~}"
                                (loop for (key . value) in parameters
                                      unless (equal key "out")
                                        collect (browser-url-encode key)
                                        and collect (browser-url-encode value)))))
              (format body "<p class=mt>Save the answers as <a href=\"~a&amp;out=text\">text</a> ~
                            (tabs between the values, an answer a line) or <a href=\"~a&amp;out=xml\">XML</a>.</p>"
                      link link)))
          ;; With "show why" each answer is (BINDINGS SUPPORTS): the
          ;; assertions and computed facts its proof rests on.
          (flet ((answer-bindings (answer) (if why? (first answer) answer))
                 (why-html (answer)
                   (format nil "<ul>~{<li>~a</li>~}</ul>"
                           (mapcar #'browser-support-html (second answer)))))
            (cond ((null answers) (write-string "<p>No answers: not known to be true.</p>" body))
                  ((every (lambda (answer) (null (answer-bindings answer))) answers)
                   (write-string "<p class=ok>True.</p>" body)
                   (when why?
                     (loop for answer in answers
                           repeat 20
                           do (format body "<p>Because:</p>~a" (why-html answer)))))
                  (t
                   (let ((variables (mapcar #'car (answer-bindings (first answers)))))
                     (format body "<table><tr>~{<th class=cycl>~a</th>~}~:[~;<th>Because</th>~]</tr>"
                             (mapcar (lambda (v) (browser-escape (princ-to-string v))) variables)
                             why?)
                     (loop for answer in answers
                           repeat 2000
                           do (write-string "<tr>" body)
                              (dolist (variable variables)
                                (format body "<td class=cycl>~a</td>"
                                        (browser-term-html
                                         (cdr (assoc variable (answer-bindings answer))))))
                              (when why?
                                (format body "<td>~a</td>" (why-html answer)))
                              (write-string "</tr>" body))
                     (write-string "</table>" body))))))))
    (browser-page "Query" (get-output-stream-string body))))

;; [Clyc] 2026-12-30: the changes made to the KB, newest first, read as text
;; from the journal file (nothing in it is evaluated or read as Lisp).
(defparameter *browser-journal-lines* 300
  "How many of the journal's last entries the Changes page shows.")

(defun browser-journal-page ()
  (let ((file *kb-journal-file*)
        (body (make-string-output-stream)))
    (write-string "<h1>Changes to the KB</h1>" body)
    (cond ((null file)
           (write-string "<p>No journal is open, so changes are not being recorded.</p>" body))
          ((not (probe-file file))
           (write-string "<p>The journal is open and has no entries yet.</p>" body))
          (t
           (let ((lines nil) (count 0))
             (with-open-file (in file :direction :input :external-format :utf-8)
               (loop for line = (read-line in nil nil)
                     while line
                     do (when (plusp (length line))
                          (incf count)
                          (push line lines)
                          (when (> (length lines) (* 2 *browser-journal-lines*))
                            (setf lines (subseq lines 0 *browser-journal-lines*))))))
             (format body "<p>~:d change~:p recorded~:[~;; the last ~:d are shown, newest first~].</p><ol reversed class=cycl>"
                     count (> count *browser-journal-lines*) *browser-journal-lines*)
             (loop for line in lines
                   repeat *browser-journal-lines*
                   do (format body "<li>~a</li>"
                              (browser-escape (if (> (length line) 600)
                                                  (concatenate 'string (subseq line 0 600) " ...")
                                                  line))))
             (write-string "</ol>" body))))
    (browser-page "Changes" (get-output-stream-string body))))

(defun browser-refusal-html (sentence mt)
  "A list of the reasons the KB gives for not accepting SENTENCE in MT, or the empty string."
  (let ((reasons (ignore-errors (why-not-wff sentence mt))))
    (if (and (consp reasons) (listp reasons))
        (with-output-to-string (out)
          (write-string "<p>Because:</p><ul>" out)
          (loop for reason in reasons
                repeat 20
                do (format out "<li class=cycl>~a</li>"
                           (browser-escape (let ((*print-pretty* nil)
                                                 (*print-length* 30))
                                             (prin1-to-string reason)))))
          (write-string "</ul>" out))
        "")))

(defun browser-do-edit (parameters)
  "Carry out the change a form asks for and return a line of HTML about it."
  (let ((action (browser-parameter "action" parameters))
        (sentence-text (browser-parameter "sentence" parameters))
        (mt-text (browser-parameter "mt" parameters))
        (name (browser-parameter "name" parameters)))
    (with-api-request-lock
      (cond ((equal action "create")
             (unless (and name (valid-constant-name-p name)) (browser-refuse "Not a valid constant name."))
             (when (find-constant name) (browser-refuse "~a exists already." name))
             ;; [Clyc] 2026-12-31: with the two fields of Cyc's Categorize
             ;; Term: a collection it is an instance of, one it specializes
             (let* ((isa-name (browser-parameter "isa" parameters))
                    (genls-name (browser-parameter "genls" parameters))
                    (isa-col (and isa-name (plusp (length isa-name))
                                  (or (find-constant isa-name)
                                      (browser-refuse "There is no constant named ~a." isa-name))))
                    (genls-col (and genls-name (plusp (length genls-name))
                                    (or (find-constant genls-name)
                                        (browser-refuse "There is no constant named ~a." genls-name))))
                    (cat-mt (and (or isa-col genls-col)
                                 (browser-read-mt (let ((text (browser-parameter "catmt" parameters)))
                                                    (if (and text (plusp (length text))) text "UniversalVocabularyMt")))))
                    (constant (cyc-create-new-ephemeral name))
                    (notes nil))
               (loop for (pred collection) in (list (list #$isa isa-col) (list #$genls genls-col))
                     do (when collection
                          (let ((sentence (list pred constant collection)))
                            (push (if (cyc-assert sentence cat-mt)
                                      (format nil "<p class=ok>Asserted ~a in ~a.</p>"
                                              (browser-cycl sentence) (browser-cycl cat-mt))
                                      (format nil "<p class=err>The KB did not accept ~a in ~a.</p>~a"
                                              (browser-cycl sentence) (browser-cycl cat-mt)
                                              (browser-refusal-html sentence cat-mt)))
                                  notes))))
               (format nil "<p class=ok>Created <span class=cycl>~a</span>.</p>~{~a~}"
                       (browser-term-html constant) (reverse notes))))
            ;; [Clyc] 2026-12-31: Cyc's Recreate (CYC-RECREATE)
            ((equal action "recreate")
             (let ((constant (or (and name (find-constant name))
                                 (browser-refuse "There is no constant named ~a." name))))
               (cyc-recreate constant)
               (format nil "<p class=ok>Recreated <span class=cycl>~a</span>: every assertion that mentioned it is gone.</p>"
                       (browser-term-html constant))))
            ((equal action "renamevars")
             (unless (and sentence-text mt-text) (browser-refuse "Give a sentence and a microtheory."))
             (let* ((sentence (browser-read-cycl sentence-text))
                    (mt (browser-read-mt mt-text))
                    (old (or (first (with-browser-kb (browser-find-assertions sentence mt)))
                             (browser-refuse "That assertion is no longer in the KB.")))
                    (variables (browser-sentence-variables sentence))
                    (pairs (loop for variable in variables
                                 for text = (string-upcase
                                             (string-trim " " (or (browser-parameter
                                                                   (format nil "v~a" (subseq (symbol-name variable) 1))
                                                                   parameters)
                                                                  (symbol-name variable))))
                                 for name = (if (and (plusp (length text)) (char= #\? (char text 0)))
                                                text
                                                (concatenate 'string "?" text))
                                 do (unless (and (> (length name) 1)
                                                 (alpha-char-p (char name 1))
                                                 (every (lambda (char) (or (alphanumericp char) (char= char #\-)))
                                                        (subseq name 1)))
                                      (browser-refuse "~a is no variable name: a letter, then letters, digits and hyphens."
                                                      name))
                                 collect (cons variable (intern name (symbol-package variable)))))
                    (new-sentence (sublis pairs sentence)))
               (unless (= (length (remove-duplicates (mapcar #'cdr pairs))) (length pairs))
                 (browser-refuse "Two variables would get the same name."))
               (when (equal new-sentence sentence) (browser-refuse "No name was changed."))
               (let ((done? (cyc-edit sentence new-sentence mt mt
                                      (list :strength (assertion-strength old)
                                            :direction (assertion-direction old)))))
                 (format nil "<p class=~:[err~;ok~]>~:[The KB did not accept:~;Variables renamed:~] ~a in ~a.</p>"
                         done? done? (browser-cycl new-sentence) (browser-cycl mt)))))
            ((equal action "repropagate")
             (unless (and sentence-text mt-text) (browser-refuse "Give a sentence and a microtheory."))
             (let* ((sentence (browser-read-cycl sentence-text))
                    (mt (browser-read-mt mt-text))
                    (assertions (with-browser-kb (browser-find-assertions sentence mt)))
                    (before (assertion-count)))
               (unless assertions (browser-refuse "That sentence is not asserted in that microtheory."))
               (dolist (assertion assertions)
                 (queue-forward-assertion assertion))
               (perform-forward-inference)
               (format nil "<p class=ok>Forward inference was run from ~a in ~a: ~:d new assertion~:p.</p>"
                       (browser-cycl sentence) (browser-cycl mt) (max 0 (- (assertion-count) before)))))
            ((equal action "kill")
             (let ((constant (or (and name (find-constant name))
                                 (browser-refuse "There is no constant named ~a." name))))
               (cyc-kill constant)
               (format nil "<p class=ok>Killed ~a and every assertion that mentioned it.</p>"
                       (browser-escape name))))
            ;; [Clyc] 2026-12-30: rename and merge, as the Cyc browser has
            ;; them; CYC-RENAME and CYC-MERGE do the work.
            ((equal action "rename")
             (let ((constant (or (and name (find-constant name))
                                 (browser-refuse "There is no constant named ~a." name)))
                   (new-name (browser-parameter "newname" parameters)))
               (unless (and new-name (valid-constant-name-p new-name)) (browser-refuse "Not a valid constant name."))
               (when (find-constant new-name) (browser-refuse "~a exists already." new-name))
               (cyc-rename constant new-name)
               (format nil "<p class=ok>Renamed ~a to <span class=cycl>~a</span>.</p>"
                       (browser-escape name) (browser-term-html constant))))
            ((equal action "merge")
             (let* ((new-name (browser-parameter "newname" parameters))
                    (going (or (and name (find-constant name))
                               (browser-refuse "There is no constant named ~a." name)))
                    (kept (or (and new-name (find-constant new-name))
                              (browser-refuse "There is no constant named ~a." new-name))))
               (when (eq going kept) (browser-refuse "The two are the same constant."))
               (cyc-merge going kept)
               (format nil "<p class=ok>Merged ~a into <span class=cycl>~a</span>.</p>"
                       (browser-escape name) (browser-term-html kept))))
            ((member action '("assert" "unassert" "blast" "tms") :test #'equal)
             (unless (and sentence-text mt-text) (browser-refuse "Give a sentence and a microtheory."))
             (let* ((sentence (browser-read-cycl sentence-text))
                    (mt (browser-read-mt mt-text))
                    ;; [Clyc] 2026-12-31: strength and direction, as in
                    ;; Cyc's Assert tool; left alone, a fact is forward
                    ;; and a rule backward
                    (properties (append
                                 (let ((text (browser-parameter "strength" parameters)))
                                   (cond ((equal text "monotonic") (list :strength :monotonic))
                                         ((equal text "default") (list :strength :default))))
                                 (let ((text (browser-parameter "direction" parameters)))
                                   (cond ((equal text "forward") (list :direction :forward))
                                         ((equal text "backward") (list :direction :backward))
                                         ((equal text "code") (list :direction :code))))))
                    (done? (cond ((equal action "assert") (cyc-assert sentence mt properties))
                                 ((equal action "blast") (fi-blast sentence mt))
                                 ((equal action "tms") (cyc-tms-reconsider-sentence sentence mt))
                                 (t (cyc-unassert sentence mt)))))
               (when (and done? (equal action "assert"))
                 (browser-stamp sentence mt))
               (format nil "<p class=~a>~a ~a in ~a.</p>~a"
                       (if done? "ok" "err")
                       (cond ((not done?) "The KB did not accept:")
                             ((equal action "assert") "Asserted")
                             ((equal action "blast") "Blasted")
                             ((equal action "tms") "Reconsidered")
                             (t "Unasserted"))
                       (browser-cycl sentence) (browser-cycl mt)
                       ;; [Clyc] 2026-12-30: a refused assert says why, as
                       ;; the Cyc browser does: the violations WHY-NOT-WFF
                       ;; finds, each as readable text.
                       (if (and (not done?) (equal action "assert"))
                           (browser-refusal-html sentence mt)
                           ""))))
            ;; [Clyc] 2026-12-31: the assertion page's Change and Reassert
            ((member action '("change" "reassert") :test #'equal)
             (unless (and sentence-text mt-text) (browser-refuse "Give a sentence and a microtheory."))
             (let* ((reassert? (equal action "reassert"))
                    (sentence (browser-read-cycl sentence-text))
                    (mt (browser-read-mt mt-text))
                    (old-sentence (if reassert?
                                      sentence
                                      (browser-read-cycl (or (browser-parameter "oldsentence" parameters)
                                                             (browser-refuse "The old sentence is missing.")))))
                    (old-mt (if reassert?
                                mt
                                (browser-read-mt (or (browser-parameter "oldmt" parameters)
                                                     (browser-refuse "The old microtheory is missing.")))))
                    (old (or (first (browser-find-assertions old-sentence old-mt))
                             (browser-refuse "That assertion is no longer in the KB.")))
                    (strength (let ((text (browser-parameter "strength" parameters)))
                                (cond ((equal text "monotonic") :monotonic)
                                      ((equal text "default") :default)
                                      (t (assertion-strength old)))))
                    (direction (let ((text (browser-parameter "direction" parameters)))
                                 (cond ((equal text "forward") :forward)
                                       ((equal text "backward") :backward)
                                       ((equal text "code") :code)
                                       (t (assertion-direction old)))))
                    ;; [Clyc] 2026-12-31: Cyc's "Fix Typo": the sentences
                    ;; may differ in a string only, nothing else changes,
                    ;; and the new assertion keeps the old one's bookkeeping
                    (typo? (and (not reassert?) (browser-parameter "typo" parameters) t))
                    (old-by (and typo? (ignore-errors (asserted-by old))))
                    (old-when (and typo? (ignore-errors (asserted-when old))))
                    (old-second (and typo? (ignore-errors (asserted-second old))))
                    (done? (progn
                             (when typo?
                               (unless (and (equal mt old-mt)
                                            (eq strength (assertion-strength old))
                                            (eq direction (assertion-direction old))
                                            (browser-differ-in-strings-only? old-sentence sentence))
                                 (browser-refuse "A typo fix changes a string of the sentence and nothing else.")))
                             (cyc-edit old-sentence sentence old-mt mt
                                       (list :strength strength :direction direction))))
                    (new (and done? (first (browser-find-assertions sentence mt)))))
               (when (and done? (not typo?) (not reassert?))
                 (browser-stamp sentence mt))
               (when (and typo? new)
                 (ignore-errors
                  (when old-by (set-assertion-asserted-by new old-by))
                  (when old-when (set-assertion-asserted-when new old-when))
                  (when old-second (set-assertion-asserted-second new old-second))))
               (format nil "<p class=~a>~a ~a in ~a~@[ (<a href=\"/assertion?id=~d\">the assertion</a>)~].</p>~a"
                       (if done? "ok" "err")
                       (cond ((not done?) "The KB did not accept:")
                             (reassert? "Reasserted")
                             (t "Changed to"))
                       (browser-cycl sentence) (browser-cycl mt)
                       (and new (assertion-id new))
                       (if done? "" (browser-refusal-html sentence mt)))))
            ;; [Clyc] 2026-12-31: create a term under another, or like another
            ((member action '("createunder" "similar") :test #'equal)
             (browser-do-create-from action name parameters))
            (t (browser-refuse "Unknown action."))))))

(defun browser-edit-page (parameters result)
  (let ((token *browser-token*)
        ;; [Clyc] 2026-12-31: a term's page links here with its name
        (name (browser-escape (or (browser-parameter "name" parameters) ""))))
    (browser-page
     "Edit"
     (format nil "<h1>Change the KB</h1>~@[~a~]~
                  <p class=mt>Changes are recorded in the journal when one is open, as they are for the Lisp functions.</p>~
                  <h2>Assert or unassert</h2><form method=post action=\"/edit\">~
                  <input type=hidden name=token value=\"~a\">~
                  <p><label>Sentence<br><textarea name=sentence rows=3 class=cycl>~a</textarea></label></p>~
                  <p><label>Microtheory <input type=text name=mt size=30 value=\"~a\"></label> ~
                  <select name=action aria-label=Action><option value=assert>assert</option><option value=unassert>unassert</option></select> ~
                  <label>Strength <select name=strength><option value=\"\">default</option><option>monotonic</option></select></label> ~
                  <label>Direction <select name=direction><option value=\"\">by kind</option><option>forward</option><option>backward</option><option>code</option></select></label> ~
                  <input type=submit value=Do></p></form>~
                  <h2>Create a constant</h2><form method=post action=\"/edit\">~
                  <input type=hidden name=token value=\"~a\"><input type=hidden name=action value=create>~
                  <p><label>Name <input type=text name=name size=30></label> <input type=submit value=Create></p>~
                  <p class=mt>and, if wanted, at once: <label>instance of <input type=text name=isa size=24></label> ~
                  <label>specialization of <input type=text name=genls size=24></label> ~
                  <label>in microtheory <input type=text name=catmt size=24 value=\"UniversalVocabularyMt\"></label></p></form>~
                  <h2>Kill a constant</h2><form method=post action=\"/edit\">~
                  <input type=hidden name=token value=\"~a\"><input type=hidden name=action value=kill>~
                  <p><label>Name <input type=text name=name size=30 value=\"~a\"></label> <input type=submit value=Kill> ~
                  <span class=mt>removes it and every assertion that mentions it</span></p></form>~
                  <h2>Rename a constant</h2><form method=post action=\"/edit\">~
                  <input type=hidden name=token value=\"~a\"><input type=hidden name=action value=rename>~
                  <p><label>Name <input type=text name=name size=30 value=\"~a\"></label> ~
                  <label>New name <input type=text name=newname size=30></label> <input type=submit value=Rename></p></form>~
                  <h2>Merge one constant into another</h2><form method=post action=\"/edit\">~
                  <input type=hidden name=token value=\"~a\"><input type=hidden name=action value=merge>~
                  <p><label>The one that goes <input type=text name=name size=30 value=\"~a\"></label> ~
                  <label>The one that is kept <input type=text name=newname size=30></label> <input type=submit value=Merge> ~
                  <span class=mt>moves the facts of the first to the second and removes the first</span></p></form>"
             result token
             (browser-escape (or (browser-parameter "sentence" parameters) ""))
             (browser-escape (or (browser-parameter "mt" parameters) "BaseKB"))
             token token name token name token name))))

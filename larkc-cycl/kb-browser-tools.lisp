#|
  Copyright (c) 2026 the Clyc authors

  This file is part of Clyc

  Clyc is free software: you can redistribute it and/or modify
  it under the terms of the GNU Affero General Public License as
  published by the Free Software Foundation, either version 3 of the
  License, or (at your option) any later version.

  Clyc is distributed in the hope that it will be useful,
  but WITHOUT ANY WARRANTY; without even the implied warranty of
  MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
  GNU Affero General Public License for more details.

  You should have received a copy of the GNU Affero General Public License
  along with Clyc.  If not, see <https://www.gnu.org/licenses/>.
|#

(in-package :clyc)

;;; [Clyc] NEW, not a port. The tools of the KB browser beyond the pages of
;;; kb-browser.lisp, after the list of tools in the OpenCyc 4.0 browser
;;; (cg?cb-tools): the alphabetical index, completion of a name being typed,
;;; the history of what was looked at, finding an assertion, the
;;; well-formedness check, and the assertions that mention several terms at
;;; once. Every page here only reads the KB; what changes it stays in
;;; BROWSER-DO-EDIT, behind the token.
;;;
;;; Left out on purpose: the SubL Interactor and the loading of transcript,
;;; partition and API files (each would let a web page run Lisp or read
;;; files), logins and passwords (the browser answers one user on 127.0.0.1).

;;; The alphabetical index

(defvar *browser-alpha-names* nil
  "A sorted vector of all constant names, or NIL.")
(defvar *browser-alpha-count* -1
  "The constant count *BROWSER-ALPHA-NAMES* was made at.")
(defvar *browser-alpha-time* 0)
(defparameter *browser-alpha-seconds* 30
  "How long the sorted names are kept before they are made again.")

(defun browser-alpha-< (a b)
  (let ((mismatch (mismatch a b :test #'char-equal)))
    (cond ((null mismatch) (and (string< a b) t))
          ((>= mismatch (length a)) t)
          ((>= mismatch (length b)) nil)
          (t (char-lessp (char a mismatch) (char b mismatch))))))

(defun browser-alpha-names ()
  (when (or (null *browser-alpha-names*)
            (/= *browser-alpha-count* (constant-count))
            (> (- (get-universal-time) *browser-alpha-time*) *browser-alpha-seconds*))
    (let ((names nil))
      (do-constants (constant nil)
        (let ((name (constant-name constant)))
          (when (stringp name)
            (push name names))))
      (setf *browser-alpha-names* (sort (coerce names 'vector) #'browser-alpha-<)
            *browser-alpha-count* (constant-count)
            *browser-alpha-time* (get-universal-time))))
  *browser-alpha-names*)

(defun browser-alpha-position (names text)
  "The index of the first name not before TEXT."
  (let ((low 0) (high (length names)))
    (loop while (< low high)
          do (let ((middle (floor (+ low high) 2)))
               (if (browser-alpha-< (aref names middle) text)
                   (setf low (1+ middle))
                   (setf high middle))))
    low))

(defun browser-alpha-page (parameters)
  (let* ((names (browser-alpha-names))
         (start-text (browser-parameter "start" parameters))
         (at (browser-parameter "at" parameters))
         (start (cond (at (browser-integer at))
                      ((and start-text (plusp (length start-text)))
                       (browser-alpha-position names start-text))
                      (t 0)))
         (start (max 0 (min start (max 0 (1- (length names))))))
         (end (min (length names) (+ start *browser-page-size*)))
         (body (make-string-output-stream)))
    (format body "<h1>Alphabetical index</h1><p class=mt>~:d constants. From ~:d to ~:d.</p><p>"
            (length names) (if (< start end) (1+ start) 0) end)
    (loop for c across "ABCDEFGHIJKLMNOPQRSTUVWXYZ"
          do (format body "<a href=\"/alpha?start=~a\">~a</a> " c c))
    (format body "</p><p><a href=\"/alpha?at=0\">Top</a>")
    (when (plusp start)
      (format body " | <a href=\"/alpha?at=~d\">Page up</a>" (max 0 (- start *browser-page-size*))))
    (when (< end (length names))
      (format body " | <a href=\"/alpha?at=~d\">Page down</a>" end))
    (format body " | <a href=\"/alpha?at=~d\">Bottom</a></p>~
                  <form action=\"/alpha\"><label>Start at <input type=text name=start size=24 value=\"~a\"></label> ~
                  <input type=submit value=Go></form><p class=cycl>"
            (max 0 (- (length names) *browser-page-size*))
            (browser-escape (or start-text "")))
    (loop for i from start below end
          do (let ((name (aref names i)))
               (format body "<a href=\"/term?c=~a\">~a</a><br>"
                       (browser-url-encode name) (browser-escape name))))
    (write-string "</p>" body)
    (browser-page "Alphabetical index" (get-output-stream-string body))))

;;; Completion of a name being typed: plain text, one name a line

(defparameter *browser-completion-count* 20)

(defun browser-complete (parameters)
  (let* ((text (string-trim " " (or (browser-parameter "q" parameters) "")))
         (text (if (and (> (length text) 2) (string= "#$" text :end2 2)) (subseq text 2) text)))
    (values
     "200 OK"
     (with-output-to-string (out)
       (when (plusp (length text))
         (let* ((names (browser-alpha-names))
                (position (browser-alpha-position names text)))
           (loop for i from position below (length names)
                 repeat *browser-completion-count*
                 do (let ((name (aref names i)))
                      (if (and (>= (length name) (length text))
                               (string-equal text name :end2 (length text)))
                          (format out "~a~%" name)
                          (return)))))))
     "text/plain; charset=utf-8")))

;;; History: what was looked at since the browser started

(defparameter *browser-history-length* 40)
(defvar *browser-history-terms* nil "Term parameters (\"c=Dog\", \"n=100\"), the latest first.")
(defvar *browser-history-assertions* nil "Assertion ids, the latest first.")
(defvar *browser-history-sentences* nil "(sentence-text . mt-text) of queries, the latest first.")

(defun browser-history-push (item place-symbol)
  (let ((list (remove item (symbol-value place-symbol) :test #'equal)))
    (push item list)
    (when (> (length list) *browser-history-length*)
      (setf list (subseq list 0 *browser-history-length*)))
    (setf (symbol-value place-symbol) list)))

(defun browser-note-history (path parameters)
  "Called for every request before it is answered."
  (ignore-errors
   (cond ((string= path "/term")
          (let ((name (browser-parameter "c" parameters))
                (id (browser-parameter "n" parameters)))
            (cond ((and name (find-constant name))
                   (browser-history-push (cons :c name) '*browser-history-terms*))
                  ((and id (find-nart-by-id (browser-integer id)))
                   (browser-history-push (cons :n (browser-integer id)) '*browser-history-terms*)))))
         ((string= path "/assertion")
          (let ((id (browser-parameter "id" parameters)))
            (when (and id (find-assertion-by-id (browser-integer id)))
              (browser-history-push (browser-integer id) '*browser-history-assertions*))))
         ((string= path "/query")
          (let ((text (browser-parameter "s" parameters)))
            (when (and text (plusp (length text)) (< (length text) 2000))
              (browser-history-push (cons text (or (browser-parameter "mt" parameters) ""))
                                    '*browser-history-sentences*))))))
  nil)

(defun browser-history-page (http-method parameters)
  (when (string= http-method "POST")
    (unless (equal (browser-parameter "token" parameters) *browser-token*)
      (error "The form's token is missing or wrong; reload the page and try again."))
    (setf *browser-history-terms* nil
          *browser-history-assertions* nil
          *browser-history-sentences* nil))
  (let ((body (make-string-output-stream)))
    (format body "<h1>Recent history</h1><h2>Terms</h2>")
    (if *browser-history-terms*
        (progn
          (write-string "<p class=cycl>" body)
          (dolist (item *browser-history-terms*)
            (let ((term (if (eq :c (car item))
                            (find-constant (cdr item))
                            (find-nart-by-id (cdr item)))))
              (when term
                (if (nart-p term)
                    (format body "<a href=\"~a\">~a</a><br>" (browser-term-url term)
                            (browser-escape (let ((*print-pretty* nil))
                                              (prin1-to-string (nart-el-formula term)))))
                    (format body "~a<br>" (browser-term-html term))))))
          (write-string "</p>" body))
        (write-string "<p class=mt>None.</p>" body))
    (write-string "<h2>Assertions</h2>" body)
    (if *browser-history-assertions*
        (progn
          (write-string "<ul>" body)
          (dolist (id *browser-history-assertions*)
            (let ((assertion (find-assertion-by-id id)))
              (when assertion
                (format body "<li>~a</li>" (browser-support-html assertion)))))
          (write-string "</ul>" body))
        (write-string "<p class=mt>None.</p>" body))
    (write-string "<h2>Sentences asked</h2>" body)
    (if *browser-history-sentences*
        (progn
          (write-string "<ul>" body)
          (dolist (item *browser-history-sentences*)
            (format body "<li><a class=cycl href=\"/query?s=~a&amp;mt=~a\">~a</a>~@[ <span class=mt>in ~a</span>~]</li>"
                    (browser-url-encode (car item)) (browser-url-encode (cdr item))
                    (browser-escape (car item))
                    (and (plusp (length (cdr item))) (browser-escape (cdr item)))))
          (write-string "</ul>" body))
        (write-string "<p class=mt>None.</p>" body))
    (format body "<form method=post action=\"/history\"><input type=hidden name=token value=\"~a\">~
                  <input type=submit value=\"Clear history\"></form>"
            *browser-token*)
    (browser-page "History" (get-output-stream-string body))))

(defparameter *browser-overlap-limit* 100000
  "The most assertions of the least-used term the overlap tool goes through.")

;;; A form with a sentence and a microtheory, shared by the tools below

(defun browser-sentence-form (action sentence-text mt-text button)
  (format nil "<form action=\"~a\"><p><label>Sentence<br>~
               <textarea name=s rows=4 class=cycl>~a</textarea></label></p>~
               <p><label>Microtheory <input type=text name=mt size=30 value=\"~a\"></label> ~
               <input type=submit value=\"~a\"></p></form>"
          action (browser-escape (or sentence-text "")) (browser-escape (or mt-text "")) button))

;;; Find assertion

(defun browser-sentence-terms (object)
  "The constants and function terms of the KB that OBJECT mentions."
  (let ((terms nil))
    (labels ((walk (x)
               (cond ((constant-p x) (pushnew x terms))
                     ((nart-p x) (pushnew x terms))
                     ((consp x)
                      (let ((nart (and (fort-p (car x)) (ignore-errors (find-nart x)))))
                        (when nart (pushnew nart terms)))
                      (walk (car x))
                      (walk (cdr x))))))
      (walk object))
    terms))

(defun browser-find-assertions (sentence mt)
  "The assertions whose sentence is SENTENCE, in MT or (MT NIL) in any microtheory.
The ported lookup first; then, by the index of the sentence's least-used
term, every assertion that reads the same."
  (let ((found (and mt
                    (let ((result (ignore-errors (find-assertions-cycl sentence mt))))
                      (remove-if-not #'assertion-p (if (listp result) result (list result)))))))
    (unless found
      (let* ((terms (sort (browser-sentence-terms sentence) #'<
                          :key (lambda (term) (or (ignore-errors (num-index term)) 0))))
             (least (first terms)))
        (when (and least (<= (or (ignore-errors (num-index least)) 0) *browser-overlap-limit*))
          (dolist (assertion (ignore-errors (all-term-assertions least)))
            (when (and (assertion-p assertion)
                       (or (null mt) (equal mt (assertion-mt assertion)))
                       (equal sentence (ignore-errors (assertion-el-formula assertion))))
              (pushnew assertion found))))))
    found))

(defun browser-find-page (parameters)
  (let* ((text (browser-parameter "s" parameters))
         (mt-text (browser-parameter "mt" parameters))
         (body (make-string-output-stream)))
    (format body "<h1>Find assertion</h1>~a~
                  <p class=mt>The assertions that say exactly this sentence. With no ~
                  microtheory, in any of them.</p>"
            (browser-sentence-form "/find" text mt-text "Find"))
    (when (and text (plusp (length (string-trim " " text))))
      (let* ((sentence (browser-read-cycl text))
             (mt (and mt-text (plusp (length (string-trim " " mt-text))) (browser-read-mt mt-text)))
             (found (browser-find-assertions sentence mt)))
        (format body "<h2>~:d assertion~:p</h2>" (length found))
        (if found
            (progn
              (write-string "<ul>" body)
              (dolist (assertion found)
                (format body "<li>~a</li>" (browser-support-html assertion)))
              (write-string "</ul>" body))
            (format body "<p>It is not asserted~:[~; there~]. <a href=\"/query?s=~a&amp;mt=~a\">Ask it as a query</a>, ~
                          which also finds what follows from other assertions.</p>"
                    mt (browser-url-encode text)
                    (browser-url-encode (if mt mt-text "EverythingPSC"))))))
    (browser-page "Find assertion" (get-output-stream-string body))))

;;; WFF check

(defun browser-wff-page (parameters)
  (let* ((text (browser-parameter "s" parameters))
         (mt-text (browser-parameter "mt" parameters))
         (body (make-string-output-stream)))
    (format body "<h1>Well-formedness check</h1>~a~
                  <p class=mt>Says whether the sentence could be asserted in the microtheory ~
                  (BaseKB when none is given), and if not, why. Nothing is asserted.</p>"
            (browser-sentence-form "/wff" text mt-text "Check"))
    (when (and text (plusp (length (string-trim " " text))))
      (let* ((sentence (browser-read-cycl text))
             (mt (if (and mt-text (plusp (length (string-trim " " mt-text))))
                     (browser-read-mt mt-text)
                     #$BaseKB))
             (wff? (ignore-errors (el-wff? sentence mt))))
        (format body "<h2>Result</h2><p class=cycl>~a</p><p class=mt>in ~a</p>"
                (browser-term-html sentence) (browser-term-html mt))
        (if wff?
            (write-string "<p class=ok>Well formed.</p>" body)
            (progn
              (write-string "<p class=err>Not well formed.</p>" body)
              (write-string (or (ignore-errors (browser-refusal-html sentence mt)) "") body)))))
    (browser-page "WFF check" (get-output-stream-string body))))

;;; Index overlap: the assertions that mention every one of several terms

(defun browser-mentions? (term object)
  "Whether TERM is OBJECT or is somewhere in it; a function term is looked into."
  (cond ((eq term object) t)
        ((consp object)
         (or (browser-mentions? term (car object))
             (browser-mentions? term (cdr object))))
        ((nart-p object)
         (browser-mentions? term (ignore-errors (nart-hl-formula object))))
        (t nil)))


(defun browser-overlap-terms (text)
  "The terms named in TEXT: constant names with or without #$, and (...) function terms."
  (let ((terms nil)
        (text (string-trim '(#\Space #\Newline #\Return #\Tab) text)))
    (loop while (plusp (length text))
          do (if (char= (char text 0) #\()
                 (let ((*read-eval* nil))
                   (multiple-value-bind (form end)
                       (handler-case (let ((*package* (find-package :clyc)))
                                       (read-from-string text))
                         (error () (error 'browser-bad-request
                                          :text "A function term in the list could not be read.")))
                     (let ((term (browser-read-cycl (subseq text 0 end))))
                       (declare (ignorable form))
                       (push (or (and (consp term) (ignore-errors (find-nart term))) term) terms))
                     (setf text (string-trim '(#\Space #\Newline #\Return #\Tab #\,)
                                             (subseq text end)))))
                 (let* ((end (or (position-if (lambda (c) (member c '(#\Space #\Newline #\Return #\Tab #\,)))
                                              text)
                                 (length text)))
                        (name (subseq text 0 end))
                        (name (if (and (> (length name) 2) (string= "#$" name :end2 2)) (subseq name 2) name))
                        (constant (find-constant name)))
                   (unless constant
                     (error 'browser-not-found :text (format nil "There is no constant named ~a." name)))
                   (push constant terms)
                   (setf text (string-trim '(#\Space #\Newline #\Return #\Tab #\,) (subseq text end))))))
    (nreverse terms)))

(defun browser-overlap-page (parameters)
  (let* ((text (browser-parameter "t" parameters))
         (body (make-string-output-stream)))
    (format body "<h1>Index overlap</h1><form action=\"/overlap\">~
                  <p><label>Terms<br><textarea name=t rows=3 class=cycl>~a</textarea></label></p>~
                  <p><input type=submit value=Show></p></form>~
                  <p class=mt>Two or more terms, separated by spaces: the assertions that ~
                  mention all of them.</p>"
            (browser-escape (or text "")))
    (when (and text (plusp (length (string-trim " " text))))
      (let* ((terms (browser-overlap-terms text))
             (indexed (remove-if-not #'fort-p terms)))
        (cond ((< (length terms) 2)
               (write-string "<p class=err>Give at least two terms.</p>" body))
              ((/= (length indexed) (length terms))
               (write-string "<p class=err>A term in the list is not in the KB.</p>" body))
              (t
               (let* ((sorted (sort (copy-list terms) #'< :key (lambda (term) (or (ignore-errors (num-index term)) 0))))
                      (least (first sorted))
                      (others (rest sorted)))
                 (if (> (or (ignore-errors (num-index least)) 0) *browser-overlap-limit*)
                     (format body "<p class=err>Each of these terms is mentioned in more than ~:d assertions; ~
                                   add a rarer term.</p>" *browser-overlap-limit*)
                     (let ((found (remove-if-not
                                   (lambda (assertion)
                                     (let ((formula (ignore-errors (assertion-formula assertion)))
                                           (mt (assertion-mt assertion)))
                                       (every (lambda (other)
                                                (or (browser-mentions? other formula)
                                                    (browser-mentions? other mt)))
                                              others)))
                                   (remove-duplicates (ignore-errors (all-term-assertions least))))))
                       (format body "<h2>~:d assertion~:p with ~{~a~^ and ~}</h2><ul>"
                               (length found) (mapcar #'browser-term-html terms))
                       (loop for assertion in found
                             repeat *browser-page-size*
                             do (format body "<li>~a</li>" (browser-support-html assertion)))
                       (when (> (length found) *browser-page-size*)
                         (format body "<li class=mt>The first ~:d are shown.</li>" *browser-page-size*))
                       (write-string "</ul>" body))))))))
    (browser-page "Index overlap" (get-output-stream-string body))))

;;; Create a term under another one, or one like another one

(defun browser-under-predicate (term kind)
  "The predicate that puts a new term under TERM: #$isa for an instance, and
for a spec what the kind of TERM asks for."
  (if (equal kind "instance")
      #$isa
      (case (browser-hierarchy-kind term)
        (:predicate #$genlPreds)
        (:microtheory #$genlMt)
        (t #$genls))))

(defun browser-create-page (parameters)
  (let* ((term (browser-requested-term parameters))
         (kind (if (equal (browser-parameter "kind" parameters) "instance") "instance" "spec"))
         (pred (browser-under-predicate term kind)))
    (unless (constant-p term)
      (browser-refuse "A term can be created under a constant only."))
    (browser-page
     (format nil "Create ~a" kind)
     (format nil "<h1>Create ~a of <span class=cycl>~a</span></h1>~
                  <form method=post action=\"/edit\"><input type=hidden name=token value=\"~a\">~
                  <input type=hidden name=action value=createunder><input type=hidden name=kind value=~a>~
                  <input type=hidden name=from value=\"~a\">~
                  <p><label>Name of the new constant <input type=text name=name size=34></label></p>~
                  <p><label>Microtheory <input type=text name=mt size=34 value=\"UniversalVocabularyMt\"></label> ~
                  <input type=submit value=Create></p></form>~
                  <p class=mt>Creates the constant and asserts <span class=cycl>(~a NEW ~a)</span> in the microtheory. ~
                  If the KB does not accept that, the constant is not kept.</p>"
             kind (browser-term-html term) *browser-token* kind
             (browser-escape (constant-name term))
             (browser-term-html pred) (browser-term-html term)))))

(defun browser-similar-page (parameters)
  (let* ((term (browser-requested-term parameters))
         (body (make-string-output-stream))
         (shown 0))
    (unless (constant-p term)
      (browser-refuse "A similar term can be created for a constant only."))
    (format body "<h1>Create a constant similar to <span class=cycl>~a</span></h1>~
                  <form method=post action=\"/edit\"><input type=hidden name=token value=\"~a\">~
                  <input type=hidden name=action value=similar><input type=hidden name=from value=\"~a\">~
                  <p><label>Name of the new constant <input type=text name=name size=34></label> ~
                  <input type=submit value=Create></p>~
                  <p class=mt>The ticked assertions are asserted again with the new constant in place of ~
                  this one, each in its own microtheory.</p><ul style=\"list-style:none;padding-left:0\">"
            (browser-term-html term) *browser-token* (browser-escape (constant-name term)))
    (dolist (assertion (remove-duplicates (ignore-errors (all-term-assertions term))))
      (when (and (< shown *browser-page-size*)
                 (assertion-p assertion)
                 (ignore-errors (gaf-assertion? assertion))
                 (some #'asserted-argument-p (assertion-arguments assertion))
                 (not (eq #$termOfUnit (ignore-errors (gaf-predicate assertion)))))
        (incf shown)
        (format body "<li><label><input type=checkbox name=a value=~d~:[~; checked~]> <span class=cycl>~a</span> ~
                      <span class=mt>in ~a</span></label></li>"
                (assertion-id assertion)
                ;; what says what kind of thing it is, is ticked to begin with
                (member (ignore-errors (gaf-predicate assertion)) (list #$isa #$genls #$genlPreds #$genlMt))
                (browser-term-html (ignore-errors (assertion-el-formula assertion)))
                (browser-term-html (assertion-mt assertion)))))
    (write-string "</ul></form>" body)
    (browser-page "Create similar" (get-output-stream-string body))))

(defun browser-do-create-from (action name parameters)
  "The actions createunder and similar of BROWSER-DO-EDIT (which holds the lock)."
  (let* ((from-name (browser-parameter "from" parameters))
         (from (or (and from-name (find-constant from-name))
                   (browser-refuse "There is no constant named ~a." from-name))))
    (unless (and name (valid-constant-name-p name)) (browser-refuse "Not a valid constant name."))
    (when (find-constant name) (browser-refuse "~a exists already." name))
    (cond ((equal action "createunder")
           (let* ((kind (browser-parameter "kind" parameters))
                  (pred (browser-under-predicate from kind))
                  (mt (browser-read-mt (or (browser-parameter "mt" parameters) "UniversalVocabularyMt")))
                  (constant (cyc-create-new-ephemeral name))
                  (sentence (list pred constant from)))
             (if (cyc-assert sentence mt)
                 (format nil "<p class=ok>Created <span class=cycl>~a</span> and asserted ~a in ~a.</p>"
                         (browser-term-html constant) (browser-cycl sentence) (browser-cycl mt))
                 (let ((why (browser-refusal-html sentence mt)))
                   (cyc-kill constant)
                   (format nil "<p class=err>The KB did not accept <span class=cycl>(~a ~a ~a)</span> in ~a; ~a was not created.</p>~a"
                           (browser-term-html pred) (browser-escape name) (browser-term-html from)
                           (browser-cycl mt) (browser-escape name) why)))))
          (t
           (let* ((ids (loop for (key . value) in parameters
                             when (equal key "a") collect (browser-integer value)))
                  (constant (cyc-create-new-ephemeral name))
                  (done 0)
                  (refused nil))
             (dolist (id ids)
               (let ((assertion (find-assertion-by-id id)))
                 (when (and assertion (browser-mentions? from (ignore-errors (assertion-el-formula assertion))))
                   (let ((sentence (subst constant from (copy-tree (assertion-el-formula assertion))))
                         (mt (assertion-mt assertion)))
                     (if (ignore-errors
                          (cyc-assert sentence mt (list :strength (assertion-strength assertion)
                                                        :direction (assertion-direction assertion))))
                         (incf done)
                         (push sentence refused))))))
             (format nil "<p class=ok>Created <span class=cycl>~a</span> with ~:d assertion~:p like those of ~a.</p>~
                          ~@[<p class=err>Not accepted:</p><ul>~{<li class=cycl>~a</li>~}</ul>~]"
                     (browser-term-html constant) done (browser-term-html from)
                     (mapcar #'browser-term-html (reverse refused))))))))

;;; The hierarchy browser: what is above and below a term by any binary
;;; predicate, from the asserted facts, to a chosen height and depth (Cyc's
;;; browser: cg?hb-start). The page /hier of kb-browser.lisp is the quick
;;; view by #$genls, #$genlPreds or #$genlMt, worked out by the taxonomy.

(defparameter *browser-hb-levels* 4 "Height and depth when none is given.")
(defparameter *browser-hb-inferiors* 200 "The most terms listed below, when no number is given.")

(defun browser-hb-neighbours (term pred index seen-mts up?)
  "The terms one step above TERM (UP?) or below it by PRED, each with the
microtheories of the assertions that say so: ((other mt ...) ...). INDEX is
the argument place of the higher term."
  (let* ((term-argnum (if up? (- 3 index) index))
         (other-argnum (- 3 term-argnum))
         (result nil))
    (dolist (assertion (ignore-errors (gather-gaf-arg-index term term-argnum pred)))
      (when (and (assertion-p assertion)
                 (or (null seen-mts) (gethash (assertion-mt assertion) seen-mts)))
        (let* ((other (ignore-errors (gaf-arg assertion other-argnum)))
               (entry (assoc other result :test #'equal)))
          (when (and other (not (equal other term)))
            (if entry
                (pushnew (assertion-mt assertion) (cdr entry) :test #'equal)
                (push (list other (assertion-mt assertion)) result))))))
    (sort result #'string-lessp
          :key (lambda (entry) (let ((*print-pretty* nil)) (princ-to-string (first entry)))))))

(defun browser-hb-level (text default)
  (cond ((or (null text) (string= text "")) default)
        ((string-equal text "NONE") 0)
        ((string-equal text "ALL") 30)
        (t (min 30 (browser-integer text)))))

(defun browser-hb-write (term pred index seen-mts up? levels options counter out)
  "A nested list of what is above (UP?) or below TERM. COUNTER is a cons whose car counts down the terms that may still be written."
  (let ((neighbours (and (fort-p term) (plusp levels)
                         (browser-hb-neighbours term pred index seen-mts up?))))
    (when neighbours
      (write-string "<ul>" out)
      (dolist (entry neighbours)
        (when (<= (car counter) 0)
          (write-string "<li class=mt>... and more</li>" out)
          (return))
        (decf (car counter))
        (let ((other (first entry)))
          (format out "<li><span class=cycl>~a</span>" (browser-term-html other))
          (when (getf options :mts)
            (format out " <span class=mt>[~{~a~^, ~}]</span>" (mapcar #'browser-term-html (rest entry))))
          (when (and (getf options :comments) (fort-p other))
            (let ((comment (first (ignore-errors (pred-values other #$comment 1 2)))))
              (when (stringp comment)
                (format out "<br><span class=mt>~a</span>"
                        (browser-escape (if (> (length comment) 200)
                                            (concatenate 'string (subseq comment 0 200) "...")
                                            comment))))))
          (browser-hb-write other pred index seen-mts up? (1- levels) options counter out)
          (write-string "</li>" out)))
      (write-string "</ul>" out))))

(defun browser-hb-page (parameters)
  (let* ((term (and (or (browser-parameter "c" parameters) (browser-parameter "n" parameters))
                    (plusp (length (or (browser-parameter "c" parameters)
                                       (browser-parameter "n" parameters))))
                    (browser-requested-term parameters)))
         (pred-name (browser-parameter "pred" parameters))
         (pred (if (and pred-name (plusp (length pred-name)))
                   (or (find-constant (if (and (> (length pred-name) 2) (string= "#$" pred-name :end2 2))
                                          (subseq pred-name 2)
                                          pred-name))
                       (error 'browser-not-found
                              :text (format nil "There is no constant named ~a." pred-name)))
                   (case (and term (browser-hierarchy-kind term))
                     (:predicate #$genlPreds)
                     (:mt #$genlMt)
                     (t #$genls))))
         (index (if (equal (browser-parameter "index" parameters) "1") 1 2))
         (mt-name (browser-parameter "mt" parameters))
         (seen-mts (and mt-name (plusp (length mt-name)) (not (string-equal mt-name "ALL"))
                        (browser-seen-mts parameters)))
         (height (browser-hb-level (browser-parameter "height" parameters) *browser-hb-levels*))
         (depth (browser-hb-level (browser-parameter "depth" parameters) *browser-hb-levels*))
         (inferior (let ((text (browser-parameter "inferior" parameters)))
                     (if (and text (plusp (length text))) (min 5000 (browser-integer text)) *browser-hb-inferiors*)))
         (first-time? (null (browser-parameter "height" parameters)))
         (options (list :mts (or first-time? (browser-parameter "mts" parameters))
                        :comments (browser-parameter "comments" parameters)))
         (body (make-string-output-stream)))
    (unless (and (fort-p pred) (eql 2 (ignore-errors (arity pred))))
      (browser-refuse "The hierarchy browser needs a binary predicate."))
    (flet ((levels (name chosen)
             (with-output-to-string (out)
               (format out "<select name=~a>" name)
               (dolist (value '("NONE" "1" "2" "3" "4" "5" "6" "7" "8" "9" "ALL"))
                 (format out "<option~:[~; selected~]>~a</option>"
                         (eql chosen (browser-hb-level value 0)) value))
               (write-string "</select>" out))))
      (format body "<h1>Hierarchy browser</h1><form action=\"/hb\">~
                    <p><label>Term <input type=text name=c size=30 value=\"~a\"></label> ~
                    <label>Binary predicate <input type=text name=pred size=22 value=\"~a\"></label> ~
                    <label>The higher term is argument <select name=index>~
                    <option~:[~; selected~]>1</option><option~:[~; selected~]>2</option></select></label></p>~
                    <p><label>Microtheory <input type=text name=mt size=28 value=\"~a\"></label> ~
                    <span class=mt>with what it sees; empty for all</span></p>~
                    <p><label>Height ~a</label> <label>Depth ~a</label> ~
                    <label>At most <input type=text name=inferior size=5 value=\"~d\"> terms below</label> ~
                    <label><input type=checkbox name=mts value=1~:[~; checked~]> microtheories</label> ~
                    <label><input type=checkbox name=comments value=1~:[~; checked~]> comments</label> ~
                    <input type=submit value=\"Display hierarchy\"></p></form>"
              (browser-escape (cond ((null term) "")
                                    ((constant-p term) (constant-name term))
                                    (t "")))
              (browser-escape (constant-name pred))
              (= index 1) (= index 2)
              (browser-escape (or mt-name ""))
              (levels "height" height) (levels "depth" depth) inferior
              (getf options :mts) (getf options :comments)))
    (when (and term (nart-p term))
      ;; a function term keeps its number in the form's next request
      (format body "<p class=mt>Showing the function term <span class=cycl>~a</span> ~
                    (<a href=\"/hb?n=~d&amp;pred=~a&amp;index=~d\">link</a>).</p>"
              (browser-term-html term) (nart-id term)
              (browser-url-encode (constant-name pred)) index))
    (when term
      (format body "<h2>Above <span class=cycl>~a</span> <span class=n>by ~a, the nearest first</span></h2>"
              (browser-term-html term) (browser-term-html pred))
      (let ((text (with-output-to-string (out)
                    (browser-hb-write term pred index seen-mts t height options (list 2000) out))))
        (write-string (if (string= text "") "<p class=mt>Nothing.</p>" text) body))
      (format body "<h2>Below it</h2>")
      (let ((text (with-output-to-string (out)
                    (browser-hb-write term pred index seen-mts nil depth options (list inferior) out))))
        (write-string (if (string= text "") "<p class=mt>Nothing.</p>" text) body)))
    (browser-page "Hierarchy browser" (get-output-stream-string body))))

;;; The inferred index: what a term has from what is above it. Cyc's browser
;;; lists, "via" each collection above a collection, that collection's facts
;;; of the predicates that pass down #$genls (#$disjointWith,
;;; #$requiredArg1Pred, #$relationAllExistsMax ...). Which predicates pass
;;; down, and by which argument, the KB says itself:
;;; (#$transitiveViaArgInverse PRED #$genls N).

(defvar *browser-inherit-tables* nil "((hierarchy-pred assertion-count . table) ...)")

(defun browser-inherit-table (hierarchy-pred)
  "A table of (PRED . ARGNUM) for the predicates whose facts pass down HIERARCHY-PRED in that argument."
  (let ((entry (assoc hierarchy-pred *browser-inherit-tables*)))
    (unless (and entry (= (second entry) (assertion-count)))
      (let ((table (make-hash-table :test #'equal)))
        (dolist (assertion (ignore-errors (gather-gaf-arg-index hierarchy-pred 2 #$transitiveViaArgInverse)))
          (let ((pred (ignore-errors (gaf-arg1 assertion)))
                (argnum (ignore-errors (gaf-arg3 assertion))))
            (when (and (fort-p pred) (integerp argnum))
              (setf (gethash (cons pred argnum) table) t))))
        (setf *browser-inherit-tables*
              (cons (list* hierarchy-pred (assertion-count) table)
                    (remove hierarchy-pred *browser-inherit-tables* :key #'first)))
        (setf entry (first *browser-inherit-tables*))))
    (cddr entry)))

(defun browser-inherited-groups (term)
  "((super (pred argnum count) ...) ...) for what TERM has from what is above it, and the hierarchy predicate."
  (let* ((kind (browser-hierarchy-kind term))
         (hierarchy-pred (case kind (:predicate #$genlPreds) (:mt #$genlMt) (:collection #$genls)))
         (supers (and kind
                      (remove term
                              (remove-if-not #'fort-p
                                             (ignore-errors
                                              (ecase kind
                                                (:collection (all-genls term))
                                                (:predicate (all-genl-predicates term))
                                                (:mt (all-genl-mts term))))))))
         (table (and hierarchy-pred (browser-inherit-table hierarchy-pred)))
         (groups nil))
    (dolist (super supers)
      (let ((rows nil))
        (dolist (argnum (sort (copy-list (ignore-errors (key-gaf-arg-index super))) #'<))
          (dolist (pred (ignore-errors (key-gaf-arg-index super argnum)))
            ;; not the link of the hierarchy itself, which the hierarchy pages show
            (when (and (not (eq pred hierarchy-pred))
                       (gethash (cons pred argnum) table))
              (push (list pred argnum (or (ignore-errors (num-gaf-arg-index super argnum pred)) 0)) rows))))
        (when rows
          (push (cons super (nreverse rows)) groups))))
    (values (nreverse groups) hierarchy-pred)))

(defun browser-inherited-page (parameters)
  (let* ((term (browser-requested-term parameters))
         (body (make-string-output-stream)))
    (multiple-value-bind (groups hierarchy-pred) (browser-inherited-groups term)
      (format body "<h1>What <span class=cycl>~a</span> has from what is above it</h1>~
                    <p><a href=\"~a\">The term's page</a></p>"
              (browser-term-html term) (browser-term-url term))
      (cond ((null hierarchy-pred)
             (write-string "<p>This term is no collection, predicate or microtheory.</p>" body))
            ((null groups)
             (write-string "<p>Nothing.</p>" body))
            (t
             (format body "<p class=mt>The facts about what is above it by ~a that hold for it too, ~
                           because their predicate passes down that link ~
                           (<span class=cycl>#$transitiveViaArgInverse</span>). ~:d assertion~:p.</p>"
                     (browser-term-html hierarchy-pred)
                     (loop for group in groups sum (loop for row in (rest group) sum (third row))))
             (dolist (group groups)
               (let ((super (first group)))
                 (format body "<h2>via <span class=cycl>~a</span> <span class=n>~:d</span></h2>"
                         (browser-term-html super)
                         (loop for row in (rest group) sum (third row)))
                 (dolist (row (rest group))
                   (destructuring-bind (pred argnum count) row
                     (format body "<h3 class=cycl>~a <span class=n>~:[argument ~d, ~;~*~]~:d</span></h3><ul>"
                             (browser-term-html pred) (= argnum 1) argnum count)
                     (loop for assertion in (ignore-errors (gather-gaf-arg-index super argnum pred))
                           repeat *browser-inline-count*
                           do (write-string (browser-gaf-html assertion) body))
                     (when (> count *browser-inline-count*)
                       (format body "<li><a href=\"/gafs?~a&amp;arg=~d&amp;pred=~a\">all ~:d</a></li>"
                               (browser-term-parameters super) argnum
                               (browser-url-encode (if (constant-p pred) (constant-name pred) ""))
                               count))
                     (write-string "</ul>" body))))))))
    (browser-page "Inherited" (get-output-stream-string body))))

;;; More parameters for the query page, after the "Inference Parameters" of
;;; Cyc's query tool. Each is left to the engine's default unless chosen.
;;; Not offered: evaluation of SubL performatives (Clyc has none, on purpose).

(defparameter *browser-query-parameters*
  ;; (form-name label kind property . choices)
  '(("time" "Time cutoff, seconds" :integer :max-time)
    ("pdepth" "Proof depth at most" :integer :max-proof-depth)
    ("problems" "Problems at most" :integer :max-problem-count)
    ("prod" "Productivity limit" :integer :productivity-limit)
    ("mode" "Inference engine mode" :choice :inference-mode :minimal :shallow :extended :maximal)
    ("tcm" "Transitive closure mode" :choice :transitive-closure-mode :none :focused :all)
    ("uniq" "Answers differ by" :choice :result-uniqueness :bindings :proof)
    ("lang" "Answer language" :choice :answer-language :el :hl)
    ("newterms" "Introduce new terms" :boolean :new-terms-allowed?)
    ("hlpred" "HL predicate transformation" :boolean :allow-hl-predicate-transformation?)
    ("unbound" "Unbound predicate rule backchaining" :boolean :allow-unbound-predicate-transformation?)
    ("evalpred" "Evaluatable predicate transformation" :boolean :allow-evaluatable-predicate-transformation?)
    ("nbf" "Negation by failure" :boolean :negation-by-failure?)
    ("cmin" "Completeness meta-knowledge" :boolean :completeness-minimization-allowed?)
    ("abn" "Abnormality checking" :boolean :allow-abnormality-checking?)
    ("indet" "Bindings to indeterminates" :boolean :allow-indeterminate-results?)))

(defun browser-query-extra-properties (parameters)
  "The query properties chosen in the extra parameters of the query form."
  (let ((properties nil))
    (dolist (entry *browser-query-parameters*)
      (destructuring-bind (name label kind property &rest choices) entry
        (declare (ignore label))
        (let ((text (browser-parameter name parameters)))
          (when (and text (plusp (length text)))
            (ecase kind
              (:integer
               (let ((number (browser-integer text)))
                 (when (eq property :max-time)
                   (setf number (min number *browser-query-seconds*)))
                 (setf properties (list* property number properties))))
              (:choice
               (let ((choice (find text choices :test #'string-equal :key #'symbol-name)))
                 (unless choice (browser-refuse "~a is not a choice for ~a." text name))
                 (setf properties (list* property choice properties))))
              (:boolean
               (cond ((string-equal text "yes") (setf properties (list* property t properties)))
                     ((string-equal text "no") (setf properties (list* property nil properties)))
                     (t (browser-refuse "~a takes yes or no." name)))))))))
    properties))

(defun browser-query-extra-form (parameters)
  "The form fields for the extra parameters, folded away unless one is set."
  (with-output-to-string (out)
    (format out "<details~:[~; open~]><summary>Inference parameters</summary><p>"
            (some (lambda (entry)
                    (let ((text (browser-parameter (first entry) parameters)))
                      (and text (plusp (length text)))))
                  *browser-query-parameters*))
    (dolist (entry *browser-query-parameters*)
      (destructuring-bind (name label kind property &rest choices) entry
        (declare (ignore property))
        (let ((text (or (browser-parameter name parameters) "")))
          (ecase kind
            (:integer
             (format out "<label>~a <input type=text name=~a size=7 value=\"~a\"></label><br>"
                     label name (browser-escape text)))
            (:choice
             (format out "<label>~a <select name=~a><option value=\"\">default</option>~
                          ~{<option~:[~; selected~]>~(~a~)</option>~}</select></label><br>"
                     label name
                     (loop for choice in choices
                           collect (string-equal text (symbol-name choice))
                           collect choice)))
            (:boolean
             (format out "<label>~a <select name=~a><option value=\"\">default</option>~
                          <option~:[~; selected~]>yes</option><option~:[~; selected~]>no</option></select></label><br>"
                     label name (string-equal text "yes") (string-equal text "no")))))))
    (write-string "</p></details>" out)))

;;; Assertion history: the assertions that mention a term, the latest first
;;; (Cyc's browser: cb-assertion-chronology), and the assertions of one day
;;; (its "Display by Date").

(defun browser-date-text (date &optional second)
  "DATE (20100721) and SECOND (115219) as 2010-07-21 11:52:19."
  (if (and (integerp date) (<= 10000101 date 99991231))
      (format nil "~d-~2,'0d-~2,'0d~@[ ~a~]"
              (floor date 10000) (mod (floor date 100) 100) (mod date 100)
              (and (integerp second) (<= 0 second 235959)
                   (format nil "~2,'0d:~2,'0d:~2,'0d"
                           (floor second 10000) (mod (floor second 100) 100) (mod second 100))))
      nil))

(defun browser-dated-assertion-html (assertion)
  (format nil "<li><span class=mt>~a</span> ~a~@[ <span class=mt>by ~a</span>~]</li>"
          (or (browser-date-text (ignore-errors (asserted-when assertion))
                                 (ignore-errors (asserted-second assertion)))
              "no date")
          (browser-support-html assertion)
          (let ((who (ignore-errors (asserted-by assertion))))
            (and who (browser-term-html who)))))

(defun browser-chronology-page (parameters)
  (let* ((term (browser-requested-term parameters))
         (start (browser-integer (or (browser-parameter "start" parameters) "0")))
         (body (make-string-output-stream)))
    (format body "<h1>Assertion history of <span class=cycl>~a</span></h1><p><a href=\"~a\">The term's page</a></p>"
            (browser-term-html term) (browser-term-url term))
    (if (> (or (ignore-errors (num-index term)) 0) *browser-overlap-limit*)
        (format body "<p class=err>This term is mentioned in more than ~:d assertions.</p>" *browser-overlap-limit*)
        (let* ((assertions (remove-if-not #'assertion-p
                                          (remove-duplicates (ignore-errors (all-term-assertions term)))))
               (dated (sort (remove-if-not (lambda (assertion) (integerp (ignore-errors (asserted-when assertion))))
                                           assertions)
                            #'>
                            :key (lambda (assertion)
                                   (+ (* 1000000 (asserted-when assertion))
                                      (let ((second (ignore-errors (asserted-second assertion))))
                                        (if (integerp second) second 0))))))
               (undated (- (length assertions) (length dated))))
          (format body "<p class=mt>~:d assertion~:p with a date, the latest first~[~:;; ~:*~:d without one~].</p><ul>"
                  (length dated) undated)
          (loop for assertion in (nthcdr start dated)
                repeat *browser-page-size*
                do (write-string (browser-dated-assertion-html assertion) body))
          (write-string "</ul>" body)
          (when (> (length dated) (+ start *browser-page-size*))
            (format body "<p><a href=\"/chronology?~a&amp;start=~d\">next ~d</a></p>"
                    (browser-term-parameters term) (+ start *browser-page-size*) *browser-page-size*))))
    (browser-page "Assertion history" (get-output-stream-string body))))

(defun browser-when-date (text what)
  "The date TEXT writes (2010-07-21 or 20100721) as the number 20100721."
  (let ((digits (remove #\- (string-trim " " text))))
    (unless (and (= 8 (length digits)) (every #'digit-char-p digits))
      (browser-refuse "~a is written like 2010-07-21." what))
    (parse-integer digits)))

(defun browser-when-page (parameters)
  "Constants or assertions by the date they were made (Cyc's Display by Date)."
  (let* ((date (browser-parameter "date" parameters))
         (from-text (string-trim " " (or (browser-parameter "from" parameters) date "")))
         (to-text (string-trim " " (or (browser-parameter "to" parameters) date "")))
         (constants? (equal (browser-parameter "kind" parameters) "constants"))
         (by-name (string-trim " " (or (browser-parameter "by" parameters) "")))
         (start (browser-integer (or (browser-parameter "start" parameters) "0")))
         (body (make-string-output-stream)))
    (format body "<h1>Display by date</h1><form action=\"/when\">~
                  <p><label><input type=radio name=kind value=assertions~:[ checked~;~]> assertions</label> ~
                  <label><input type=radio name=kind value=constants~:[~; checked~]> constants</label></p>~
                  <p><label>From <input type=text name=from size=12 value=\"~a\" placeholder=\"2010-07-21\"></label> ~
                  <label>to <input type=text name=to size=12 value=\"~a\"></label> ~
                  <label>by cyclist <input type=text name=by size=28 value=\"~a\"></label> ~
                  <input type=submit value=Show></p></form>~
                  <p class=mt>What was made between the two days, both included; the second day may be left empty ~
                  for one day only. For assertions this goes through all of them and takes a few seconds.</p>"
            constants? constants?
            (browser-escape from-text) (browser-escape to-text) (browser-escape by-name))
    (when (plusp (length from-text))
      (let* ((from (browser-when-date from-text "The first day"))
             (to (if (plusp (length to-text)) (browser-when-date to-text "The last day") from))
             (by (and (plusp (length by-name))
                      (or (find-constant (if (and (> (length by-name) 2) (string= "#$" by-name :end2 2))
                                             (subseq by-name 2)
                                             by-name))
                          (error 'browser-not-found
                                 :text (format nil "There is no constant named ~a." by-name)))))
             (query (format nil "kind=~:[assertions~;constants~]&amp;from=~d&amp;to=~d~@[&amp;by=~a~]"
                            constants? from to (and by (browser-url-encode (constant-name by))))))
        (when (< to from) (browser-refuse "The last day is before the first."))
        (if constants?
            (let ((found nil))
              (do-constants (constant nil)
                (let ((made (ignore-errors (creation-time constant))))
                  (when (and (integerp made) (<= from made to)
                             (or (null by) (eq by (ignore-errors (creator constant)))))
                    (push (cons made constant) found))))
              (setf found (sort found #'< :key #'car))
              (format body "<h2>~:d constant~:p</h2><ul>" (length found))
              (loop for (made . constant) in (nthcdr start found)
                    repeat *browser-page-size*
                    do (format body "<li><span class=mt>~a</span> <span class=cycl>~a</span>~@[ <span class=mt>by ~a</span>~]</li>"
                               (browser-date-text made) (browser-term-html constant)
                               (let ((who (ignore-errors (creator constant))))
                                 (and who (browser-term-html who)))))
              (write-string "</ul>" body)
              (when (> (length found) (+ start *browser-page-size*))
                (format body "<p><a href=\"/when?~a&amp;start=~d\">next ~d</a></p>"
                        query (+ start *browser-page-size*) *browser-page-size*)))
            (let ((found nil))
              (do-assertions (assertion nil)
                (let ((made (ignore-errors (asserted-when assertion))))
                  (when (and (integerp made) (<= from made to)
                             (or (null by) (eq by (ignore-errors (asserted-by assertion)))))
                    (push assertion found))))
              (setf found (sort found #'<
                                :key (lambda (assertion)
                                       (+ (* 1000000 (asserted-when assertion))
                                          (let ((second (ignore-errors (asserted-second assertion))))
                                            (if (integerp second) second 0))))))
              (format body "<h2>~:d assertion~:p ~:[from ~a to ~a~;on ~a~]</h2><ul>"
                      (length found) (= from to) (browser-date-text from) (browser-date-text to))
              (loop for assertion in (nthcdr start found)
                    repeat *browser-page-size*
                    do (write-string (browser-dated-assertion-html assertion) body))
              (write-string "</ul>" body)
              (when (> (length found) (+ start *browser-page-size*))
                (format body "<p><a href=\"/when?~a&amp;start=~d\">next ~d</a></p>"
                        query (+ start *browser-page-size*) *browser-page-size*))))))
    (browser-page "Display by date" (get-output-stream-string body))))

;;; Compose KE Text: a batch of changes written as text (ke-text.lisp)

(defun browser-compose-page (http-method parameters)
  (let* ((text (or (browser-parameter "text" parameters) ""))
         (create? (and (browser-parameter "create" parameters) t))
         (check? (and (browser-parameter "check" parameters) t))
         (body (make-string-output-stream)))
    (format body "<h1>Compose KE text</h1><form method=post action=\"/compose\">~
                  <input type=hidden name=token value=\"~a\">~
                  <p><textarea name=text rows=14 class=cycl>~a</textarea></p>~
                  <p><label><input type=checkbox name=create value=1~:[~; checked~]> make constants of the names that are not known</label> ~
                  <label><input type=checkbox name=check value=1~:[~; checked~]> say which assertions are in the KB already</label> ~
                  <input type=submit value=Eval></p></form>~
                  <p class=mt>One expression to a period: <span class=cycl>Constant: Rex. In Mt: BaseKB. isa: Dog. ~
                  comment: &quot;A dog.&quot;. F: (likesAsFriend Rex Rex).</span> Reserved words: Constant, In Mt, ~
                  Default Mt, Truth Value (TV), Direction (D), F, Enter, Delete, Rename, Kill; any other word before the ~
                  colon is a predicate about the current constant. Names need no #$; a semicolon starts a comment.</p>"
            *browser-token* (browser-escape text) create? check?)
    (when (string= http-method "POST")
      (unless (equal (browser-parameter "token" parameters) *browser-token*)
        (error "The form's token is missing or wrong; reload the page and try again."))
      (let ((results (handler-case
                         (with-api-request-lock
                           (ke-text-eval text :create-constants? create? :check-existing? check?))
                       (ke-text-error (e)
                         (list (list :fault (princ-to-string e)))))))
        (cond ((null results)
               (write-string "<p class=mt>The text asks for nothing.</p>" body))
              ((eq :fault (first (first results)))
               (format body "<p class=err>Nothing was done: ~a</p>" (browser-escape (second (first results)))))
              ((eq :unknown (first (first results)))
               (format body "<p class=err>Nothing was done. These names are no constants: <span class=cycl>~{~a~^, ~}</span>. ~
                             Tick the first box to have them made, or correct them.</p>"
                       (mapcar #'browser-escape (second (first results)))))
              (t
               (format body "<h2>~:d done, ~:d not</h2><table><tr><th>Expression</th><th>Result</th></tr>"
                       (count :done results :key #'first)
                       (count-if-not (lambda (status) (eq status :done)) results :key #'first))
               (dolist (result results)
                 (destructuring-bind (status source message) result
                   (format body "<tr><td class=cycl>~a</td><td class=~a>~a</td></tr>"
                           (browser-escape source)
                           (if (eq status :done) "ok" "err")
                           (browser-escape message))))
               (write-string "</table>" body)))))
    (browser-page "Compose KE text" (get-output-stream-string body))))

;;; Applicable relations: the relations a term could be an argument of, by
;;; argument place (Cyc's browser: cb-applicable-relations). A relation is
;;; listed for a place when the term is an instance of a collection the
;;; relation asks of that place.

(defparameter *browser-applicable-count* 300 "The most relations listed for one argument place.")

(defun browser-applicable-relations (term)
  "((argnum (relation . collection) ...) ...), the more specific collections first."
  (let* ((collections (remove-if-not #'fort-p (ignore-errors (all-isa term))))
         (depth (make-hash-table :test #'eq))
         (places nil))
    (dolist (collection collections)
      (setf (gethash collection depth) (length (ignore-errors (all-genls collection)))))
    (loop for argnum from 1 to 5
          for arg-pred in (list #$arg1Isa #$arg2Isa #$arg3Isa #$arg4Isa #$arg5Isa)
          do (let ((found (make-hash-table :test #'eq)))
               (dolist (collection collections)
                 (dolist (assertion (ignore-errors (gather-gaf-arg-index collection 2 arg-pred)))
                   (let ((relation (ignore-errors (gaf-arg1 assertion))))
                     (when (and (fort-p relation)
                                (> (gethash collection depth 0)
                                   (gethash (gethash relation found) depth -1)))
                       (setf (gethash relation found) collection))))
                 (dolist (assertion (ignore-errors (gather-gaf-arg-index collection 3 #$argIsa)))
                   (let ((relation (ignore-errors (gaf-arg1 assertion))))
                     (when (and (fort-p relation)
                                (eql argnum (ignore-errors (gaf-arg2 assertion)))
                                (> (gethash collection depth 0)
                                   (gethash (gethash relation found) depth -1)))
                       (setf (gethash relation found) collection)))))
               (when (plusp (hash-table-count found))
                 (let ((rows nil))
                   (maphash (lambda (relation collection) (push (cons relation collection) rows)) found)
                   (push (cons argnum
                               (sort rows (lambda (a b)
                                            (let ((da (gethash (cdr a) depth 0))
                                                  (db (gethash (cdr b) depth 0)))
                                              (if (/= da db)
                                                  (> da db)
                                                  (string-lessp (princ-to-string (car a))
                                                                (princ-to-string (car b))))))))
                         places)))))
    (nreverse places)))

(defun browser-applicable-page (parameters)
  (let* ((term (browser-requested-term parameters))
         (places (browser-applicable-relations term))
         (body (make-string-output-stream)))
    (format body "<h1>Relations that <span class=cycl>~a</span> could be an argument of</h1>~
                  <p><a href=\"~a\">The term's page</a></p>~
                  <p class=mt>A relation is listed under a place when the term is an instance of a collection ~
                  the relation asks of that place (shown after it), the most specific first. ~
                  &quot;ask&quot; puts the relation with this term to every microtheory.</p>"
            (browser-term-html term) (browser-term-url term))
    (if (null places)
        (write-string "<p>None.</p>" body)
        (dolist (place places)
          (destructuring-bind (argnum &rest rows) place
            (format body "<h2>Arg ~d <span class=n>~:d</span></h2><ul>" argnum (length rows))
            (loop for (relation . collection) in rows
                  repeat *browser-applicable-count*
                  do (format body "<li><span class=cycl>~a</span>~a <span class=mt>~a</span></li>"
                             (browser-term-html relation)
                             (if (ignore-errors (predicate? relation))
                                 (browser-literal-query-link term argnum relation)
                                 "")
                             (browser-term-html collection)))
            (when (> (length rows) *browser-applicable-count*)
              (format body "<li class=mt>The first ~:d are shown.</li>" *browser-applicable-count*))
            (write-string "</ul>" body))))
    (browser-page "Applicable relations" (get-output-stream-string body))))

;;; Justify: the whole chain of what an assertion rests on (the assertion
;;; page shows the nearest step only).

(defparameter *browser-justify-depth* 8)

(defun browser-justify-write (assertion depth seen out)
  (write-string "<ul>" out)
  (dolist (argument (ignore-errors (assertion-arguments assertion)))
    (if (asserted-argument-p argument)
        (write-string "<li class=mt>asserted</li>" out)
        (progn
          (write-string "<li><span class=mt>deduced from</span><ul>" out)
          (dolist (support (ignore-errors (deduction-supports argument)))
            (format out "<li>~a" (browser-support-html support))
            (when (assertion-p support)
              (cond ((gethash support seen)
                     (write-string " <span class=mt>(see above)</span>" out))
                    ((<= depth 1)
                     (write-string " <span class=mt>...</span>" out))
                    (t
                     (setf (gethash support seen) t)
                     (browser-justify-write support (1- depth) seen out))))
            (write-string "</li>" out))
          (write-string "</ul></li>" out))))
  (write-string "</ul>" out))

(defun browser-justify-page (parameters)
  (let* ((id (browser-integer (or (browser-parameter "id" parameters) "")))
         (assertion (or (find-assertion-by-id id)
                        (error 'browser-not-found :text (format nil "There is no assertion ~d." id))))
         (body (make-string-output-stream))
         (seen (make-hash-table :test #'eq)))
    (setf (gethash assertion seen) t)
    (format body "<h1>Justification of assertion ~d</h1><p>~a</p>~
                  <p class=mt>Everything it rests on, step by step, down to what was asserted.</p>"
            id (browser-support-html assertion))
    (browser-justify-write assertion *browser-justify-depth* seen body)
    (browser-page "Justify" (get-output-stream-string body))))

;;; Recreate: take away everything said with a constant and keep the constant

(defun browser-recreate-page (parameters)
  (let ((term (browser-requested-term parameters)))
    (unless (constant-p term) (browser-refuse "Only a constant can be recreated."))
    (browser-page
     "Recreate"
     (format nil "<h1>Recreate <span class=cycl>~a</span></h1>~
                  <p>This removes the ~:d assertion~:p that mention the constant and keeps the constant itself, ~
                  with its name. It cannot be taken back.</p>~
                  <form method=post action=\"/edit\"><input type=hidden name=token value=\"~a\">~
                  <input type=hidden name=action value=recreate><input type=hidden name=name value=\"~a\">~
                  <input type=submit value=\"Yes, recreate\"> <a href=\"~a\">No</a></form>"
             (browser-term-html term) (or (ignore-errors (num-index term)) 0)
             *browser-token* (browser-escape (constant-name term)) (browser-term-url term)))))

;;; Options: how much the pages show

(defun browser-options-page (http-method parameters)
  (let ((message ""))
    (when (string= http-method "POST")
      (unless (equal (browser-parameter "token" parameters) *browser-token*)
        (error "The form's token is missing or wrong; reload the page and try again."))
      (flet ((number-of (name low high)
               (let ((value (browser-integer (or (browser-parameter name parameters) ""))))
                 (unless (<= low value high)
                   (browser-refuse "~a must be from ~d to ~d." name low high))
                 value)))
        (let ((page (number-of "page" 10 2000))
              (inline (number-of "inline" 1 200))
              (seconds (number-of "seconds" 1 600)))
          ;; [Clyc] 2026-12-31: whose name the changes carry. This is a
          ;; name for the bookkeeping, as SET-THE-CYCLIST gives it, and no
          ;; login: who may change the KB is settled by the loopback
          ;; address and the token alone.
          (let ((name (string-trim " " (or (browser-parameter "cyclist" parameters) ""))))
            (cond ((string= name "") (setf *the-cyclist* nil))
                  ;; SET-THE-CYCLIST takes #$Guest for what is no cyclist
                  ((not (let ((constant (find-constant name)))
                          (and constant
                               (ignore-errors (cyclist? constant))
                               (set-the-cyclist constant))))
                   (browser-refuse "~a is not a cyclist in the KB." name))))
          (setf *browser-page-size* page
                *browser-inline-count* inline
                *browser-query-seconds* seconds
                *browser-show-english?* (and (browser-parameter "english" parameters) t)
                message "<p class=ok>Set, until Clyc is started again.</p>"))))
    (browser-page
     "Options"
     (format nil "<h1>Browser options</h1>~a<form method=post action=\"/options\">~
                  <input type=hidden name=token value=\"~a\">~
                  <p><label>Assertions and terms on one page <input type=text name=page size=6 value=\"~d\"></label></p>~
                  <p><label>Assertions under each predicate of a term's page <input type=text name=inline size=6 value=\"~d\"></label></p>~
                  <p><label>Seconds a query may take <input type=text name=seconds size=6 value=\"~d\"></label></p>~
                  <p><label><input type=checkbox name=english value=1~:[~; checked~]> Show each listed assertion in English as well</label></p>~
                  <p><label>Changes are recorded as made by the cyclist <input type=text name=cyclist size=28 value=\"~a\"></label> ~
                  <span class=mt>a constant that is a cyclist, such as Guest; empty for nobody</span></p>~
                  <p><input type=submit value=Set></p></form>"
             message *browser-token* *browser-page-size* *browser-inline-count* *browser-query-seconds*
             *browser-show-english?*
             (let ((cyclist (ignore-errors (the-cyclist))))
               (if (constant-p cyclist) (browser-escape (constant-name cyclist)) ""))))))

;;; Hypothesize: "what if this were true?" (Cyc's browser: cb-hypothesize).
;;; A constant HYP-NAME-NUMBER is made for each variable of the sentence and
;;; the sentence, with them in place of the variables, is asserted; a
;;; conjunction is asserted conjunct by conjunct.

(defun browser-sentence-variables (object)
  (let ((variables nil))
    (labels ((walk (x)
               (cond ((consp x) (walk (car x)) (walk (cdr x)))
                     ((and x (symbolp x) (not (keywordp x))
                           (plusp (length (symbol-name x)))
                           (char= #\? (char (symbol-name x) 0)))
                      (pushnew x variables)))))
      (walk object))
    (nreverse variables)))

(defun browser-hypothesis-name (variable)
  (loop
    (let ((name (format nil "HYP-~a-~d"
                        (remove-if-not #'alphanumericp (subseq (symbol-name variable) 1))
                        (random 100000000000))))
      (when (and (valid-constant-name-p name) (not (find-constant name)))
        (return name)))))

(defun browser-hypothesize-page (http-method parameters)
  (let* ((text (or (browser-parameter "s" parameters) ""))
         (mt-text (or (browser-parameter "mt" parameters) "BaseKB"))
         (body (make-string-output-stream)))
    (format body "<h1>Hypothesize</h1><form method=post action=\"/hypothesize\">~
                  <input type=hidden name=token value=\"~a\">~
                  <p><label>Sentence<br><textarea name=s rows=4 class=cycl>~a</textarea></label></p>~
                  <p><label>Microtheory <input type=text name=mt size=30 value=\"~a\"></label> ~
                  <input type=submit value=Hypothesize></p></form>~
                  <p class=mt>&quot;What if this were true?&quot; A new constant is made for each variable and the sentence ~
                  about them is asserted in the microtheory; a conjunction, one conjunct at a time. ~
                  Example: (#$and (#$isa ?DOG #$Dog) (#$isa ?CAT #$Cat) (#$likesAsFriend ?DOG ?CAT)).</p>"
            *browser-token* (browser-escape text) (browser-escape mt-text))
    (when (string= http-method "POST")
      (unless (equal (browser-parameter "token" parameters) *browser-token*)
        (error "The form's token is missing or wrong; reload the page and try again."))
      (let* ((sentence (browser-read-cycl text))
             (mt (browser-read-mt mt-text))
             (variables (browser-sentence-variables sentence)))
        (unless (consp sentence) (browser-refuse "Give a sentence."))
        (with-api-request-lock
          (let* ((constants (mapcar (lambda (variable)
                                      (cyc-create-new-ephemeral (browser-hypothesis-name variable)))
                                    variables))
                 (closed (sublis (mapcar #'cons variables constants) sentence))
                 (conjuncts (if (eq (first closed) #$and) (rest closed) (list closed))))
            (when constants
              (format body "<h2>Constants made</h2><p class=cycl>~{~a~^<br>~}</p>"
                      (loop for variable in variables
                            for constant in constants
                            collect (format nil "~a for ~a" (browser-term-html constant)
                                            (browser-escape (symbol-name variable))))))
            (write-string "<h2>Assertions</h2><ul>" body)
            (dolist (conjunct conjuncts)
              (if (ignore-errors (cyc-assert conjunct mt))
                  (format body "<li class=ok>~a</li>" (browser-cycl conjunct))
                  (format body "<li class=err>not accepted: ~a~a</li>" (browser-cycl conjunct)
                          (browser-refusal-html conjunct mt))))
            (write-string "</ul>" body)))))
    (browser-page "Hypothesize" (get-output-stream-string body))))

;;; Template-based entry: the answers of a query put through a template make
;;; a batch of asserts, unasserts, blasts or kills (Cyc's browser: the TOE).

(defun browser-toe-operations (parameters)
  "The operations the query and template of PARAMETERS give: ((text kind . arguments) ...)."
  (let* ((query (browser-read-cycl (or (browser-parameter "s" parameters) "")))
         (query-mt (browser-read-mt (let ((text (browser-parameter "mt" parameters)))
                                      (and text (plusp (length text)) text))))
         (kind (let ((text (browser-parameter "op" parameters)))
                 (cond ((equal text "assert") :assert) ((equal text "unassert") :unassert)
                       ((equal text "blast") :blast) ((equal text "kill") :kill)
                       (t (browser-refuse "Choose assert, unassert, blast or kill.")))))
         (answers (with-api-request-lock
                    (sb-ext:with-timeout *browser-query-seconds*
                      (new-cyc-query query query-mt '(:max-transformation-depth 0)))))
         (operations nil))
    (if (eq kind :kill)
        (let* ((variables (browser-sentence-variables query))
               (name (string-upcase (or (browser-parameter "var" parameters) "")))
               (variable (cond ((string= name "") (first variables))
                               (t (find (if (char= (char name 0) #\?) name (concatenate 'string "?" name))
                                        variables :key #'symbol-name :test #'string=)))))
          (unless variable (browser-refuse "The query has no such variable to kill the values of."))
          (dolist (answer answers)
            (let ((value (cdr (assoc variable answer))))
              (when (fort-p value)
                (pushnew (list (let ((*print-pretty* nil)) (format nil "(KE-KILL ~s)" value)) :kill value)
                         operations :key #'first :test #'string=)))))
        (let ((template (browser-read-cycl (or (browser-parameter "template" parameters)
                                               (browser-refuse "Give a template sentence."))))
              (template-mt (browser-read-mt (let ((text (browser-parameter "tmt" parameters)))
                                              (if (and text (plusp (length text))) text "BaseKB")))))
          (dolist (answer answers)
            (let ((sentence (sublis answer template)))
              (unless (browser-sentence-variables sentence)
                (pushnew (list (let ((*print-pretty* nil))
                                 (format nil "(KE-~a ~s ~s)" kind sentence template-mt))
                               kind sentence template-mt)
                         operations :key #'first :test #'string=))))))
    (nreverse operations)))

(defun browser-toe-page (http-method parameters)
  (let* ((text (or (browser-parameter "s" parameters) ""))
         (op (or (browser-parameter "op" parameters) "assert"))
         (body (make-string-output-stream)))
    (format body "<h1>Template-based entry</h1><form action=\"/toe\">~
                  <p><label>Query<br><textarea name=s rows=3 class=cycl>~a</textarea></label></p>~
                  <p><label>asked in <input type=text name=mt size=28 value=\"~a\"></label></p>~
                  <p><label>For each answer <select name=op>~{<option~:[~; selected~]>~a</option>~}</select></label> ~
                  <label>the variable to kill the values of <input type=text name=var size=8 value=\"~a\"></label></p>~
                  <p><label>or, for assert, unassert and blast, the template<br>~
                  <textarea name=template rows=3 class=cycl>~a</textarea></label></p>~
                  <p><label>in <input type=text name=tmt size=28 value=\"~a\"></label> ~
                  <input type=submit value=\"Show the operations\"></p></form>~
                  <p class=mt>The query is asked without rules; each answer's values go into the template in place ~
                  of the variables. Nothing is done until the operations shown are confirmed. ~
                  Example: query (#$isa ?X #$GasGiant), template (#$isa ?X #$Planet).</p>"
            (browser-escape text) (browser-escape (or (browser-parameter "mt" parameters) "EverythingPSC"))
            (loop for name in '("assert" "unassert" "blast" "kill")
                  collect (string= name op) collect name)
            (browser-escape (or (browser-parameter "var" parameters) ""))
            (browser-escape (or (browser-parameter "template" parameters) ""))
            (browser-escape (or (browser-parameter "tmt" parameters) "BaseKB")))
    (when (plusp (length (string-trim " " text)))
      (let ((operations (browser-toe-operations parameters)))
        (cond
          ((string= http-method "POST")
           (unless (equal (browser-parameter "token" parameters) *browser-token*)
             (error "The form's token is missing or wrong; reload the page and try again."))
           (let ((chosen (loop for (key . value) in parameters when (equal key "ok") collect value))
                 (done 0) (failed nil))
             (with-api-request-lock
               (dolist (operation operations)
                 (destructuring-bind (text kind &rest arguments) operation
                   (when (member text chosen :test #'string=)
                     (if (ignore-errors
                          (ecase kind
                            (:assert (and (cyc-assert (first arguments) (second arguments))
                                          (progn (browser-stamp (first arguments) (second arguments)) t)))
                            (:unassert (cyc-unassert (first arguments) (second arguments)))
                            (:blast (fi-blast (first arguments) (second arguments)))
                            (:kill (cyc-kill (first arguments)) t)))
                         (incf done)
                         (push text failed))))))
             (format body "<h2>~:d operation~:p done~@[, ~:d not~]</h2>~@[<ul>~{<li class=\"cycl err\">~a</li>~}</ul>~]"
                     done (and failed (length failed))
                     (mapcar #'browser-escape (reverse failed)))))
          ((null operations)
           (write-string "<h2>No operations</h2><p>The query has no answers that fill the template.</p>" body))
          (t
           (format body "<h2>~:d operation~:p</h2><form method=post action=\"/toe\">~
                         <input type=hidden name=token value=\"~a\">"
                   (length operations) *browser-token*)
           (dolist (name '("s" "mt" "op" "var" "template" "tmt"))
             (format body "<input type=hidden name=~a value=\"~a\">"
                     name (browser-escape (or (browser-parameter name parameters) ""))))
           (write-string "<ul style=\"list-style:none;padding-left:0\">" body)
           (loop for (text) in operations
                 repeat 2000
                 do (format body "<li><label><input type=checkbox name=ok value=\"~a\" checked> <span class=cycl>~a</span></label></li>"
                            (browser-escape text) (browser-escape text)))
           (write-string "</ul><input type=submit value=\"Do the ticked operations\"></form>" body)))))
    (browser-page "Template-based entry" (get-output-stream-string body))))

;;; The system page: what is running

(defvar *browser-start-time* (get-universal-time))

(defun browser-system-page ()
  (multiple-value-bind (second minute hour day month year)
      (decode-universal-time *browser-start-time*)
    (browser-page
     "System"
     (format nil "<h1>System</h1><table>~{<tr><th>~a</th><td>~a</td></tr>~}</table>"
             (list "Constants" (format nil "~:d" (constant-count))
                   "Function terms (NARTs)" (format nil "~:d" (nart-count))
                   "Assertions" (format nil "~:d" (assertion-count))
                   "Deductions" (format nil "~:d" (or (ignore-errors (deduction-count)) 0))
                   "Running since" (format nil "~d-~2,'0d-~2,'0d ~2,'0d:~2,'0d:~2,'0d (~:d minutes)"
                                           year month day hour minute second
                                           (floor (- (get-universal-time) *browser-start-time*) 60))
                   "Cyclist" (let ((cyclist (ignore-errors (the-cyclist))))
                               (if cyclist (browser-term-html cyclist) "nobody (set on the options page)"))
                   "Journal" (if (and (boundp '*kb-journal-file*) (symbol-value '*kb-journal-file*))
                                 (browser-escape (princ-to-string (symbol-value '*kb-journal-file*)))
                                 "none open: changes are not recorded")
                   "Extensions beyond Cyc" (let ((on (and (boundp '*clyc-extensions*)
                                                         (symbol-value '*clyc-extensions*))))
                                             (if on (format nil "~{~(~a~)~^, ~}" on) "none"))
                   "Browser address" (format nil "127.0.0.1 only, port ~d" (browser-port))
                   "Lisp" (browser-escape (format nil "~a ~a" (lisp-implementation-type)
                                                  (lisp-implementation-version))))))))

;;; Similar terms (Cyc's browser has a Similarity tool): the terms that share
;;; the most of what a term is asserted to be an instance or a spec of.

(defparameter *browser-similar-scan* 3000 "The most members of one collection looked at.")

(defun browser-similarity-page (parameters)
  (let* ((term (browser-requested-term parameters))
         (isas (remove-if-not #'fort-p (ignore-errors (pred-values term #$isa 1 2))))
         (genls (remove-if-not #'fort-p (ignore-errors (pred-values term #$genls 1 2))))
         (scores (make-hash-table :test #'eq))
         (shared (make-hash-table :test #'eq))
         (body (make-string-output-stream)))
    (flet ((count-in (collections pred)
             (dolist (collection collections)
               (loop for assertion in (ignore-errors (gather-gaf-arg-index collection 2 pred))
                     repeat *browser-similar-scan*
                     do (let ((other (ignore-errors (gaf-arg1 assertion))))
                          (when (and (fort-p other) (not (eq other term))
                                     (not (member collection (gethash other shared))))
                            (push collection (gethash other shared))
                            (incf (gethash other scores 0))))))))
      (count-in isas #$isa)
      (count-in genls #$genls))
    (let ((rows nil))
      (maphash (lambda (other score) (push (cons other score) rows)) scores)
      (setf rows (sort rows (lambda (a b)
                              (if (/= (cdr a) (cdr b))
                                  (> (cdr a) (cdr b))
                                  (string-lessp (princ-to-string (car a)) (princ-to-string (car b)))))))
      (format body "<h1>Terms similar to <span class=cycl>~a</span></h1><p><a href=\"~a\">The term's page</a></p>~
                    <p class=mt>By what they are asserted to be instances or specs of: it has ~:d such collection~:p, ~
                    and each term below shares the number shown.</p>"
              (browser-term-html term) (browser-term-url term) (+ (length isas) (length genls)))
      (if (null rows)
          (write-string "<p>None.</p>" body)
          (progn
            (write-string "<table><tr><th>Term</th><th>Shared</th><th>Which</th></tr>" body)
            (loop for (other . score) in rows
                  repeat 60
                  do (format body "<tr><td class=cycl>~a</td><td>~d</td><td class=cycl>~{~a~^, ~}</td></tr>"
                             (browser-term-html other) score
                             (mapcar #'browser-term-html (reverse (gethash other shared)))))
            (write-string "</table>" body))))
    (browser-page "Similar terms" (get-output-stream-string body))))

;;; A page for any sentence (Cyc's browser: cb-sentence): what it says in
;;; English, whether it is well formed, where it is asserted and whether it
;;; can be shown true.

(defun browser-sentence-page (parameters)
  (let* ((text (browser-parameter "s" parameters))
         (mt-text (browser-parameter "mt" parameters))
         (body (make-string-output-stream)))
    (format body "<h1>Examine a sentence</h1>~a"
            (browser-sentence-form "/sentence" text mt-text "Examine"))
    (when (and text (plusp (length (string-trim " " text))))
      (let* ((sentence (browser-read-cycl text))
             (mt-given? (and mt-text (plusp (length (string-trim " " mt-text)))))
             (mt (if mt-given? (browser-read-mt mt-text) #$EverythingPSC))
             (open? (and (browser-sentence-variables sentence) t))
             (english (ignore-errors (generate-sentence sentence)))
             (asserted (browser-find-assertions sentence (and mt-given? mt)))
             (wff? (ignore-errors (el-wff? sentence (if mt-given? mt #$BaseKB))))
             (answers (ignore-errors
                       (with-api-request-lock
                         (sb-ext:with-timeout *browser-query-seconds*
                           (new-cyc-query sentence mt '(:max-transformation-depth 1 :max-number 20))))))
             (sentence-url (browser-url-encode text))
             (mt-url (browser-url-encode (if mt-given? mt-text "EverythingPSC"))))
        (format body "<h2 class=cycl>~a</h2>~@[<p>~a</p>~]<table>~
                      <tr><th>Microtheory</th><td class=cycl>~a</td></tr>~
                      <tr><th>Well formed</th><td>~:[<span class=err>no</span> (<a href=\"/wff?s=~a&amp;mt=~a\">why</a>)~;yes~2*~]</td></tr>~
                      <tr><th>Asserted</th><td>~:[no~;~:*~{~a~^<br>~}~]</td></tr>~
                      <tr><th>~:[True~;Answers~], with one rule step</th><td>~a (<a href=\"/query?s=~a&amp;mt=~a&amp;depth=1&amp;why=1\">ask with reasons</a>)</td></tr></table>"
                (browser-term-html sentence) (and english (browser-escape english))
                (browser-term-html mt)
                wff? sentence-url mt-url
                (mapcar #'browser-support-html asserted)
                open?
                (cond ((null answers) (if open? "none found" "not known to be true"))
                      (open? (format nil "~:d~:[~; or more~]" (length answers) (>= (length answers) 20)))
                      (t "<span class=ok>yes</span>"))
                sentence-url mt-url)))
    (browser-page "Sentence" (get-output-stream-string body))))

;;; Describe: the HL data of a term (Cyc's browser: cb-describe-constant)

(defun browser-describe-page (parameters)
  (let* ((term (browser-requested-term parameters))
         (index (ignore-errors (term-index term)))
         (kinds (loop for (name collection) in (list (list "predicate" #$Predicate)
                                                     (list "collection" #$Collection)
                                                     (list "function" #$Function-Denotational)
                                                     (list "microtheory" #$Microtheory))
                      when (ignore-errors (isa? term collection)) collect name))
         (rows nil))
    (flet ((row (name value) (when value (setf rows (list* value name rows))))
           (by-mt (pred)
             (let ((groups nil))
               (dolist (assertion (ignore-errors (gather-gaf-arg-index term 1 pred)))
                 (push (gaf-arg2 assertion) (getf groups (assertion-mt assertion))))
               (and groups
                    (format nil "~{<span class=mt>~a:</span> <span class=cycl>~{~a~^, ~}</span>~^<br>~}"
                            (loop for (mt values) on groups by #'cddr
                                  collect (browser-term-html mt)
                                  collect (mapcar #'browser-term-html (reverse values))))))))
      (if (constant-p term)
          (progn
            (row "Name" (browser-escape (constant-name term)))
            (row "Internal id" (princ-to-string (constant-internal-id term)))
            (row "GUID" (let ((guid (ignore-errors (constant-guid term))))
                          (and guid (browser-escape (guid-to-string guid))))))
          (progn
            (row "NART id" (princ-to-string (nart-id term)))
            (row "HL formula" (browser-term-html (nart-hl-formula term)))))
      (row "External id" (let ((text (ignore-errors (compact-hl-external-id-string term))))
                           (and (stringp text) (browser-escape text))))
      (row "Kind" (if kinds (format nil "~{~a~^, ~}" kinds) "generic (an individual)"))
      (row "Index" (format nil "~:[complex~;simple (a plain list)~], ~:d assertion~:p"
                           (simple-index-p index) (or (ignore-errors (num-index term)) 0)))
      (row "Isa links" (by-mt #$isa))
      (row "Genl links" (by-mt #$genls))
      (row "Disjoint links" (by-mt #$disjointWith))
      (row "Spec links" (let ((n (length (ignore-errors (gather-gaf-arg-index term 2 #$genls)))))
                          (and (plusp n) (format nil "~:d" n))))
      (row "Instance links" (let ((n (length (ignore-errors (gather-gaf-arg-index term 2 #$isa)))))
                              (and (plusp n) (format nil "~:d" n)))))
    (browser-page
     "Describe"
     (format nil "<h1>HL data of <span class=cycl>~a</span></h1><p><a href=\"~a\">The term's page</a></p>~
                  <table>~{<tr><th>~a</th><td>~a</td></tr>~}</table>"
             (browser-term-html term) (browser-term-url term) (reverse rows)))))

;;; Diagnose an assertion: checks of its place in the KB (Cyc's browser:
;;; cb-diagnose-assertion)

(defun browser-diagnose-page (parameters)
  (let* ((id (browser-integer (or (browser-parameter "id" parameters) "")))
         (assertion (or (find-assertion-by-id id)
                        (error 'browser-not-found :text (format nil "There is no assertion ~d." id))))
         (formula (assertion-el-formula assertion))
         (mt (assertion-mt assertion))
         (arguments (ignore-errors (assertion-arguments assertion)))
         (rows nil))
    (flet ((check (name ok? &optional note)
             (push (format nil "<tr><th>~a</th><td>~:[<span class=err>no</span>~;<span class=ok>yes</span>~]~@[ <span class=mt>~a</span>~]</td></tr>"
                           name ok? note)
                   rows)))
      (check "It is a valid assertion" (valid-assertion? assertion))
      (check "It has an argument" (and arguments t)
             (format nil "~:d: ~:d asserted, ~:d deduced" (length arguments)
                     (count-if #'asserted-argument-p arguments)
                     (count-if-not #'asserted-argument-p arguments)))
      (let ((supports 0) (bad 0))
        (dolist (argument arguments)
          (unless (asserted-argument-p argument)
            (dolist (support (ignore-errors (deduction-supports argument)))
              (incf supports)
              (unless (if (assertion-p support) (valid-assertion? support) (support-p support))
                (incf bad)))))
        (check "Everything its deductions rest on is still there" (zerop bad)
               (format nil "~:d support~:p~[~:;, ~:*~:d gone~]" supports bad)))
      (let* ((dependents (ignore-errors (assertion-dependents assertion)))
             (bad (count-if-not (lambda (deduction)
                                  (let ((object (ignore-errors (deduction-supported-object deduction))))
                                    (or (not (assertion-p object)) (valid-assertion? object))))
                                dependents)))
        (check "Everything that rests on it is still there" (zerop bad)
               (format nil "~:d dependent~:p" (length dependents))))
      (check "Its microtheory is a microtheory"
             (or (not (fort-p mt)) (ignore-errors (isa? mt #$Microtheory))))
      (check "It is well formed in its microtheory"
             (ignore-errors (el-wff? formula mt))
             "by the argument-type checks as they stand now")
      (check "It is found again from its sentence and microtheory"
             (member assertion (ignore-errors (browser-find-assertions formula mt))))
      (let ((terms nil))
        (labels ((walk (x) (cond ((fort-p x) (pushnew x terms))
                                 ((consp x) (walk (car x)) (walk (cdr x))))))
          (walk (ignore-errors (assertion-formula assertion))))
        (let* ((small (remove-if (lambda (term) (> (or (ignore-errors (num-index term)) 0) 20000)) terms))
               (missing (remove-if (lambda (term)
                                     (member assertion (ignore-errors (gather-index term t))))
                                   small)))
          (check "It is in the index of each term it mentions" (null missing)
                 (if missing
                     (format nil "not under ~{~a~^, ~}" (mapcar #'browser-term-html missing))
                     (format nil "~:d term~:p looked at~[~:;, ~:*~:d with very large indexes left out~]"
                             (length small) (- (length terms) (length small))))))))
    (browser-page
     "Diagnose"
     (format nil "<h1>Diagnosis of assertion ~d</h1><p>~a</p><table>~{~a~}</table>"
             id (browser-support-html assertion) (reverse rows)))))

;;; A comment's text with the constants it names as links, as Cyc's
;;; browser shows a comment.
(defun browser-comment-html (text)
  (if (not (stringp text))
      (browser-term-html text)
      (with-output-to-string (out)
        (let ((start 0) (length (length text)))
          (flet ((name-char? (char) (or (alphanumericp char) (member char '(#\- #\_)))))
            (loop while (< start length)
                  do (let ((end start))
                       (loop while (and (< end length) (name-char? (char text end))) do (incf end))
                       (if (= end start)
                           (progn (write-string (browser-escape (string (char text start))) out)
                                  (incf start))
                           (let* ((word (string-right-trim "-" (subseq text start end)))
                                  (constant (and (> (length word) 2)
                                                 (some #'upper-case-p word)
                                                 (find-constant word))))
                             (if constant
                                 (format out "<a href=\"~a\">~a</a>"
                                         (browser-term-url constant) (browser-escape word))
                                 (write-string (browser-escape word) out))
                             (setf start (+ start (max 1 (length word)))))))))))))

;;; Documentation of a term (Cyc's browser: cb-doc): when it was made, its
;;; Semantic Web names and its comments.

(defun browser-values-by-mt (term pred)
  "((mt value ...) ...) for the assertions (PRED TERM value), in the order of the index."
  (let ((groups nil))
    (dolist (assertion (ignore-errors (gather-gaf-arg-index term 1 pred)))
      (let ((group (assoc (assertion-mt assertion) groups)))
        (if group
            (push (gaf-arg2 assertion) (cdr group))
            (push (list (assertion-mt assertion) (gaf-arg2 assertion)) groups))))
    (mapcar (lambda (group) (cons (car group) (reverse (cdr group)))) (nreverse groups))))

(defun browser-doc-page (parameters)
  (let* ((term (browser-requested-term parameters))
         (body (make-string-output-stream))
         (made (ignore-errors (creation-time term)))
         (who (ignore-errors (creator term)))
         (external (ignore-errors (compact-hl-external-id-string term))))
    (format body "<h1>Documentation of <span class=cycl>~a</span></h1><p><a href=\"~a\">The term's page</a></p>"
            (browser-term-html term) (browser-term-url term))
    (when (or (integerp made) who)
      (format body "<p>Created~@[ on ~a~]~@[ by <span class=cycl>~a</span>~]</p>"
              (and (integerp made) (browser-date-text made))
              (and who (browser-term-html who))))
    (when (stringp external)
      (format body "<h2>Semantic Web names</h2><table><tr><th>OpenCyc</th><td>http://sw.opencyc.org/concept/~a</td></tr>~
                    ~@[<tr><th>readable OpenCyc</th><td>http://sw.opencyc.org/concept/en/~a</td></tr>~]~
                    <tr><th>Cyc</th><td>http://sw.cyc.com/concept/~a</td></tr></table>"
              (browser-escape external)
              (and (constant-p term) (browser-escape (constant-name term)))
              (browser-escape external)))
    (let ((comments (browser-values-by-mt term #$comment)))
      (if comments
          (loop for (mt . texts) in comments
                do (format body "<h2>Comment <span class=mt>in ~a</span></h2>" (browser-term-html mt))
                   (dolist (text texts)
                     (format body "<p>~a</p>" (browser-comment-html text))))
          (write-string "<p class=mt>It has no comment.</p>" body)))
    (let ((names nil))
      (dolist (pred-name '("prettyString-Canonical" "prettyString" "nameString"))
        (let ((pred (find-constant pred-name)))
          (when pred
            (loop for (nil . values) in (browser-values-by-mt term pred)
                  do (dolist (value values)
                       (when (stringp value) (pushnew value names :test #'string=)))))))
      (when names
        (format body "<h2>English names</h2><p>~{~a~^, ~}</p>" (mapcar #'browser-escape (reverse names)))))
    (browser-page "Documentation" (get-output-stream-string body))))

;;; Definition and facets (Cyc's browser: cb-facet): the comment, what the
;;; term is an instance and a spec of by microtheory, and for a collection
;;; its specs sorted under its facets (#$facets-Generic), the rest, and its
;;; instances.

(defparameter *browser-facet-count* 300)

(defun browser-facets-page (parameters)
  (let* ((term (browser-requested-term parameters))
         (body (make-string-output-stream)))
    (format body "<h1>Definition of <span class=cycl>~a</span></h1><p><a href=\"~a\">The term's page</a></p>"
            (browser-term-html term) (browser-term-url term))
    (loop for (nil . texts) in (browser-values-by-mt term #$comment)
          do (dolist (text texts) (format body "<p>~a</p>" (browser-comment-html text))))
    (flet ((table (title rows)
             ;; ROWS: ((value . mt) ...)
             (when rows
               (format body "<h2>~a <span class=n>~:d</span></h2><table>" title (length rows))
               (loop for (value . mt) in rows
                     repeat *browser-facet-count*
                     do (format body "<tr><td class=cycl>~a</td><td class=mt>~@[~a~]</td></tr>"
                                (browser-term-html value) (and mt (browser-term-html mt))))
               (when (> (length rows) *browser-facet-count*)
                 (format body "<tr><td class=mt>The first ~:d are shown.</td><td></td></tr>" *browser-facet-count*))
               (write-string "</table>" body)))
           (rows-of (groups)
             (loop for (mt . values) in groups
                   append (mapcar (lambda (value) (cons value mt)) values)))
           (below (pred)
             (mapcar (lambda (assertion) (cons (gaf-arg1 assertion) (assertion-mt assertion)))
                     (ignore-errors (gather-gaf-arg-index term 2 pred)))))
      (table "isa" (rows-of (browser-values-by-mt term #$isa)))
      (table "genls" (rows-of (browser-values-by-mt term #$genls)))
      (let* ((specs (below #$genls))
             (facet-pred (find-constant "facets-Generic"))
             (facets (and facet-pred (rows-of (browser-values-by-mt term facet-pred))))
             (faceted nil))
        (loop for (facet . mt) in facets
              do (let ((members (remove-if-not (lambda (row)
                                                 (ignore-errors (isa? (car row) facet #$EverythingPSC)))
                                               specs)))
                   (setf faceted (append members faceted))
                   (format body "<h2>Specs by the facet <span class=cycl>~a</span> <span class=n>~:d</span> <span class=mt>~a</span></h2>"
                           (browser-term-html facet) (length members) (browser-term-html mt))
                   (if members
                       (format body "<p class=cycl>~{~a~^<br>~}</p>"
                               (mapcar (lambda (row) (browser-term-html (car row))) members))
                       (write-string "<p class=mt>None of its direct specs.</p>" body))))
        (table (if facets "Specs under no facet" "Specs")
               (remove-if (lambda (row) (member row faceted)) specs)))
      (table "Instances" (below #$isa)))
    (browser-page "Definition" (get-output-stream-string body))))

;;; The inference tree of a query (Cyc's query tool: "Examine the inference
;;; tree"): the problems the inference made, each with its literals, its
;;; state, its proofs and the tactics tried on it.

(defparameter *browser-inference-problems* 300 "The most problems of a store that are listed.")

(defun browser-problem-query-html (problem)
  "The literals of PROBLEM's question, the negated ones marked."
  (let ((parts nil))
    (dolist (clause (ignore-errors (problem-query problem)))
      (when (consp clause)
        (destructuring-bind (&optional negatives positives &rest rest) clause
          (declare (ignore rest))
          (flet ((literal (contextualized negated?)
                   (let ((asent (if (and (consp contextualized) (= 2 (length contextualized)))
                                    (second contextualized)
                                    contextualized)))
                     (push (format nil "~:[~;<span class=mt>not</span> ~]~a"
                                   negated? (browser-term-html asent))
                           parts))))
            (dolist (literal negatives) (literal literal t))
            (dolist (literal positives) (literal literal nil))))))
    (format nil "~{~a~^ <span class=mt>and</span> ~}" (nreverse parts))))

(defun browser-inference-page (parameters)
  (let* ((text (browser-parameter "s" parameters))
         (mt-text (browser-parameter "mt" parameters))
         (depth (let ((value (browser-parameter "depth" parameters)))
                  (if (and value (plusp (length value))) (browser-integer value) 0)))
         (body (make-string-output-stream)))
    (unless (<= 0 depth 10) (browser-refuse "The rule depth is from 0 to 10."))
    (format body "<h1>Inference tree</h1><form action=\"/inference\">~
                  <p><label>Sentence<br><textarea name=s rows=3 class=cycl>~a</textarea></label></p>~
                  <p><label>Microtheory <input type=text name=mt size=30 value=\"~a\"></label> ~
                  <label>Rule depth <input type=text name=depth size=3 value=\"~d\"></label> ~
                  <input type=submit value=\"Ask and show the tree\"></p></form>~
                  <p class=mt>The question is asked and what the inference engine made of it is listed: each problem ~
                  (a set of literals to prove), how far it got, how many proofs it has, and the tactics tried on it ~
                  with the module of each.</p>"
            (browser-escape (or text "")) (browser-escape (or mt-text "EverythingPSC")) depth)
    (when (and text (plusp (length (string-trim " " text))))
      (let* ((sentence (browser-read-cycl text))
             (mt (browser-read-mt mt-text))
             (start (get-internal-real-time)))
        (with-api-request-lock
          (multiple-value-bind (answers halt-reason inference)
              (sb-ext:with-timeout *browser-query-seconds*
                (new-cyc-query sentence mt (list :max-transformation-depth depth :browsable? t)))
            (unwind-protect
                 (let ((store (and inference (ignore-errors (inference-problem-store inference)))))
                   (format body "<h2>~:d answer~:p <span class=n>~(~a~), ~,2f s</span></h2>"
                           (length answers) halt-reason
                           (/ (- (get-internal-real-time) start) internal-time-units-per-second))
                   (if (null store)
                       (write-string "<p>The inference kept no problem store.</p>" body)
                       (let ((shown 0))
                         (format body "<p>~:d problem~:p, ~:d link~:p, ~:d tactic~:p, ~:d proof~:p.</p>~
                                       <table><tr><th>Problem</th><th>Literals</th><th>State</th><th>Proofs</th><th>Tactics</th></tr>"
                                 (problem-store-problem-count store)
                                 (or (ignore-errors (problem-store-link-count store)) 0)
                                 (or (ignore-errors (problem-store-tactic-count store)) 0)
                                 (or (ignore-errors (problem-store-proof-count store)) 0))
                         (do-problem-store-problems (id problem store)
                           (when (< shown *browser-inference-problems*)
                             (incf shown)
                             (format body "<tr><td>~d</td><td class=cycl>~a</td><td>~(~a~)</td><td>~d</td><td class=mt>~{~a~^<br>~}</td></tr>"
                                     id (browser-problem-query-html problem)
                                     (ignore-errors (problem-status problem))
                                     (or (ignore-errors (problem-proof-count problem)) 0)
                                     (mapcar (lambda (tactic)
                                               (browser-escape
                                                (format nil "~(~a~) (~(~a~))"
                                                        (ignore-errors (tactic-hl-module-name tactic))
                                                        (ignore-errors (tactic-status tactic)))))
                                             (ignore-errors (problem-tactics problem))))))
                         (write-string "</table>" body)
                         (when (> (problem-store-problem-count store) shown)
                           (format body "<p class=mt>The first ~:d problems are shown.</p>" shown)))))
              (when inference (ignore-errors (destroy-inference inference))))))))
    (browser-page "Inference tree" (get-output-stream-string body))))

;;; The whole index of a term (Cyc's browser: the legacy index frame): every
;;; way the term is indexed with the count at each level -- as an argument of
;;; a GAF by place, predicate and microtheory; as an argument of a function
;;; term; its extent as a predicate or function; the rules that mention it by
;;; kind, side, microtheory and direction; the rest; and what is in it when
;;; it is a microtheory.

(defun browser-index-entries (term)
  "((DEPTH KIND KEYS LABEL COUNT) ...) for TERM, in the order of the page.
KEYS are the index keys below the term: numbers, :POS or :NEG, :FORWARD and
so on, and terms."
  (let ((entries nil))
    (labels ((add (depth kind keys label count)
               (when (and (integerp count) (plusp count))
                 (push (list depth kind keys label count) entries)))
             (name (key)
               (cond ((eq key :pos) "Consequent")
                     ((eq key :neg) "Antecedent")
                     ((keywordp key) (string-capitalize (symbol-name key)))
                     (t key)))
             (rules (kind title count-function key-function)
               ;; sense, microtheory, direction
               (let ((total (ignore-errors (funcall count-function term))))
                 (when (and (integerp total) (plusp total))
                   (add 0 kind nil title total)
                   (dolist (sense '(:neg :pos))
                     (let ((n (ignore-errors (funcall count-function term sense))))
                       (when (and (integerp n) (plusp n))
                         (add 1 kind (list sense) (name sense) n)
                         (dolist (mt (ignore-errors (funcall key-function term sense)))
                           (add 2 kind (list sense mt) mt
                                (ignore-errors (funcall count-function term sense mt)))
                           (dolist (direction '(:forward :backward :code))
                             (add 3 kind (list sense mt direction) (name direction)
                                  (ignore-errors (funcall count-function term sense mt direction))))))))))))
      (add 0 :total nil "All KB assertions" (ignore-errors (num-index term)))
      ;; GAFs by argument place, predicate, microtheory
      (add 0 :gaf-arg nil "All GAFs" (ignore-errors (num-gaf-arg-index term)))
      (dolist (argnum (sort (copy-list (ignore-errors (key-gaf-arg-index term))) #'<))
        (add 1 :gaf-arg (list argnum) (format nil "Arg ~d" argnum) (num-gaf-arg-index term argnum))
        (dolist (pred (sort (copy-list (key-gaf-arg-index term argnum)) #'string< :key #'browser-predicate-order))
          (add 2 :gaf-arg (list argnum pred) pred (num-gaf-arg-index term argnum pred))
          (dolist (mt (ignore-errors (key-gaf-arg-index term argnum pred)))
            (add 3 :gaf-arg (list argnum pred mt) mt (num-gaf-arg-index term argnum pred mt)))))
      ;; function terms it is an argument of
      (add 0 :nart-arg nil "All NARTs" (ignore-errors (num-nart-arg-index term)))
      (dolist (argnum (sort (copy-list (ignore-errors (key-nart-arg-index term))) #'<))
        (add 1 :nart-arg (list argnum) (format nil "Arg ~d" argnum) (num-nart-arg-index term argnum))
        (dolist (function (ignore-errors (key-nart-arg-index term argnum)))
          (add 2 :nart-arg (list argnum function) function (num-nart-arg-index term argnum function))))
      ;; extents
      (when (fort-p term)
        (add 0 :predicate-extent nil "Predicate extent" (ignore-errors (num-predicate-extent-index term)))
        (when (plusp (or (ignore-errors (num-predicate-extent-index term)) 0))
          (dolist (mt (ignore-errors (key-predicate-extent-index term)))
            (add 1 :predicate-extent (list mt) mt (ignore-errors (num-predicate-extent-index term mt)))))
        (add 0 :function-extent nil "Function extent" (ignore-errors (num-function-extent-index term)))
        ;; rules
        (rules :predicate-rule "All rules" #'num-predicate-rule-index #'key-predicate-rule-index)
        (rules :isa-rule "All isa rules" #'num-isa-rule-index #'key-isa-rule-index)
        (rules :genls-rule "All genls rules" #'num-genls-rule-index #'key-genls-rule-index)
        (rules :genl-mt-rule "All genlMt rules" #'num-genl-mt-rule-index #'key-genl-mt-rule-index))
      (add 0 :other nil "Miscellaneous" (ignore-errors (num-other-index term)))
      (when (and (fort-p term) (ignore-errors (isa? term #$Microtheory)))
        (add 0 :ist nil "Microtheory contents" (ignore-errors (num-mt-index term)))))
    (nreverse entries)))

(defun browser-index-key-text (key)
  "KEY as the comparison test writes it: c and the id for a constant, nart and
the id for a function term, the name of a keyword, a number as it is."
  (cond ((constant-p key) (format nil "c~d" (constant-internal-id key)))
        ((nart-p key) (format nil "nart~d" (nart-id key)))
        ((keywordp key) (symbol-name key))
        ((integerp key) (princ-to-string key))
        (t "naut")))

(defun browser-index-page (parameters)
  "The page, or with out=text one line for each entry: kind, keys, count."
  (let* ((term (browser-requested-term parameters))
         (entries (browser-index-entries term)))
    (if (equal (browser-parameter "out" parameters) "text")
        (values "200 OK"
                (with-output-to-string (out)
                  (loop for (nil kind keys nil count) in entries
                        do (format out "~(~a~)~{ ~a~} ~d~%" kind (mapcar #'browser-index-key-text keys) count)))
                "text/plain; charset=utf-8")
        (let ((body (make-string-output-stream))
              (term-parameters (if (constant-p term)
                                   (format nil "c=~a" (browser-url-encode (constant-name term)))
                                   (format nil "n=~d" (nart-id term)))))
          (format body "<h1>Index of <span class=cycl>~a</span></h1><p><a href=\"~a\">The term's page</a></p>~
                        <p class=mt>Every way the term is indexed, with the number of assertions at each level.</p>"
                  (browser-term-html term) (browser-term-url term))
          (loop for (depth kind keys label count) in entries
                do (format body "<div style=\"margin-left:~dem\">~a <span class=n>~:d</span></div>"
                           (* 2 depth)
                           (cond ((and (eq kind :gaf-arg) (= depth 2) (fort-p label))
                                  (format nil "<span class=cycl>~a</span> <a class=mt href=\"/gafs?~a&amp;arg=~d&amp;pred=~a\">list</a>"
                                          (browser-term-html label) term-parameters (first keys)
                                          (browser-url-encode
                                           (if (constant-p label) (constant-name label) (princ-to-string (nart-id label))))))
                                 ((stringp label)
                                  (if (zerop depth) (format nil "<b>~a</b>" label) label))
                                 (t (format nil "<span class=cycl>~a</span>" (browser-term-html label))))
                           count))
          (values "200 OK" (browser-page "Index" (get-output-stream-string body)) nil)))))

;;; A literal query by ids, as text (Cyc's browser: cb-lq, the "+" beside a
;;; predicate): the term in one argument place of a predicate, variables in
;;; the others, asked without rules. For browser-lq-test.sh.

(defun browser-id-term (text what)
  "The constant c123 or the function term nart123 that TEXT names."
  (or (ignore-errors
       (cond ((and (> (length text) 4) (string= "nart" text :end2 4))
              (find-nart-by-id (parse-integer text :start 4)))
             ((and (> (length text) 1) (char= #\c (char text 0)))
              (find-constant-by-internal-id (parse-integer text :start 1)))))
      (browser-refuse "~a is written c and an id, or nart and an id." what)))

(defun browser-lq-page (parameters)
  (let* ((term (browser-id-term (or (browser-parameter "t" parameters) "") "The term"))
         (pred (browser-id-term (or (browser-parameter "p" parameters) "") "The predicate"))
         (argnum (browser-integer (or (browser-parameter "arg" parameters) "")))
         (mt (let ((text (browser-parameter "mt" parameters)))
               (if (and text (plusp (length text))) (browser-id-term text "The microtheory") #$EverythingPSC)))
         (arity (or (ignore-errors (arity pred)) 2)))
    (unless (and (integerp arity) (<= 1 argnum arity 7))
      (browser-refuse "The predicate has no such argument place."))
    (let* ((sentence (cons pred (loop for place from 1 to arity
                                      collect (if (= place argnum)
                                                  term
                                                  (intern (format nil "?ARG~d" place) :clyc)))))
           (answers (with-api-request-lock
                      (sb-ext:with-timeout *browser-query-seconds*
                        ;; as the server's literal query answers: every
                        ;; answer however many (no productivity limit), and
                        ;; no new terms (the server gives 2 alone for
                        ;; (#$arity #$isa ?X), not the #$RelationAllExistsFn
                        ;; term as well; it does give #$ThePrototypicalDog
                        ;; for (#$isa ?X #$Dog), so indeterminate terms stay)
                        (new-cyc-query sentence mt '(:max-transformation-depth 0
                                                     :productivity-limit :positive-infinity
                                                     :new-terms-allowed? nil))))))
      (values "200 OK"
              (with-output-to-string (out)
                (let ((*print-pretty* nil))
                  (format out "~s~%~d~%" sentence (length answers))
                  (dolist (line (sort (mapcar (lambda (answer)
                                                (format nil "~{~a~^ ~}"
                                                        (mapcar (lambda (binding)
                                                                  (let ((value (cdr binding)))
                                                                    ;; a constant as c and its id, with
                                                                    ;; its name; anything else as x
                                                                    (if (constant-p value)
                                                                        (format nil "c~d ~a" (constant-internal-id value)
                                                                                (constant-name value))
                                                                        (format nil "x ~a"
                                                                                (substitute #\Space #\Newline
                                                                                            (substitute #\Space #\Return
                                                                                                        (prin1-to-string value)))))))
                                                                answer)))
                                              answers)
                                      #'string<))
                    (write-line line out))))
              "text/plain; charset=utf-8"))))

;;; The list of tools

(defun browser-tools-page ()
  (browser-page
   "Tools"
   (format nil "<h1>Browser tools</h1><table>~{<tr><td><a href=\"~a\">~a</a></td><td>~a</td></tr>~}</table>~
                <p class=mt>Not here, on purpose: a SubL interactor and the loading of ~
                transcript, partition and API files, which would let a web page run Lisp or ~
                read files; logins and passwords.</p>"
           (list "/alpha" "Alphabetical index" "Every constant, in order of name."
                 "/edit" "Assert, create, rename, merge, kill" "The forms that change the KB."
                 "/compose" "Compose KE text" "A batch of changes written as KE text."
                 "/hypothesize" "Hypothesize" "What if a sentence were true: constants for its variables, and the sentence asserted."
                 "/toe" "Template-based entry" "The answers of a query put through a template: a batch of asserts, unasserts, blasts or kills."
                 "/system" "System" "What is running: counts, journal, extensions."
                 "/sources" "Sources outside the KB" "The tables attached to Clyc (the SKSI extension): where their rows come from and what they say."
                 "/inference" "Inference tree" "A question asked, and the problems, tactics and proofs the inference made of it."
                 "/sentence" "Examine a sentence" "Any sentence: its English, whether it is well formed, where it is asserted, whether it is true."
                 "/find" "Find assertion" "The assertions that say exactly a given sentence."
                 "/hb" "Hierarchy browser" "What is above and below a term by any binary predicate, to a chosen height and depth."
                 "/history" "History" "The terms, assertions and sentences looked at since the browser started."
                 "/overlap" "Index overlap" "The assertions that mention all of several terms."
                 "/query" "Query" "Ask a sentence, with rule depth and reasons."
                 "/journal" "Changes" "What has been changed, from the journal."
                 "/wff" "WFF check" "Whether a sentence is well formed, and why not."
                 "/when" "Display by date" "The assertions or constants made between two days, by anyone or by one cyclist."
                 "/options" "Options" "How much the pages show, and how long a query may take."))))

;;; The pages of this file, by path. Called by BROWSER-DISPATCH for a path it
;;; does not know itself.

(defun browser-tools-dispatch (http-method path parameters)
  (cond ((string= path "/tools") (values "200 OK" (browser-tools-page)))
        ((string= path "/alpha") (values "200 OK" (browser-alpha-page parameters)))
        ((string= path "/complete") (browser-complete parameters))
        ((string= path "/history") (values "200 OK" (browser-history-page http-method parameters)))
        ((string= path "/find") (values "200 OK" (with-browser-kb (browser-find-page parameters))))
        ((string= path "/wff") (values "200 OK" (with-browser-kb (browser-wff-page parameters))))
        ((string= path "/create") (values "200 OK" (with-browser-kb (browser-create-page parameters))))
        ((string= path "/similar") (values "200 OK" (with-browser-kb (browser-similar-page parameters))))
        ((string= path "/hb") (values "200 OK" (with-browser-kb (browser-hb-page parameters))))
        ((string= path "/inherited") (values "200 OK" (with-browser-kb (browser-inherited-page parameters))))
        ((string= path "/chronology") (values "200 OK" (with-browser-kb (browser-chronology-page parameters))))
        ((string= path "/when") (values "200 OK" (with-browser-kb (browser-when-page parameters))))
        ((string= path "/compose") (values "200 OK" (browser-compose-page http-method parameters)))
        ((string= path "/applicable") (values "200 OK" (with-browser-kb (browser-applicable-page parameters))))
        ((string= path "/justify") (values "200 OK" (with-browser-kb (browser-justify-page parameters))))
        ((string= path "/recreate") (values "200 OK" (with-browser-kb (browser-recreate-page parameters))))
        ((string= path "/options") (values "200 OK" (browser-options-page http-method parameters)))
        ((string= path "/hypothesize") (values "200 OK" (browser-hypothesize-page http-method parameters)))
        ((string= path "/toe") (values "200 OK" (browser-toe-page http-method parameters)))
        ((string= path "/system") (values "200 OK" (browser-system-page)))
        ((string= path "/sources") (values "200 OK" (browser-sksi-sources-page)))
        ((string= path "/similarity") (values "200 OK" (with-browser-kb (browser-similarity-page parameters))))
        ((string= path "/sentence") (values "200 OK" (with-browser-kb (browser-sentence-page parameters))))
        ((string= path "/describe") (values "200 OK" (with-browser-kb (browser-describe-page parameters))))
        ((string= path "/diagnose") (values "200 OK" (with-browser-kb (browser-diagnose-page parameters))))
        ((string= path "/doc") (values "200 OK" (with-browser-kb (browser-doc-page parameters))))
        ((string= path "/facets") (values "200 OK" (with-browser-kb (browser-facets-page parameters))))
        ((string= path "/inference") (values "200 OK" (with-browser-kb (browser-inference-page parameters))))
        ((string= path "/index")
         (multiple-value-bind (status content type) (with-browser-kb (browser-index-page parameters))
           (if type (values status content type) (values status content))))
        ((string= path "/lq") (with-browser-kb (browser-lq-page parameters)))
        ((string= path "/overlap") (values "200 OK" (with-browser-kb (browser-overlap-page parameters))))
        (t (values "404 Not Found" (browser-page "Not found" "<p>No such page.</p>")))))

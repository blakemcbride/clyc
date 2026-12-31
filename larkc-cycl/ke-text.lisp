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

;;; [Clyc] NEW, not a port: LarKC did not ship Cyc's KE Text code. Written
;;; from the description of the format in the OpenCyc documentation
;;; (cycdoc/ref/ke-file.html, "KE Text") and the help page of the browser's
;;; Compose tool (cycdoc/help/ke-compose.html).
;;;
;;; KE Text is a plain text way to write a batch of changes:
;;;
;;;   Constant: Goolsbey.
;;;   In Mt: HumanActivitiesMt.
;;;   isa: HumanCyclist ElectricalEngineer.
;;;   comment: "A member of the technical board.".
;;;   F: (likesAsFriend Goolsbey Siegel).
;;;
;;; An expression is DIRECTIVE: OBJECT ... and ends with a period. The
;;; reserved words are Constant, In Mt, Default Mt, Truth Value (TV),
;;; Direction (D), Formula (F, EL), Enter, Delete, Rename and Kill; any other
;;; directive is a predicate, whose first argument is the current constant.
;;; Constant names need no #$. A semicolon starts a comment.
;;;
;;; The text is taken apart by the code below and never handed to the Lisp
;;; reader, so nothing in it can be evaluated.

(defstruct (ke-text-unknown (:constructor make-ke-text-unknown (name)))
  "A name in a KE text that is no constant of the KB."
  name)

(define-condition ke-text-error (error)
  ((text :initarg :text :reader ke-text-error-text))
  (:report (lambda (condition stream)
             (write-string (ke-text-error-text condition) stream))))

(defun ke-text-fail (control &rest arguments)
  (error 'ke-text-error :text (apply #'format nil control arguments)))

;;; Taking the text apart

(defun ke-text-strip-comments (text)
  "TEXT without what follows a semicolon on a line, outside strings."
  (with-output-to-string (out)
    (let ((in-string? nil) (in-comment? nil) (escaped? nil))
      (loop for c across text
            do (cond (in-comment?
                      (when (char= c #\Newline)
                        (setf in-comment? nil)
                        (write-char c out)))
                     (in-string?
                      (write-char c out)
                      (cond (escaped? (setf escaped? nil))
                            ((char= c #\\) (setf escaped? t))
                            ((char= c #\") (setf in-string? nil))))
                     ((char= c #\;) (setf in-comment? t))
                     (t (when (char= c #\") (setf in-string? t))
                        (write-char c out)))))))

(defun ke-text-whitespace? (c)
  (member c '(#\Space #\Tab #\Newline #\Return #\Page)))

(defun ke-text-expressions (text)
  "The expressions of TEXT, each without its closing period. A period ends an
expression when it is outside strings and parentheses and white space or the
end of the text follows it."
  (let ((expressions nil) (start 0) (depth 0) (in-string? nil) (escaped? nil)
        (length (length text)))
    (dotimes (i length)
      (let ((c (char text i)))
        (cond (in-string?
               (cond (escaped? (setf escaped? nil))
                     ((char= c #\\) (setf escaped? t))
                     ((char= c #\") (setf in-string? nil))))
              ((char= c #\") (setf in-string? t))
              ((char= c #\() (incf depth))
              ((char= c #\)) (decf depth)
               (when (minusp depth) (ke-text-fail "There is a right parenthesis too many.")))
              ((and (char= c #\.) (zerop depth)
                    (or (= (1+ i) length) (ke-text-whitespace? (char text (1+ i)))))
               (push (subseq text start i) expressions)
               (setf start (1+ i))))))
    (when in-string? (ke-text-fail "A string is not closed."))
    (unless (zerop depth) (ke-text-fail "A parenthesis is not closed."))
    (let ((rest (string-trim '(#\Space #\Tab #\Newline #\Return #\Page) (subseq text start))))
      (when (plusp (length rest))
        (ke-text-fail "The last expression has no period: ~a" (ke-text-clip rest))))
    (remove "" (mapcar (lambda (e) (string-trim '(#\Space #\Tab #\Newline #\Return #\Page) e))
                       (nreverse expressions))
            :test #'string=)))

(defun ke-text-clip (string)
  (if (> (length string) 70) (concatenate 'string (subseq string 0 70) "...") string))

(defun ke-text-split-directive (expression)
  "The directive of EXPRESSION and the text after its colon; the second is NIL
when there is no colon (Enter, Delete)."
  (let ((colon (loop for i from 0 below (length expression)
                     for c = (char expression i)
                     do (cond ((char= c #\:) (return i))
                              ((member c '(#\( #\" #\?)) (return nil))))))
    (if colon
        (values (string-trim " " (subseq expression 0 colon)) (subseq expression (1+ colon)))
        (values (string-trim " " expression) nil))))

;;; Reading the data objects. No Lisp reader: a token is a string, a number,
;;; a variable, a keyword, a quoted symbol or a constant name.

(defun ke-text-number (token)
  "The number TOKEN writes, or NIL."
  (let ((length (length token)))
    (and (plusp length)
         (let ((start (if (member (char token 0) '(#\- #\+)) 1 0)))
           (and (< start length)
                (digit-char-p (char token (if (and (< (1+ start) length) (char= (char token start) #\.))
                                              (1+ start)
                                              start)))
                (<= (count #\. token) 1)
                (every (lambda (c) (or (digit-char-p c) (char= c #\.))) (subseq token start))
                (not (char= (char token (1- length)) #\.))
                (if (find #\. token)
                    (let* ((point (position #\. token))
                           (whole (subseq token start point))
                           (fraction (subseq token (1+ point)))
                           (value (+ (if (string= whole "") 0 (parse-integer whole))
                                     (/ (parse-integer fraction) (expt 10 (length fraction))))))
                      (coerce (if (char= (char token 0) #\-) (- value) value) 'double-float))
                    (parse-integer token)))))))

(defun ke-text-atom (token)
  (cond ((ke-text-number token))
        ((char= (char token 0) #\?)
         (unless (and (> (length token) 1)
                      (every (lambda (c) (or (alphanumericp c) (find c "-_?"))) token))
           (ke-text-fail "~a is not a variable." token))
         (intern (string-upcase token) :clyc))
        ((char= (char token 0) #\:)
         (unless (and (> (length token) 1)
                      (every (lambda (c) (or (alphanumericp c) (find c "-_?*"))) (subseq token 1)))
           (ke-text-fail "~a is not a keyword." token))
         (intern (string-upcase (subseq token 1)) :keyword))
        ((char= (char token 0) #\')
         (unless (and (> (length token) 1)
                      (every (lambda (c) (or (alphanumericp c) (find c "-_?*"))) (subseq token 1)))
           (ke-text-fail "~a is not a symbol." token))
         (intern (string-upcase (subseq token 1)) :clyc))
        (t
         (let ((name (if (and (> (length token) 2) (string= "#$" token :end2 2)) (subseq token 2) token)))
           (or (find-constant name)
               (progn
                 (unless (valid-constant-name-p name)
                   (ke-text-fail "~a is not a constant name." name))
                 (make-ke-text-unknown name)))))))

(defun ke-text-read-objects (text)
  "The data objects written in TEXT, in order."
  (let ((position 0) (length (length text)))
    (labels ((skip ()
               (loop while (and (< position length) (ke-text-whitespace? (char text position)))
                     do (incf position)))
             (read-string ()
               (incf position)
               (with-output-to-string (out)
                 (loop
                   (when (>= position length) (ke-text-fail "A string is not closed."))
                   (let ((c (char text position)))
                     (incf position)
                     (cond ((char= c #\\)
                            (when (>= position length) (ke-text-fail "A string is not closed."))
                            (write-char (char text position) out)
                            (incf position))
                           ((char= c #\") (return))
                           (t (write-char c out)))))))
             (read-list ()
               (incf position)
               (let ((items nil))
                 (loop
                   (skip)
                   (when (>= position length) (ke-text-fail "A parenthesis is not closed."))
                   (when (char= (char text position) #\))
                     (incf position)
                     (return (nreverse items)))
                   (push (read-object) items))))
             (read-object ()
               (skip)
               (let ((c (char text position)))
                 (cond ((char= c #\() (read-list))
                       ((char= c #\") (read-string))
                       ((char= c #\)) (ke-text-fail "There is a right parenthesis too many."))
                       (t (let ((end (or (position-if (lambda (x) (or (ke-text-whitespace? x) (find x "()\"")))
                                                      text :start position)
                                         length)))
                            (prog1 (ke-text-atom (subseq text position end))
                              (setf position end))))))))
      (let ((objects nil))
        (loop
          (skip)
          (when (>= position length) (return (nreverse objects)))
          (push (read-object) objects))))))

(defun ke-text-unknown-names (object)
  (let ((names nil))
    (labels ((walk (x)
               (cond ((ke-text-unknown-p x) (pushnew (ke-text-unknown-name x) names :test #'string=))
                     ((consp x) (walk (car x)) (walk (cdr x))))))
      (walk object))
    (nreverse names)))

;;; From expressions to operations

(defun ke-text-has-variable? (object)
  (cond ((consp object) (or (ke-text-has-variable? (car object)) (ke-text-has-variable? (cdr object))))
        ((and object (symbolp object) (not (keywordp object)))
         (let ((name (symbol-name object)))
           (and (plusp (length name)) (char= #\? (char name 0)))))
        (t nil)))

(defun ke-text-reserved-word (directive)
  "The keyword of the reserved word DIRECTIVE is, or NIL for a predicate."
  (let ((name (remove #\Space (string-downcase directive))))
    (cond ((string= name "constant") :constant)
          ((string= name "inmt") :in-mt)
          ((string= name "defaultmt") :default-mt)
          ((member name '("truthvalue" "tv") :test #'string=) :truth-value)
          ((member name '("direction" "d") :test #'string=) :direction)
          ((member name '("formula" "f" "el") :test #'string=) :formula)
          ((string= name "enter") :enter)
          ((string= name "delete") :delete)
          ((string= name "rename") :rename)
          ((string= name "kill") :kill))))

(defun ke-text-setting (text allowed what)
  "The keyword the word TEXT stands for (:monotonic or monotonic)."
  (let* ((word (string-trim '(#\Space #\Tab #\Newline #\Return #\:) text))
         (keyword (find word allowed :test #'string-equal :key #'symbol-name)))
    (unless keyword
      (ke-text-fail "~a must be one of ~{~(~a~)~^, ~}." what allowed))
    keyword))

(defun ke-text-operations (text)
  "The operations TEXT asks for, in order, and the names in it that are no
constants. An operation is (:assert SENTENCE MT STRENGTH DIRECTION SOURCE),
(:unassert SENTENCE MT SOURCE), (:rename CONSTANT NAME SOURCE), (:kill CONSTANT
SOURCE) or (:constant NAME SOURCE); SOURCE is the expression as written. While
a name is unknown the operations are not to be carried out."
  (let ((operations nil)
        (unknown nil)
        (current nil)
        (mt #$BaseKB)
        (default-mt? nil)
        (truth :unknown)
        (direction :unknown)
        (mode :enter)
        ;; names a Rename earlier in the text gives: constants by the time
        ;; the later expressions are carried out
        (coming nil))
    (flet ((note-unknown (object)
             (dolist (name (ke-text-unknown-names object))
               (unless (member name coming :test #'string=)
                 (pushnew name unknown :test #'string=))))
           (one-object (objects directive)
             (unless (= 1 (length objects))
               (ke-text-fail "~a takes exactly one object." directive))
             (first objects))
           (entry (sentence source)
             (let ((strength (cond ((member truth '(:default :monotonic)) truth)
                                   ((and (consp sentence) (fort-p (first sentence))
                                         (ignore-errors (isa? (first sentence) #$DefaultMonotonicPredicate)))
                                    :monotonic)
                                   (t :default)))
                   (the-direction (cond ((member direction '(:forward :backward)) direction)
                                        ((and (consp sentence) (fort-p (first sentence))
                                              (not (member (first sentence)
                                                           (list #$implies #$and #$or #$not #$forAll
                                                                 #$thereExists #$equiv #$xor)))
                                              (not (ke-text-has-variable? sentence)))
                                         :forward)
                                        (t :backward))))
               (push (if (eq mode :enter)
                         (list :assert sentence mt strength the-direction source)
                         (list :unassert sentence mt source))
                     operations)
               (setf truth :unknown direction :unknown))))
      (dolist (expression (ke-text-expressions (ke-text-strip-comments text)))
        (multiple-value-bind (directive data) (ke-text-split-directive expression)
          (let ((word (ke-text-reserved-word directive))
                (source (ke-text-clip (substitute #\Space #\Newline expression))))
            (cond ((and (null data) (member word '(:enter :delete)))
                   (setf mode word))
                  ((null data)
                   (ke-text-fail "This expression has no directive and colon: ~a" source))
                  ;; a setting is a word, with or without its colon, and no constant
                  ((eq word :truth-value)
                   (setf truth (ke-text-setting data '(:default :monotonic :unknown) "A truth value")))
                  ((eq word :direction)
                   (setf direction (ke-text-setting data '(:forward :backward :unknown) "A direction")))
                  (t
                   (let ((objects (ke-text-read-objects data)))
                     (note-unknown objects)
                     (ecase word
                       (:constant
                        (let ((object (one-object objects "Constant")))
                          (unless (or (constant-p object) (ke-text-unknown-p object))
                            (ke-text-fail "Constant: takes the name of a constant."))
                          (setf current object truth :unknown direction :unknown)
                          (unless default-mt? (setf mt #$BaseKB))
                          (when (ke-text-unknown-p object)
                            (push (list :constant (ke-text-unknown-name object) source) operations))))
                       ((:in-mt :default-mt)
                        (setf mt (one-object objects directive))
                        (setf default-mt? (eq word :default-mt)))
                       (:formula
                        (let ((formula (one-object objects directive)))
                          (unless (consp formula) (ke-text-fail "F: takes a formula in parentheses."))
                          (entry formula source)))
                       ((:enter :delete)
                        (ke-text-fail "~a is followed by a period, not a colon." directive))
                       (:rename
                        (unless (and (= 2 (length objects)) (stringp (second objects)))
                          (ke-text-fail "Rename: takes a constant and its new name in double quotes."))
                        (push (second objects) coming)
                        (push (list :rename (first objects) (second objects) source) operations))
                       (:kill
                        (push (list :kill (one-object objects directive) source) operations))
                       ((nil)
                        ;; a predicate directive
                        (unless current
                          (ke-text-fail "~a: comes before any Constant: directive." directive))
                        (let* ((pred (ke-text-atom directive))
                               (arity (and (fort-p pred) (ignore-errors (arity pred)))))
                          (note-unknown pred)
                          (when (null objects)
                            (ke-text-fail "~a: has nothing after the colon." directive))
                          (let ((saved-truth truth) (saved-direction direction))
                            (dolist (object objects)
                              ;; one directive may make several assertions, all
                              ;; with the settings that stand before it
                              (setf truth saved-truth direction saved-direction)
                              (entry (if (and (integerp arity) (> arity 2))
                                         (progn
                                           (unless (consp object)
                                             (ke-text-fail "~a takes ~d arguments: write each set after the first in parentheses."
                                                           directive arity))
                                           (list* pred current object))
                                         (list pred current object))
                                     source)))))))))))))
    (values (nreverse operations) (nreverse unknown))))

;;; Carrying the operations out

(defun ke-text-resolve (object)
  "OBJECT with each name that was unknown when the text was read replaced by
the constant of that name, which an earlier operation has made."
  (cond ((ke-text-unknown-p object)
         (or (find-constant (ke-text-unknown-name object))
             (ke-text-fail "There is no constant named ~a." (ke-text-unknown-name object))))
        ((consp object)
         (cons (ke-text-resolve (car object)) (ke-text-resolve (cdr object))))
        (t object)))

(defun ke-text-eval (text &key create-constants? check-existing?)
  "Carry out the KE text TEXT. Returns a list of (STATUS SOURCE MESSAGE): STATUS
is :done, :refused, :there (already in the KB, with CHECK-EXISTING?) or :error.
When the text names constants the KB lacks, nothing is done and the one
element (:unknown NAMES) comes back, unless CREATE-CONSTANTS? is true: then
they are created first. A fault in the text signals KE-TEXT-ERROR before
anything is changed."
  (multiple-value-bind (operations unknown) (ke-text-operations text)
    (when unknown
      (unless create-constants?
        (return-from ke-text-eval (list (list :unknown unknown))))
      (let ((made nil))
        (dolist (name unknown)
          (unless (find-constant name)
            (cyc-create-new-ephemeral name)
            (push name made)))
        ;; read again, now that every name is a constant
        (multiple-value-setq (operations unknown) (ke-text-operations text))
        (when unknown
          (ke-text-fail "These names could not be made constants: ~{~a~^, ~}" unknown))
        (return-from ke-text-eval
          (append (mapcar (lambda (name) (list :done (format nil "Constant: ~a" name) "created"))
                          (nreverse made))
                  (ke-text-run operations check-existing?)))))
    (ke-text-run operations check-existing?)))

(defun ke-text-run (operations check-existing?)
  (let ((results nil))
    (dolist (operation operations)
      (push
       (handler-case
           (ecase (first (setf operation
                               (cons (first operation)
                                     (append (ke-text-resolve (butlast (rest operation)))
                                             (last operation)))))
             (:constant
              (destructuring-bind (name source) (rest operation)
                (declare (ignore name))
                (list :done source "is a constant")))
             (:assert
              (destructuring-bind (sentence mt strength direction source) (rest operation)
                (cond ((and check-existing? (ignore-errors (find-assertion-cycl sentence mt)))
                       (list :there source "already in the KB"))
                      ((cyc-assert sentence mt (list :strength strength :direction direction))
                       ;; stamped with the cyclist, when one is set
                       (browser-stamp sentence mt)
                       (list :done source (format nil "asserted ~(~a, ~a~)" strength direction)))
                      (t (list :refused source "the KB did not accept it")))))
             (:unassert
              (destructuring-bind (sentence mt source) (rest operation)
                (if (cyc-unassert sentence mt)
                    (list :done source "unasserted")
                    (list :refused source "not unasserted (it may not be in the KB)"))))
             (:rename
              (destructuring-bind (constant name source) (rest operation)
                (cond ((not (constant-p constant)) (list :refused source "no such constant"))
                      ((not (valid-constant-name-p name)) (list :refused source "not a valid constant name"))
                      ((find-constant name) (list :refused source "a constant of that name exists already"))
                      (t (cyc-rename constant name) (list :done source "renamed")))))
             (:kill
              (destructuring-bind (constant source) (rest operation)
                (cond ((not (constant-p constant)) (list :refused source "no such constant"))
                      (t (cyc-kill constant) (list :done source "killed"))))))
         (error (e)
           (list :error (first (last operation)) (substitute #\Space #\Newline (princ-to-string e)))))
       results))
    (nreverse results)))

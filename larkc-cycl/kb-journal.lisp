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

;;; [Clyc] A journal of KB changes. NEW; nothing here is ported.
;;;
;;; The engine can load a KB dump but cannot yet write one, so a change made
;;; with CYC-CREATE, CYC-ASSERT, CYC-UNASSERT or CYC-KILL would be lost when
;;; the image exits. With a journal open, each such top-level call that
;;; succeeds is appended to a text file as one form, and REPLAY-KB-JOURNAL
;;; applies the forms again to a freshly loaded KB. Cyc's own transcripts do
;;; the same job; their code is not in LarKC.
;;;
;;; Only top-level calls are written: a change made inside another (a NART made
;;; by an assert, a forward conclusion, the dependents removed by a kill)
;;; happens again by itself on replay. Terms are written in EL, so a NART is
;;; written as its formula. A sentence that mentions an assertion as a term
;;; cannot be written and is reported.
;;;
;;; Forms:
;;;   (:create "Name" "guid")
;;;   (:assert <sentence> <mt> <strength> <direction>)
;;;   (:unassert <sentence> <mt>)
;;;   (:kill <term>)
;;;   (:rename "OldName" "NewName")
;;;   (:timestamp <sentence> <mt> <cyclist> <date> <purpose> <second>)
;;;   (:merge <term that goes> <term that is kept>)
;;;   (:rewrite <term> <term>)
;;;   (:remove-all <sentence> <mt>)
;;;   (:add-argument <sentence> ((<sentence> <mt>) ...) <mt> <properties>)
;;;   (:remove-argument <sentence> ((<sentence> <mt>) ...) <mt>)

(defvar *kb-journal-file* nil
  "The pathname the journal is appended to, or NIL when no journal is open.")

(defvar *kb-journal-depth* 0
  "How many journalled operations are in progress; only the outermost is written.")

(defvar *kb-journal-replaying?* nil)

(defun open-kb-journal (file)
  "Append KB changes to FILE from now on. Returns the pathname."
  (setf *kb-journal-file* (pathname file))
  (with-open-file (stream *kb-journal-file* :direction :output
                                             :if-exists :append
                                             :if-does-not-exist :create
                                             ;; [Clyc] always UTF-8, whatever the locale
                                             :external-format :utf-8)
    (declare (ignorable stream)))
  *kb-journal-file*)

(defun close-kb-journal ()
  (setf *kb-journal-file* nil))

(defun kb-journal-term (object)
  "OBJECT with every NART written out as its formula."
  (let ((expanded (nart-expand object)))
    (when (tree-find-if #'assertion-p expanded)
      (error "A term that mentions an assertion cannot be written to the journal: ~s" expanded))
    expanded))

(defun kb-journal-write (form)
  (when (and *kb-journal-file*
             (not *kb-journal-replaying?*))
    (with-open-file (stream *kb-journal-file* :direction :output
                                               :if-exists :append
                                               :if-does-not-exist :create
                                             ;; [Clyc] always UTF-8, whatever the locale
                                             :external-format :utf-8)
      (let ((*package* (find-package :clyc))
            (*print-readably* nil)
            (*print-circle* nil)
            (*print-length* nil)
            (*print-level* nil)
            (*print-pretty* nil))
        (prin1 form stream)
        (terpri stream))))
  form)

(defmacro with-kb-journal-entry ((result-var form-when-successful) &body body)
  "Run BODY, which sets RESULT-VAR. When this is the outermost journalled
operation and RESULT-VAR ends up true, write FORM-WHEN-SUCCESSFUL."
  `(let ((,result-var nil))
     (let ((*kb-journal-depth* (1+ *kb-journal-depth*)))
       ,@body)
     (when (and ,result-var
                (zerop *kb-journal-depth*)
                *kb-journal-file*
                (not *kb-journal-replaying?*))
       (handler-case (let ((form ,form-when-successful))
                       ;; (no entry when the form is NIL)
                       (when form (kb-journal-write form)))
         (error (e)
           (warn "KB change not written to the journal: ~a" e))))
     ,result-var))

(defun kb-journal-read-entry (stream)
  "[Clyc] The next entry of a journal, :EOF at its end, :EOF-IN-ENTRY when the
file ends inside an entry, :UNREADABLE for a line that is no entry (the rest
of that line is passed over). Text is read with *READ-EVAL* off."
  (let ((*read-eval* nil)
        (*package* (find-package :clyc)))
    (handler-case (read stream nil :eof)
      (end-of-file () :eof-in-entry)
      (error () (read-line stream nil nil) :unreadable))))

(defun replay-kb-journal (file &optional (skip 0))
  "Apply the changes recorded in FILE, leaving out the first SKIP entries.
Returns the number applied and the number that failed."
  (let ((applied 0)
        (failed 0)
        (seen 0)
        (*kb-journal-replaying?* t)
        ;; [Clyc] 2026-12-30: the journal is text, and text is read with
        ;; *READ-EVAL* off. It was on: a #. form in the file ran.
        (*read-eval* nil)
        (*package* (find-package :clyc)))
    (with-open-file (stream file :direction :input :if-does-not-exist nil
                                 :external-format :utf-8)
      (when stream
        ;; [Clyc] 2026-12-30: an entry that cannot be read (a line cut off
        ;; when the image died, a stray parenthesis, a #. form) is counted as
        ;; failed and the replay goes on with the next line. The reader's
        ;; error ended the whole replay, and with it the start of Clyc.
        (loop for form = (kb-journal-read-entry stream)
              until (eq form :eof)
              do (incf seen)
                 (when (> seen skip)
                   (if (and (consp form) (ignore-errors (kb-journal-apply form)))
                       (incf applied)
                       (progn
                         (incf failed)
                         (warn "Journal entry not applied: ~s" form))))
                 (when (eq form :eof-in-entry) (return)))))
    (values applied failed)))

(defun kb-journal-apply (form)
  (destructuring-bind (operation &rest args) form
    (ecase operation
      (:create
       (destructuring-bind (name guid-string) args
         (or (find-constant name)
             (cyc-create name (string-to-guid guid-string)))))
      (:assert
       (destructuring-bind (sentence mt strength direction) args
         (cyc-assert sentence mt (append (list :strength strength)
                                         (when direction (list :direction direction))))))
      (:unassert
       (destructuring-bind (sentence mt) args
         (cyc-unassert sentence mt)))
      (:rename
       (destructuring-bind (old-name new-name) args
         (let ((constant (find-constant old-name)))
           (or (and (null constant) (find-constant new-name))
               (and constant (cyc-rename constant new-name))))))
      (:merge
       (destructuring-bind (going kept) args
         (let ((going-fort (if (consp going) (find-nart going) going))
               (kept-fort (if (consp kept) (find-nart kept) kept)))
           (and going-fort kept-fort
                (fort-p going-fort) (fort-p kept-fort)
                (valid-fort? going-fort) (valid-fort? kept-fort)
                (cyc-merge going-fort kept-fort)))))
      (:rewrite
       (destructuring-bind (from to) args
         (let ((from-fort (if (consp from) (find-nart from) from))
               (to-fort (if (consp to) (find-nart to) to)))
           (and from-fort to-fort (fort-p from-fort) (fort-p to-fort)
                (cyc-rewrite from-fort to-fort)))))
      (:remove-all
       (destructuring-bind (sentence mt) args
         (cyc-remove-all-arguments sentence mt)))
      (:add-argument
       (destructuring-bind (sentence supports mt properties) args
         (let ((assertions (mapcar (lambda (pair) (find-assertion-cycl (first pair) (second pair)))
                                   supports)))
           (and (every #'assertion-p assertions)
                (cyc-add-argument sentence assertions mt properties)))))
      (:remove-argument
       (destructuring-bind (sentence supports mt) args
         (let ((assertions (mapcar (lambda (pair) (find-assertion-cycl (first pair) (second pair)))
                                   supports)))
           (and (every #'assertion-p assertions)
                (cyc-remove-argument sentence assertions mt)))))
      ;; [Clyc] NEW 2026-12-31: who asserted a sentence and when
      (:timestamp
       (destructuring-bind (sentence mt cyclist date why second) args
         (let ((assertions (find-kb-assertions sentence mt)))
           (dolist (assertion assertions)
             (when (and (asserted-assertion? assertion)
                        (not (asserted-assertion-timestamped? assertion)))
               (timestamp-asserted-assertion assertion cyclist date why second)))
           (and assertions t))))
      (:recreate
       (destructuring-bind (name) args
         (let ((constant (find-constant name)))
           (and constant (cyc-recreate constant)))))
      (:kill
       (destructuring-bind (term) args
         (let ((fort (if (consp term) (find-nart term) term)))
           (or (not (and fort (fort-p fort) (valid-fort? fort)))
               (cyc-kill fort))))))))

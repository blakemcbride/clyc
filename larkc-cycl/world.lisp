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

;;; [Clyc] Saving the running system as a world. NEW; nothing here is ported.
;;;
;;; Cyc keeps its state as a memory image, the world, and so does this: a world
;;; is an SBCL core that holds the engine and the whole KB as it stands, and
;;; starts in a few seconds. It is a snapshot, not the record. The record of
;;; changes is the journal (kb-journal.lisp); the world remembers how many
;;; journal entries it already contains, so that only later ones are replayed
;;; on top of it. A world is tied to the compiled code inside it, so after a
;;; change to the source it is thrown away and rebuilt from the KB dump and
;;; the whole journal.
;;;
;;; Most KB content is read on demand from the dump files through file vectors,
;;; and what has not been touched may be dropped from memory again. A world
;;; therefore still needs the dump directory it was loaded from, unchanged.
;;; The open files cannot live in an image, so they are closed before the save
;;; and opened again when the world starts.

(defvar *world-file-vectors* nil
  "A list of (FVECTOR DATA-PATHNAME INDEX-PATHNAME) to reopen when a world starts.")

(defvar *world-journal-entries* 0
  "How many entries of the journal this image already contains.")

(defvar *world-saved-at* nil
  "The universal time at which this world was saved, or NIL in an image that is not a world.")

(defun world-all-file-vectors ()
  (let ((result nil))
    (sb-vm:map-allocated-objects
     (lambda (object type size)
       (declare (ignore type size))
       (when (fvector-p object)
         (push object result)))
     :all)
    result))

(defun world-close-file-vectors ()
  (setf *world-file-vectors* nil)
  (dolist (fvector (world-all-file-vectors))
    (let ((data (fvector-data-stream fvector))
          (index (fvector-index-stream fvector)))
      (when (and (streamp data) (streamp index)
                 (open-stream-p data) (open-stream-p index))
        (push (list fvector (pathname data) (pathname index)) *world-file-vectors*)
        (close data)
        (close index))))
  (length *world-file-vectors*))

(defun world-reopen-file-vectors ()
  (dolist (entry *world-file-vectors*)
    (destructuring-bind (fvector data-path index-path) entry
      (unless (and (probe-file data-path) (probe-file index-path))
        (error "This world needs the KB dump file ~a, which is missing." data-path))
      (setf (fvector-data-stream fvector)
            (open data-path :element-type '(unsigned-byte 8) :direction :input))
      (setf (fvector-index-stream fvector)
            (open index-path :element-type '(unsigned-byte 8) :direction :input))))
  (length *world-file-vectors*))

(defun kb-journal-entry-count (file)
  "The number of forms in the journal FILE; 0 when there is none."
  (let ((count 0)
        (*package* (find-package :clyc)))
    (with-open-file (stream file :direction :input :if-does-not-exist nil :external-format :utf-8)
      (when stream
        ;; [Clyc] 2026-12-30: read as the replay reads (with *READ-EVAL*
        ;; off, an unreadable line counted as one entry), so that the count
        ;; saved with a world skips the same entries
        (loop for form = (kb-journal-read-entry stream)
              until (eq form :eof)
              do (incf count)
                 (when (eq form :eof-in-entry) (return)))))
    count))

(defvar *default-world-file* nil
  "Where SAVE-WORLD writes when called with no argument; set by the start script.")

(defun save-world (&optional (file *default-world-file*))
  "Save the running system to FILE as a world and exit. Changes made through
the open journal are counted as contained in it."
  (unless file
    (error "SAVE-WORLD needs a file name."))
  (let ((journal *kb-journal-file*))
    (setf *world-journal-entries*
          (if journal
              (kb-journal-entry-count journal)
              *world-journal-entries*)))
  ;; [Clyc] EXTENSION :sksi: a world holds no database connection and no password
  (when (fboundp 'sksi-before-save-world)
    (funcall 'sksi-before-save-world))
  (setf *world-saved-at* (get-universal-time))
  ;; [Clyc] beside the world, which groups of extensions it holds and which
  ;; are the default: the start script reads this before it starts a world
  (with-open-file (stream (format nil "~a.extensions" file) :direction :output
                                                            :if-exists :supersede)
    (format stream "loaded=~a~%default=~a~%"
            (clyc-extensions-string *clyc-loaded-extensions*)
            (clyc-extensions-string *clyc-default-extensions*)))
  (world-close-file-vectors)
  (pushnew 'world-reopen-file-vectors sb-ext:*init-hooks*)
  (format t "~&;;; saving world to ~a (~d journal entr~:@p included) ...~%"
          file *world-journal-entries* *world-journal-entries*)
  (finish-output)
  (sb-ext:save-lisp-and-die file))

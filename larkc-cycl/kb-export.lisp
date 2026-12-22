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

;;; [Clyc] Writing the KB out as text. NEW. EXPORT-KB-TEXT writes every
;;; assertion of the running KB, changes included, as one KE-ASSERT form to a
;;; line: the sentence in EL (a false assertion as a #$not), the
;;; microtheory, the strength and the direction. It is the same shape as
;;; the file cfasl-sexpr.lisp makes from a dump directory, and for an
;;; unchanged KB the two files are the same line for line. The file is a
;;; readable record and a way to carry the KB to another program; it is not
;;; how Clyc itself keeps its state (see world.lisp and kb-journal.lisp), and
;;; loading 1.9 million forms through KE-ASSERT would take hours.

(defun export-kb-term (object)
  "OBJECT with every NART written out as its formula."
  (cond ((nart-p object) (export-kb-term (nart-hl-formula object)))
        ((consp object) (cons (export-kb-term (car object)) (export-kb-term (cdr object))))
        (t object)))

(defun export-kb-assertion-form (assertion)
  "The KE-ASSERT form for ASSERTION, or NIL if it has no formula."
  (let ((formula (ignore-errors (assertion-el-formula assertion))))
    (when formula
      (list 'ke-assert
            (list 'quote (export-kb-term formula))
            (export-kb-term (assertion-mt assertion))
            (assertion-strength assertion)
            (assertion-direction assertion)))))

(defun export-kb-text (file &key (start 0) end)
  "Write the assertions numbered START up to END (default: all) to FILE as
KE-ASSERT forms, one to a line. Returns the number written and the number
that could not be written."
  (let ((written 0)
        (skipped 0)
        ;; [Clyc] one past the highest id in use. The count is too small
        ;; once assertions have been removed and others added: the new ones
        ;; get higher ids and were left out.
        (end (or end (id-index-next-id *assertion-from-id*))))
    (with-open-file (out file :direction :output :if-exists :supersede
                              :external-format :utf-8)
      (let ((*package* (find-package :clyc))
            (*print-pretty* nil)
            (*print-circle* nil)
            (*print-length* nil)
            (*print-level* nil)
            (*print-readably* nil)
            ;; so that a double is written 0.9d0 and reads back as one
            (*read-default-float-format* 'single-float))
        (format out ";;; -*- mode: lisp; package: clyc -*-~%")
        (format out ";;; Clyc KB export: assertions ~d to ~d~%~%" start (1- end))
        (loop for id from start below end
              for assertion = (find-assertion-by-id id)
              do (if (and assertion (valid-assertion? assertion))
                     (let ((form (export-kb-assertion-form assertion)))
                       (cond (form
                              (write-string "(ke-assert '" out)
                              (prin1 (second (second form)) out)
                              (write-char #\Space out)
                              (prin1 (third form) out)
                              (format out " ~(~s ~s~))~%" (fourth form) (fifth form))
                              (incf written))
                             (t (incf skipped))))
                     (incf skipped)))))
    (values written skipped)))

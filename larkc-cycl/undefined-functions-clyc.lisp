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

;;;; [Clyc] New file, not a port. The last functions that ported code calls
;;;; and that had no definition anywhere (no body in the LarKC release, or a
;;;; SubL runtime function). Each is written from its name, its callers and
;;;; the code beside it.

(in-package :clyc)

;;; Truth values

(defun tv-p (object)
  "Is OBJECT an HL truth value?"
  (and (member object *valid-hl-truth-values*) t))

;;; Formulas and variables

(defun cycl-formula-p (object)
  "A CycL formula is a sentence or a non-atomic term."
  (and (consp object)
       (or (cycl-sentence-p object)
           (cycl-nat-p object))
       t))

(defun make-keyword-var (name)
  "The keyword variable named NAME (the twin of make-el-var)."
  (intern (string-upcase (string-left-trim ":" (string name))) :keyword))

(defun quiet-sufficient-defns-admit? (collection v-term &optional mt)
  "Does a sufficient defn of COLLECTION admit V-TERM?  No violations noted.
sufficient-defns-admit? itself was not shipped; the general test is used."
  (quiet-defns-admit? collection v-term mt))

(defun canonicalize-clause-wrt-rule-macros (clause)
  "No clause is rewritten as a rule macro: the pattern tests were not
shipped, and *express-as-rule-macro?* is NIL in any case."
  clause)

;;; Names

(defun fort-print-name (fort)
  "The name of a constant, or the printed formula of a NART."
  (cond ((constant-p fort) (constant-name fort))
        ((nart-p fort) (prin1-to-string (nart-el-formula fort)))
        (t (princ-to-string fort))))

(defun stringify-items (items &optional (accessor #'princ-to-string)
                                (separator " ") (last-separator separator))
  "The strings ACCESSOR gives for ITEMS, with SEPARATOR between them and
LAST-SEPARATOR before the last."
  (with-output-to-string (out)
    (loop for (item . more) on items
          for first? = t then nil
          do (unless first?
               (write-string (if more separator last-separator) out))
             (write-string (funcall accessor item) out))))

;;; Predicate relevance for a negated literal: an assertion about a more
;;; general predicate is the relevant one (the twins of
;;; inference-genl-predicate-of? and inference-genl-inverse-of?).

(defun inference-genl-predicate? (pred)
  (let ((inference-pred (literal-predicate *inference-literal*)))
    (and inference-pred
         (not (eq pred inference-pred))
         (cached-spec-pred? pred inference-pred))))

(defun inference-genl-inverse? (pred)
  (let ((inference-pred (literal-predicate *inference-literal*)))
    (and inference-pred
         (not (eq pred inference-pred))
         (cached-spec-inverse? pred inference-pred))))

;;; Inference

(defun inference-hypothetical-bindings (inference)
  (declare (type inference inference))
  (infrnc-hypothetical-bindings inference))

(defun abduced-term-p (object)
  "Abduction is not available, so no term is an abduced one."
  (declare (ignore object))
  nil)

(defun query-abort ()
  "Called once an inference has been aborted and its status set; there is
nothing more to undo here."
  nil)

;;; Bookkeeping facts (#$myCreator and the like): removal

(defun unassert-bookkeeping-binary-gaf-int (pred arg1 arg2)
  (let ((subindex (bookkeeping-top-level-index-lookup (bookkeeping-binary-gaf-store) pred)))
    (when (and subindex
               (equal arg2 (bookkeeping-intermediate-index-lookup subindex arg1)))
      (remhash arg1 subindex)
      t)))

(defun remove-bookkeeping-binary-gaf-indices (pred arg1 arg2)
  (when (arg2-indexed-bookkeeping-pred? pred)
    (let* ((subindex (bookkeeping-top-level-index-lookup (bookkeeping-binary-gaf-arg2-index) pred))
           (v-set (and subindex (bookkeeping-intermediate-index-lookup subindex arg2))))
      (when v-set
        (set-remove arg1 v-set)
        (when (set-empty? v-set)
          (remhash arg2 subindex)))))
  t)

(defun unassert-bookkeeping-binary-gaf (pred arg1 arg2 mt)
  "Remove the bookkeeping fact (PRED ARG1 ARG2); T when it was there."
  (when (hlmt-equal mt #$BookkeepingMt)
    (when (unassert-bookkeeping-binary-gaf-int pred arg1 arg2)
      (remove-bookkeeping-binary-gaf-indices pred arg1 arg2)
      t)))

;;; Files and other programs

(defun make-directory (path)
  (ensure-directories-exist
   (let ((name (namestring path)))
     (if (alexandria:ends-with #\/ name) name (concatenate 'string name "/"))))
  t)

(defun canonical-null-file-stream-path ()
  "/dev/null")

(defun external-processes-supported? ()
  "NIL on purpose: Clyc starts no other program, so that nothing a client of
the API servers or the browser sends can make it run one."
  nil)

(defun run-external-process (program args input output error-output)
  (declare (ignore args input output error-output))
  (error "Clyc does not run external programs (~a)." program))

;;; Start-up and shutdown pieces of the LarKC platform, which is not here

(defun initialize-larkc () nil)

(defun start-management-interface () nil)

(defun mark-local-transcript (mark)
  "Transcripts are not written (the journal records changes instead)."
  (declare (ignore mark))
  nil)

;; [Clyc] 2026-12-30, NEW. The compiler's list of undefined functions had
;; this one left: the print function of the join link data
;; (inference-worker-join.lisp) calls it, so printing such an object was an
;; error. SubL's default way to print a structure.
(defun default-struct-print-function (object stream depth)
  (declare (ignore depth))
  (print-unreadable-object (object stream :type t :identity t)))

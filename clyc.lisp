#|
  Copyright (c) 2019-2026 White Flame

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

This file derives from work covered by the following copyright
and permission notice:

  Copyright (c) 1995-2009 Cycorp Inc.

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


;;;; ================================
;;;; STARTUP

(setf *silent-progress?* t) ;this removes some printouts
(setf *dump-verbose* NIL) ;this removes some printouts


(defun clyc-init ()
  (system-code-initializations)

  (print (load-kb "src/main/resources/cyc-tiny/"))
  ;;(print (load-kb "ext/rtiny/")) ;; commented out in LarKC's startup, but can't find anything in LarKC named this
  
  ;; System parameters
  (load-system-parameters)

  ;; CycL code initializations, includes KB-dependent initializations
  (system-code-initializations)

  ;; this should be the very last step
  (setf *init-file-loaded?* t)

  (initialize-larkc)
  ;;(start-sparql-server)
  (start-management-interface))



;;;;;;;;;;;;;;;;;;;;;THE FOLLOWING ENABLES OPENCYC API;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;(define robust-enable-tcp-server (type port handler)
;  (pif (fboundp 'enable-tcp-server)
;       ;; new way
;       (ret (enable-tcp-server type port))
;       ;; old way
;       (ret (sl::start-tcp-server port handler nil))))
;
;(csetq *base-tcp-port* 3600)
;(progn
;  (print "Enabling base TCP services to port 3600")
;  (finish-output))
;
;(robust-enable-tcp-server
; :cyc-api (api-port) 'api-server-top-level)
;;; CFASL server
;(robust-enable-tcp-server
; :cfasl (cfasl-port) 'cfasl-server-top-level)




;;;; ================================
;;;; TOPLEVEL UTILITIES


(defun cyc-api-functions ()
  "Return a list of all registered Cyc API functions with their full signatures.
Each entry is a plist with keys :NAME, :TYPE (:FUNCTION or :MACRO), :ARGLIST,
:ARG-TYPES, :RETURN-TYPES, :OBSOLETE-REPLACEMENTS, and :DOC-STRING."
  (let ((result nil))
    (dolist (name *api-symbols*)
      (let ((kind (cond ((gethash name *api-predefined-macro-table*) :macro)
                        ((gethash name *api-predefined-function-table*) :function)
                        (t :unknown)))
            (arglist (get name :cyc-api-args))
            (arg-types (get name :cyc-api-arg-types))
            (return-types (get name :cyc-api-return-types))
            (replacements (get name :obsolete-cyc-api-replacements))
            (doc-string (documentation name 'function)))
        (push (list :name name
                    :type kind
                    :arglist arglist
                    :arg-types arg-types
                    :return-types return-types
                    :obsolete-replacements replacements
                    :doc-string doc-string)
              result)))
    (sort result #'string< :key (lambda (entry) (symbol-name (getf entry :name))))))

(defun format-typed-param (stream param arg-types)
  "Write PARAM to STREAM as name:type if typed, or just name if untyped.
PARAM may be a symbol, or a list like (NAME DEFAULT) for &optional params."
  (let* ((name (if (consp param) (first param) param))
         (type (second (assoc name arg-types))))
    (princ name stream)
    (when type
      (write-char #\: stream)
      (princ type stream))
    (when (and (consp param) (rest param))
      (write-char #\= stream)
      (princ (second param) stream))))

(defun print-typed-arglist (stream arglist arg-types)
  "Print ARGLIST to STREAM with param:type notation for typed parameters."
  (write-char #\( stream)
  (let ((first-p t))
    (dolist (item arglist)
      (unless first-p (write-char #\Space stream))
      (setf first-p nil)
      (if (member item '(&optional &rest &key &body &allow-other-keys))
          (princ item stream)
          (format-typed-param stream item arg-types))))
  (write-char #\) stream))

(defun print-cyc-api-functions (&optional (stream *standard-output*))
  "Print all registered Cyc API functions with their full signatures to STREAM.
Format: Function: NAME (param:type param ...) => return-types"
  (let* ((*package* (find-package :clyc))
         (entries (cyc-api-functions)))
    (format stream "~&~d Cyc API entries registered:~%~%" (length entries))
    (dolist (entry entries)
      (let ((name (getf entry :name))
            (kind (getf entry :type))
            (arglist (getf entry :arglist))
            (arg-types (getf entry :arg-types))
            (return-types (getf entry :return-types))
            (replacements (getf entry :obsolete-replacements))
            (doc-string (getf entry :doc-string)))
        (format stream "~:(~a~): ~a " kind name)
        (print-typed-arglist stream arglist arg-types)
        (when return-types
          (format stream " => ~s" return-types))
        (when replacements
          (format stream "~%  OBSOLETE, replaced by: ~s" replacements))
        (terpri stream)
        (when doc-string
          (format stream "~%  ~a~%" doc-string))
        (terpri stream)))))

;; [Clyc] NEW: the API tables as a Markdown reference (docs/api-reference.md).
(defun clyc-api-names-absent-on-server ()
  "[Clyc] The registered API names that the OpenCyc 4.0 server does not
define either (its answer to FBOUNDP of each name Clyc lacked, 2026-12-31)."
  (let ((file (merge-pathnames "tools/tests/api-absent-on-server.txt"
                               (asdf:system-source-directory :clyc))))
    (and (probe-file file)
         (with-open-file (in file)
           (loop for line = (read-line in nil) while line
                 unless (string= line "") collect (string-trim " " line))))))

(defun write-api-reference (file)
  "Write every registered Cyc API function and macro to FILE as Markdown:
its typed argument list, what it returns, whether Clyc defines it, and the
documentation string it was registered with. Returns the number written."
  (let* ((*package* (find-package :clyc))
         (*print-pretty* nil)
         (*print-case* :downcase)
         (entries (sort (copy-list (cyc-api-functions)) #'string<
                        :key (lambda (entry) (string (getf entry :name)))))
         (defined 0))
    (flet ((defined? (name)
             (and (symbolp name)
                  (or (fboundp name) (macro-function name))))
           (one-line (string)
             (string-trim " " (substitute #\Space #\Newline string))))
      (dolist (entry entries)
        (when (defined? (getf entry :name)) (incf defined)))
      (with-open-file (out file :direction :output :if-exists :supersede
                                :external-format :utf-8)
        (format out "# Cyc API reference~%~%")
        (format out "Generated by `(write-api-reference FILE)` from the API tables of the running~%")
        (format out "system; do not edit by hand. ~d names are registered and Clyc defines ~d of~%"
                (length entries) defined)
        (format out "them. A name marked *not defined* is in the tables of the original engine~%")
        (format out "but has no code here; calling it signals an undefined-function error.~%")
        (format out "*not defined, nor on the server* marks the ~d of them that the OpenCyc 4.0~%"
                (length (clyc-api-names-absent-on-server)))
        (format out "server does not define either (asked 2026-12-31; `tools/tests/api-absent-on-server.txt`).~%")
        (format out "The text under each name is the documentation string of the original.~%~%")
        (let ((letter nil))
          (dolist (entry entries)
            (let* ((name (getf entry :name))
                   (initial (char-upcase (char (string name) 0))))
              (unless (eql initial letter)
                (setf letter initial)
                (format out "## ~a~%~%" (if (alpha-char-p initial) initial "Other")))
              (format out "### `~a`~%~%" (string-downcase (string name)))
              (format out "~:(~a~)~:[, *not defined*~;~].~%~%"
                      (or (getf entry :type) :function) (defined? name))
              (format out "```lisp~%(~a" (string-downcase (string name)))
              (let ((typed (typed-arglist (getf entry :arglist) (getf entry :arg-types))))
                (when typed (format out "~{ ~s~}" typed)))
              (format out ")~@[ => ~s~]~%```~%~%" (getf entry :return-types))
              (let ((replacements (getf entry :obsolete-replacements)))
                (when replacements
                  (format out "Obsolete; use ~{`~a`~^, ~}.~%~%"
                          (mapcar (lambda (r) (string-downcase (string r)))
                                  (if (listp replacements) replacements (list replacements))))))
              (let ((doc (getf entry :doc-string)))
                (when (and (stringp doc) (plusp (length doc)))
                  (format out "~a~%~%" (one-line doc)))))))
        ;; names the API accepts that were registered without a signature
        (let ((described (make-hash-table :test #'eq))
              (others nil))
          (dolist (entry entries) (setf (gethash (getf entry :name) described) t))
          (dolist (table (list *api-predefined-function-table* *api-predefined-macro-table*
                               *api-predefined-host-function-table* *api-predefined-host-macro-table*))
            (maphash (lambda (name value)
                       (declare (ignore value))
                       (unless (gethash name described)
                         (setf (gethash name described) t)
                         (push name others)))
                     table))
          (setf others (sort others #'string< :key #'string))
          (format out "## Other names the API accepts~%~%")
          (format out "~d further names are registered as callable through the API without a~%"
                  (length others))
          (format out "signature (SubL primitives, iteration macros, and functions of the original~%")
          (format out "engine). Clyc defines ~d of them. Where Clyc's own definition has a~%"
                  (count-if #'defined? others))
          (format out "documentation string, it is given.~%~%")
          (dolist (name others)
            (let ((doc (and (defined? name) (ignore-errors (documentation name 'function)))))
              (format out "- `~a`~:[ (*not defined~:[~;, nor on the server~]*)~;~*~]~@[: ~a~]~%"
                      (string-downcase (string name)) (defined? name)
                      (member (string-downcase (string name)) (clyc-api-names-absent-on-server)
                              :test #'string=)
                      (and (stringp doc) (plusp (length doc)) (one-line doc))))))))
    (length entries)))

;; [Clyc] NEW: the inference modules of the running system as Markdown
;; (docs/hl-module-status.md), with which of them have all their code.
;; [Clyc] NEW 2026-12-31. docs/kb-hooks.md is written by this; the server's side
;; comes from tools/tests/hook-functions-server.txt, the answers of the
;; OpenCyc 4.0 server to (fboundp 'NAME) for every name.
(defparameter *kb-hook-predicate-names*
  '("afterAdding" "afterRemoving" "defnIff" "defnSufficient" "defnNecessary"
    "quotedDefnIff" "quotedDefnSufficient" "quotedDefnNecessary"
    "evaluationDefn" "expansionDefn")
  "The predicates whose second argument names a Lisp function.")

(defparameter *kb-hook-absence-notes*
  '((("CYC-EVALUATE-SUBL" "CYC-TRUE-SUBL" "CYC-FORMAT" "CYC-CONTENT-OF-FILE" "CYC-GET-FROM-HTTP-SOURCE"
      "CYC-URL-SOURCE" "GET-HTML-SOURCE-FROM-URL" "YAHOO-COUNT" "CYC-XML-VALUE-STRING")
     "left out on purpose: it would let a query run Lisp, read a file or fetch from the network")
    (("CYC-TERM-URI-FN" "STATE-OR-PROVINCE" "CYC-TIME-INTERVAL-OF-SPEC-STRING" "CYC-TRANSFORM-RELATION-TUPLES")
     "not written: the server gives no value for the examples tried (notes/kb-editing.md)")
    (("LEXICON" "SPEECH-PART" "AFFIX" "SUFFIX" "CONTRACTION" "DETERMINER" "SUB-WORD" "GEN-TEMPLATE"
      "GENERATION" "PRAGMATIC" "SEMANTIC-ASSERTION" "TINY-ICON" "WORD" "GLOSS" "PARAPHRASE" "NLTE"
      "SEM-TRANS" "TEXT-TOPIC" "RTP-")
     "keeps or reads a table of the lexicon or of English generation, which Clyc does not have")
    (("REFORMULATION") "keeps the tables of the reformulator, which is not ported")
    (("TVA-CACHE" "TRANSITIVE-VIA-ARG" "RELATION-ALL-INSTANCE" "RELATION-INSTANCE-ALL" "UNIQUELYIDENTIFIED"
      "WFF-CONSTRAINT" "UNIT-MULTIPLICATION" "EQUALITY" "ADD-IST" "ELEMENT-OF" "KNOWN-ANTECEDENT" "EXCEPT"
      "MDW-" "NEGATION-PREDICATE" "PGIA" "TEMPORAL-RELATION" "DEPENDENT-TERM" "SKOLEM" "PROTOTYPICAL"
      "MERGED-CONSTANT" "SUBLIDENTIFIER")
     "keeps a cache of the server's engine; Clyc reads the assertions when asked and clears its own caches on every change, and the step tests hookfam to hookfam5 show the same answers")
    (("SCHEDULED-QUERY" "CONCEPT-FILTER") "belongs to an application the port does not include")
    (("TL-") "the transcript language of the operation queue, which Clyc replaces by its journal"))
  "For a function the server defines and Clyc does not: (NAME-PARTS NOTE), the first that matches.")

(defun kb-hook-table ()
  "A list of (NAME-STRING DEFINED? ((PREDICATE-NAME . COUNT) ...)) for every
function the KB names with one of *KB-HOOK-PREDICATE-NAMES*, sorted by name."
  (let ((table (make-hash-table :test #'equal)))
    (dolist (predicate-name *kb-hook-predicate-names*)
      (let ((predicate (find-constant predicate-name)))
        (when predicate
          (dolist (assertion (ignore-errors (with-every-mt-relevant (gather-predicate-extent-index predicate))))
            (let* ((value (ignore-errors (gaf-arg2 assertion)))
                   (symbol (cond ((and (consp value) (symbolp (second value))) (second value))
                                 ((symbolp value) value))))
              (when (and symbol (not (keywordp symbol)))
                (let ((entry (or (gethash (symbol-name symbol) table)
                                 (setf (gethash (symbol-name symbol) table)
                                       (list (and (fboundp symbol)
                                                  (or (not (get symbol :clyc-hollow))
                                                      ;; a hook with nothing to keep up in Clyc
                                                      ;; (kb-hooks-nocache-clyc.lisp)
                                                      (get symbol :clyc-nocache-hook))
                                                  t)
                                             nil)))))
                  (let ((cell (assoc predicate-name (second entry) :test #'string=)))
                    (if cell
                        (incf (cdr cell))
                        (setf (second entry)
                              (append (second entry) (list (cons predicate-name 1)))))))))))))
    (let ((rows nil))
      (maphash (lambda (name entry) (push (cons name entry) rows)) table)
      (sort rows #'string< :key #'car))))

(defun write-kb-hook-reference (file &optional (server-file "tools/tests/hook-functions-server.txt"))
  "Write to FILE, as Markdown, every Lisp function the KB names as a hook, a
definition or an evaluation, with whether Clyc and the OpenCyc server define
it. Returns the number of names, the number the server defines and the number
of those that Clyc defines."
  (let ((server (make-hash-table :test #'equal))
        (rows (kb-hook-table))
        (*print-pretty* nil))
    (with-open-file (in server-file :external-format :utf-8)
      (loop for line = (read-line in nil)
            while line
            do (let ((space (position #\Space line)))
                 (when space
                   (setf (gethash (subseq line 0 space) server)
                         (if (string= "T" (string-trim " " (subseq line space))) :yes :no))))))
    (flet ((server? (name) (eq :yes (gethash name server)))
           (uses (entry) (format nil "~{~a~^, ~}"
                                 (loop for (predicate . count) in (third entry)
                                       collect (format nil "`#$~a` ~d" predicate count))))
           (note (name)
             (or (loop for (parts text) in *kb-hook-absence-notes*
                       when (some (lambda (part) (search part name)) parts)
                         return text)
                 "not written")))
      (let* ((server-rows (remove-if-not (lambda (row) (server? (first row))) rows))
             (both (count-if #'second server-rows)))
        (with-open-file (out file :direction :output :if-exists :supersede :external-format :utf-8)
          (format out "# The Lisp functions the KB names~%~%")
          (format out "Generated by `(write-kb-hook-reference FILE)` (in `clyc.lisp`); do not edit by hand.~%~%")
          (format out "The KB names Lisp functions in ten predicates: `#$afterAdding` and `#$afterRemoving` (run when a fact of the predicate is added or removed), the `#$defn...` family (tests for membership of a collection), `#$evaluationDefn` (works out the value of a function term or the truth of a sentence) and `#$expansionDefn`. A name with no definition is passed over silently, on the server as here. This list has every such name in the OpenCyc 4.0 KB, whether Clyc defines it and whether the OpenCyc 4.0 server does (its answers to `(fboundp 'NAME)`, kept in `tools/tests/hook-functions-server.txt`).~%~%")
          (format out "| Predicate | Names | The server defines | Clyc defines of those | Clyc alone |~%|---|---|---|---|---|~%")
          (dolist (predicate-name *kb-hook-predicate-names*)
            (let ((mine (remove-if-not (lambda (row) (assoc predicate-name (third row) :test #'string=)) rows)))
              (when mine
                (format out "| `#$~a` | ~d | ~d | ~d | ~d |~%" predicate-name (length mine)
                        (count-if (lambda (row) (server? (first row))) mine)
                        (count-if (lambda (row) (and (second row) (server? (first row)))) mine)
                        (count-if (lambda (row) (and (second row) (not (server? (first row))))) mine)))))
          (format out "| all | ~d | ~d | ~d | ~d |~%~%" (length rows) (length server-rows) both
                  (count-if (lambda (row) (and (second row) (not (server? (first row))))) rows))
          (format out "## The server defines it and Clyc does not (~d)~%~%| Function | Named by | Why not |~%|---|---|---|~%"
                  (- (length server-rows) both))
          (dolist (row server-rows)
            (unless (second row)
              (format out "| `~(~a~)` | ~a | ~a |~%" (first row) (uses row) (note (first row)))))
          (format out "~%## Both define it (~d)~%~%| Function | Named by |~%|---|---|~%" both)
          (dolist (row server-rows)
            (when (second row)
              (format out "| `~(~a~)` | ~a |~%" (first row) (uses row))))
          (format out "~%## Clyc defines it and the server does not (~d)~%~%| Function | Named by |~%|---|---|~%"
                  (count-if (lambda (row) (and (second row) (not (server? (first row))))) rows))
          (dolist (row rows)
            (when (and (second row) (not (server? (first row))))
              (format out "| `~(~a~)` | ~a |~%" (first row) (uses row))))
          (format out "~%## Neither defines it (~d)~%~%These belong to parts of Cyc that OpenCyc 4.0 does not ship (the full lexicon, SKSI, CycSecure, WordNet and others).~%~%"
                  (count-if (lambda (row) (and (not (second row)) (not (server? (first row))))) rows))
          (format out "~{`~(~a~)`~^, ~}~%"
                  (loop for row in rows
                        unless (or (second row) (server? (first row)))
                          collect (first row))))
        (values (length rows) (length server-rows) both)))))

(defun write-hl-module-reference (file)
  "Write every registered HL inference module to FILE as Markdown, grouped by
kind: its sense, predicate, pattern, documentation and example, and the
functions it names that have no definition (such a module is skipped by the
planner). Returns the number of modules and the number that are complete."
  (let* ((*package* (find-package :clyc))
         (*print-pretty* nil)
         (*print-case* :downcase)
         (function-properties '(:expand :cost :required :check :applicability :exclusive
                                :rule-select :rule-filter :incompleteness :preference))
         (modules nil)
         (complete 0))
    (maphash (lambda (name module) (push (cons name module) modules)) *hl-module-store*)
    (setf modules (sort modules #'string< :key (lambda (pair) (string (car pair)))))
    (labels ((missing (module)
               (loop for (property value) on (hl-module-plist module) by #'cddr
                     when (and (member property function-properties)
                               (symbolp value) value (not (keywordp value)) (not (eq value t))
                               (or (not (fboundp value)) (get value :clyc-hollow)))
                       collect value))
             (kind (module)
               (or (getf (hl-module-plist module) :module-type) :other))
             (text (string)
               (string-trim '(#\Space #\Newline) string)))
      (dolist (pair modules)
        (unless (missing (cdr pair)) (incf complete)))
      (with-open-file (out file :direction :output :if-exists :supersede
                                :external-format :utf-8)
        (format out "# Inference modules: what is there and what has its code~%~%")
        (format out "Generated by `(write-hl-module-reference FILE)` from the module table of the~%")
        (format out "running system; do not edit by hand. ~d modules are registered and ~d have a~%"
                (length modules) complete)
        (format out "definition for every function they name. A module that lacks one is passed~%")
        (format out "over by the planner (and counted in `*missing-larkc-skipped*` when it is the~%")
        (format out "cost or preference function that is missing), so the kind of question in its~%")
        (format out "example may go unanswered or be answered by another module.~%~%")
        (dolist (wanted (remove-duplicates (mapcar (lambda (pair) (kind (cdr pair))) modules)))
          (let ((group (remove-if-not (lambda (pair) (eq wanted (kind (cdr pair)))) modules)))
            (format out "## ~:(~a~) modules (~d, ~d complete)~%~%" wanted (length group)
                    (count-if-not (lambda (pair) (missing (cdr pair))) group))
            (dolist (pair group)
              (let* ((module (cdr pair))
                     (plist (hl-module-plist module))
                     (lacking (missing module)))
                (format out "### `~a`~%~%" (string-downcase (string (car pair))))
                (format out "- Status: ~:[complete~;**lacks** ~:*~{`~a`~^, ~}~]~%"
                        (mapcar (lambda (name) (string-downcase (string name))) lacking))
                (format out "~@[- Sense: ~a~%~]" (getf plist :sense))
                (format out "~@[- Predicate: `~s`~%~]" (getf plist :predicate))
                (format out "~@[- Pattern: `~s`~%~]" (getf plist :required-pattern))
                (let ((doc (getf plist :documentation))
                      (example (getf plist :example)))
                  (when (and (stringp doc) (plusp (length (text doc))))
                    (format out "~%```~%~a~%```~%" (text doc)))
                  (when (and (stringp example) (plusp (length (text example))))
                    (format out "~%Example:~%~%```~%~a~%```~%" (text example))))
                (terpri out)))))))
    (values (length modules) complete)))

(defun typed-arglist (arglist arg-types)
  "Merge ARGLIST with ARG-TYPES to produce a lambda list with inline type annotations.
Typed parameters become (PARAM TYPE), untyped remain bare symbols."
  (let ((type-alist (loop for entry in arg-types
                          when (and (consp entry) (= 2 (length entry)))
                            collect (cons (first entry) (second entry)))))
    (loop for item in arglist
          collect (let ((type (and (symbolp item)
                                   (cdr (assoc item type-alist)))))
                    (if type (list item type) item)))))

(defun print-cyc-api-sexp (&optional (stream *standard-output*))
  "Print one s-expression per line for each registered Cyc API entry.
Format: (Function: NAME (typed-arglist) => (return-types) \"doc\")"
  (let ((*package* (find-package :clyc))
        (*print-right-margin* most-positive-fixnum)
        (*print-pretty* nil))
    (dolist (entry (cyc-api-functions))
      (let ((name (getf entry :name))
            (kind (getf entry :type))
            (arglist (getf entry :arglist))
            (arg-types (getf entry :arg-types))
            (return-types (getf entry :return-types))
            (replacements (getf entry :obsolete-replacements))
            (doc-string (getf entry :doc-string)))
        (let ((doc-1line (when doc-string
                           (substitute #\Space #\Newline doc-string)))
              (merged-args (if arg-types
                               (typed-arglist arglist arg-types)
                               arglist)))
          (write-char #\( stream)
          (format stream "~:(~a~): " kind)
          (prin1 name stream)
          (write-char #\Space stream)
          (prin1 merged-args stream)
          (when return-types
            (write-string " => " stream)
            (prin1 return-types stream))
          (when replacements
            (write-string " :obsolete " stream)
            (prin1 replacements stream))
          (when doc-1line
            (write-string " " stream)
            (prin1 doc-1line stream))
          (write-char #\) stream)
          (terpri stream))))))

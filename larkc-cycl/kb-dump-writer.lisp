#|
  Copyright (c) 2019-2020 White Flame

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

;;; [Clyc] RECONSTRUCTED. The dump side of dumper.lisp: DUMP-KB and the
;;; functions under it were stripped from the LarKC release (every one is a
;;; declaration with no body there). This file writes the running KB as a
;;; directory of CFASL files, each the mirror image of what its loader in
;;; dumper.lisp reads; notes/kb-dump.md has the layouts. Nothing here is taken
;;; from Cycorp's writer, which was never seen: the only reference is the
;;; loader and the bytes of the OpenCyc 4.0 dump.

;;; The pieces of CFASL output that were missing

;; Sets, dictionaries and keyhashes are all hash tables in this port, and the
;; readers of all four opcodes make a hash table, so this engine reads back
;; whatever kind is written. Cyc does not: it wants the kind it wrote. Which
;; kind a table is cannot be seen from the table, so the writer of each dump
;; file says what the file holds, in *CFASL-TABLE-SCHEMA*:
;;   :hashtable             a hash table (opcode 18), and so are the tables in it
;;   :set  :keyhash         a set (60) or a keyhash (68): the keys only
;;   (:dictionary CHILD)    a dictionary (61) whose values follow CHILD
;;   (:auto LEAF)           an index: a table whose values are all T is LEAF
;;                          (:set or :keyhash), any other a dictionary whose
;;                          values follow the same rule
;; The schemas were read off the OpenCyc 4.0 dump with tools/cfasl-shape.py.
(defparameter *cfasl-table-schema* :hashtable)

(defun cfasl-output-table-pairs (opcode table child stream)
  (cfasl-raw-write-byte opcode stream)
  (cfasl-output (hash-table-test table) stream)
  (cfasl-output (hash-table-count table) stream)
  (maphash (lambda (key value)
             (let ((*cfasl-table-schema* :hashtable))
               (cfasl-output key stream))
             (let ((*cfasl-table-schema* child))
               (cfasl-output value stream)))
           table)
  table)

(defun cfasl-output-table-keys (opcode table stream)
  (cfasl-raw-write-byte opcode stream)
  (cfasl-output (hash-table-test table) stream)
  (cfasl-output (hash-table-count table) stream)
  (let ((*cfasl-table-schema* :hashtable))
    (maphash (lambda (key value)
               (declare (ignore value))
               (cfasl-output key stream))
             table))
  table)

(defun cfasl-table-all-true? (table)
  (and (plusp (hash-table-count table))
       (loop for value being the hash-values of table always (eq value t))))

(defmethod cfasl-output-object ((object hash-table) stream)
  (let ((schema *cfasl-table-schema*))
    (cond
      ((eq schema :set) (cfasl-output-table-keys *cfasl-opcode-set* object stream))
      ((eq schema :keyhash) (cfasl-output-table-keys *cfasl-opcode-keyhash* object stream))
      ((and (consp schema) (eq (first schema) :dictionary))
       (cfasl-output-table-pairs *cfasl-opcode-dictionary* object
                                 (or (second schema) :hashtable) stream))
      ((and (consp schema) (eq (first schema) :auto))
       (if (cfasl-table-all-true? object)
           (cfasl-output-table-keys (if (eq (second schema) :keyhash)
                                        *cfasl-opcode-keyhash*
                                        *cfasl-opcode-set*)
                                    object stream)
           (cfasl-output-table-pairs *cfasl-opcode-dictionary* object schema stream)))
      (t (cfasl-output-table-pairs *cfasl-opcode-hashtable* object :hashtable stream))))
  object)

(defmethod cfasl-output-object ((object file-vector-reference) stream)
  ;; the mirror of CFASL-INPUT-FILE-VECTOR-REFERENCE, for a reference with
  ;; nothing in memory: the opcode and the position in the index file
  (cfasl-raw-write-byte *cfasl-opcode-fvector-reference* stream)
  (cfasl-output (fvector-ref-index object) stream)
  object)

(defmethod cfasl-output-object ((object fort-id-index) stream)
  ;; the mirror of CFASL-INPUT-FORT-ID-INDEX: count, then fort and value
  (let ((pairs nil))
    (do-id-index (id value (fort-id-index-constants object) :ordered t)
      (let ((fort (find-constant-by-internal-id id)))
        (when (valid-constant? fort) (push (cons fort value) pairs))))
    (do-id-index (id value (fort-id-index-narts object) :ordered t)
      (let ((fort (find-nart-by-id id)))
        (when (valid-nart? fort) (push (cons fort value) pairs))))
    (setf pairs (nreverse pairs))
    (cfasl-raw-write-byte *cfasl-opcode-fort-id-index* stream)
    (cfasl-output (length pairs) stream)
    (loop for (fort . value) in pairs
          do (let ((*cfasl-table-schema* :hashtable))
               (cfasl-output fort stream))
             (cfasl-output value stream)))
  object)

;;; Files

(defparameter *kb-dump-copyright* "Written by Clyc from a running knowledge base."
  "[Clyc] The string at the head of a dump file. The loader accepts any string.")

(defmacro with-kb-dump-output ((stream directory name &key (copyright t) (extension "cfasl"))
                               &body body)
  "[Clyc] Open the dump file NAME of DIRECTORY for writing bytes, and write the heading string."
  `(with-open-file (,stream (kb-dump-file ,name ,directory ,extension)
                            :direction :output :if-exists :supersede
                            :element-type '(unsigned-byte 8))
     ,@(when copyright `((when ,copyright (cfasl-output *kb-dump-copyright* ,stream))))
     ,@body))

(defun kb-dump-write-count (directory name count)
  (with-open-file (stream (kb-dump-file name directory "text")
                          :direction :output :if-exists :supersede)
    (format stream "~d~%" count))
  count)

(defun kb-dump-write-index-file (directory name offsets)
  "[Clyc] The index file of a file vector: for each record its byte offset in
the data file, four bytes, the high byte first."
  (with-open-file (stream (kb-dump-file name directory "cfasl")
                          :direction :output :if-exists :supersede
                          :element-type '(unsigned-byte 8))
    (loop for offset across offsets
          do (when (>= offset (ash 1 32))
               (error "The dump file for ~a is over 4 GiB, more than a file vector can address." name))
             (write-byte (ldb (byte 8 24) offset) stream)
             (write-byte (ldb (byte 8 16) offset) stream)
             (write-byte (ldb (byte 8 8) offset) stream)
             (write-byte (ldb (byte 8 0) offset) stream)))
  (length offsets))

(defun kb-dump-dense-ids (id-index)
  "[Clyc] Two values: a vector from id to dump id (NIL where there is no object)
and a vector of the objects in the order of their dump ids."
  (let ((table (make-array (id-index-next-id id-index) :initial-element nil))
        (objects (make-array (id-index-count id-index) :fill-pointer 0 :adjustable t)))
    (do-id-index (id object id-index :ordered t)
      (when (>= id (length table))
        (setf table (adjust-array table (+ id 1) :initial-element nil)))
      (setf (aref table id) (fill-pointer objects))
      (vector-push-extend object objects))
    (values table objects)))

(defun kb-dump-write-records (directory name objects write-record &key index?)
  "[Clyc] The file NAME: the heading, then for each of OBJECTS (a vector in the
order of the dump ids) its dump id and what WRITE-RECORD writes. With INDEX?
also the file NAME-index."
  (let ((offsets (make-array (length objects))))
    (with-kb-dump-output (stream directory name)
      (loop for object across objects
            for dump-id from 0
            do (setf (aref offsets dump-id) (file-position stream))
               (cfasl-output dump-id stream)
               (funcall write-record object stream)))
    (when index?
      (kb-dump-write-index-file directory (format nil "~a-index" name) offsets))
    (length objects)))

;;; The files, each the mirror of its loader

(defun kb-dump-sbhl-graph-list ()
  "[Clyc] The graphs to write, each (PREDICATE . GRAPH-OR-NIL): those of the
dump this KB came from, in its order, then any module not among them."
  (let ((entries (remove-if-not (lambda (entry)
                                  (or (hash-table-p (cdr entry))
                                      (sbhl-module-p (get-sbhl-module (car entry)))))
                                *sbhl-loaded-graphs*)))
    (dolist (module (get-sbhl-module-list))
      (unless (assoc (get-sbhl-link-pred module) entries)
        (setf entries (append entries (list (cons (get-sbhl-link-pred module) nil))))))
    entries))

(defun kb-dump-sbhl-graphs (directory)
  "[Clyc] sbhl-modules.cfasl, sbhl-module-graphs.cfasl and its index. Each node
of each graph has two places in the index, its key and then its link, and the
table in sbhl-modules.cfasl refers to the place of the link (never place 0)."
  (let ((offsets (make-array 1024 :fill-pointer 0 :adjustable t))
        (tables nil))
    (with-kb-dump-output (data directory "sbhl-module-graphs")
      (dolist (entry (kb-dump-sbhl-graph-list))
        (let* ((module (and (null (cdr entry)) (get-sbhl-module (car entry))))
               (graph (if module (get-sbhl-graph module) (cdr entry)))
               (table (make-hash-table :test (hash-table-test graph)
                                       :size (max 1 (hash-table-count graph)))))
          (dolist (node (hash-table-keys graph))
            (let ((link (if module
                            (get-sbhl-graph-link node module)
                            ;; a graph of a module this engine lacks: its
                            ;; links are still in the dump it came from
                            (get-sbhl-graph-link-from-graph node graph nil))))
              (when (or (sbhl-directed-link-p link) (sbhl-undirected-link-p link))
                (vector-push-extend (file-position data) offsets)
                (cfasl-output node data)
                (setf (gethash node table)
                      (make-file-vector-reference :index (fill-pointer offsets)))
                (vector-push-extend (file-position data) offsets)
                (cfasl-output link data))))
          (push (cons (car entry) table) tables))))
    (kb-dump-write-index-file directory "sbhl-module-graphs-index" offsets)
    (setf tables (nreverse tables))
    (with-kb-dump-output (stream directory "sbhl-modules")
      (cfasl-output (length tables) stream)
      (loop for (predicate . table) in tables
            do (cfasl-output predicate stream)
               (cfasl-output table stream))
      (cfasl-output :isa-arg2-naut-table stream)
      (cfasl-output *isa-arg2-naut-table* stream)
      (cfasl-output :non-fort-isa-table stream)
      (cfasl-output *non-fort-isa-table* stream)
      (cfasl-output :non-fort-instance-table stream)
      (cfasl-output *non-fort-instance-table* stream)
      (cfasl-output :end stream))
    (length offsets)))

(defun kb-dump-bookkeeping-assertions (directory)
  (with-kb-dump-output (stream directory "bookkeeping-assertions")
    (let ((store (bookkeeping-binary-gaf-store)))
      (cfasl-output (length store) stream)
      (do-bookkeeping-top-level-index (pred subindex store)
        (cfasl-output pred stream)
        (cfasl-output (hash-table-count subindex) stream)
        (do-bookkeeping-intermediate-index (arg1 arg2 subindex)
          (cfasl-output arg1 stream)
          (cfasl-output arg2 stream))))
    (dotimes (i 3) (cfasl-output nil stream))))

(defun kb-dump-objects (stream &rest objects)
  (dolist (object objects) (cfasl-output object stream)))

(defun dump-kb (directory-path)
  "[Clyc] Write the KB of this image to DIRECTORY-PATH as a dump that LOAD-KB
reads. The directory must exist, end in a slash, and not be the one the KB
was loaded from. Returns a property list of what was written; :invalid-handles
counts the handles that name no object (the OpenCyc 4.0 dump itself has 694:
they are read as the invalid sample object and written as handle -1)."
  (let ((directory (namestring directory-path)))
    (unless (and (plusp (length directory))
                 (char= #\/ (char directory (1- (length directory)))))
      (error "The dump directory ~s must end in a slash." directory))
    (unless (probe-file directory)
      (error "The dump directory ~s does not exist." directory))
    (when (and *kb-loaded-from-directory*
               (equal (truename directory) (truename *kb-loaded-from-directory*)))
      (error "~s is the directory this KB was loaded from; its files are still being read." directory))
    (multiple-value-bind (constant-ids constants) (kb-dump-dense-ids *constant-from-suid*)
      (multiple-value-bind (nart-ids narts) (kb-dump-dense-ids *nart-from-id*)
        (multiple-value-bind (assertion-ids assertions) (kb-dump-dense-ids *assertion-from-id*)
          (multiple-value-bind (deduction-ids deductions) (kb-dump-dense-ids *deduction-from-id*)
            (multiple-value-bind (kb-hl-support-ids kb-hl-supports) (kb-dump-dense-ids *kb-hl-supports-from-ids*)
              (multiple-value-bind (clause-struc-ids clause-strucs) (kb-dump-dense-ids *clause-struc-from-id*)
                (let ((symbols (get-hl-store-caches-shared-symbols))
                      (unrepresented-terms (make-array 1024 :fill-pointer 0 :adjustable t))
                      (*cfasl-dump-dangling-count* 0)
                      (*within-cfasl-externalization* nil)
                      (*within-complete-cfasl-objects* nil)
                      (*cfasl-common-symbols* nil))
                  ;; special.cfasl: read with no common symbols
                  (with-kb-dump-output (stream directory "special")
                    (cfasl-output symbols stream))
                  (cfasl-set-common-symbols symbols)
                  ;; an unrepresented term with no index is dropped, as the loader would drop it
                  (do-id-index (suid term *unrepresented-term-from-suid* :ordered t)
                    (when (lookup-unrepresented-term-index suid)
                      (vector-push-extend (cons suid term) unrepresented-terms)))
                  (kb-dump-write-count directory "constant-count" (length constants))
                  (kb-dump-write-count directory "nart-count" (length narts))
                  (kb-dump-write-count directory "assertion-count" (length assertions))
                  (kb-dump-write-count directory "deduction-count" (length deductions))
                  (kb-dump-write-count directory "kb-hl-support-count" (length kb-hl-supports))
                  (kb-dump-write-count directory "clause-struc-count" (length clause-strucs))
                  (kb-dump-write-count directory "unrepresented-term-count" (length unrepresented-terms))
                  (let ((*cfasl-dump-id-tables*
                          (list :constant constant-ids :nart nart-ids :assertion assertion-ids
                                :deduction deduction-ids :kb-hl-support kb-hl-support-ids
                                :clause-struc clause-struc-ids)))
                    ;; constant-shell.cfasl: count, then id, name, guid
                    (with-kb-dump-output (stream directory "constant-shell")
                      (cfasl-output (length constants) stream)
                      (loop for constant across constants
                            for dump-id from 0
                            do (cfasl-output dump-id stream)
                               (cfasl-output (constant-name constant) stream)
                               (cfasl-output (constant-guid constant) stream)))
                    (kb-dump-write-records
                     directory "clause-struc" clause-strucs
                     (lambda (clause-struc stream)
                       (kb-dump-objects stream (cls-cnf clause-struc) (cls-assertions clause-struc))))
                    (kb-dump-write-records
                     directory "deduction" deductions
                     (lambda (deduction stream)
                       (let ((content (lookup-deduction-content (deduction-id deduction))))
                         (kb-dump-objects stream (d-content-tv content) (d-content-assertion content)
                                          (d-content-supports content))))
                     :index? t)
                    (kb-dump-write-records
                     directory "assertion" assertions
                     (lambda (assertion stream)
                       (let ((content (lookup-assertion-content (assertion-id assertion))))
                         (kb-dump-objects stream (as-content-formula-data content) (as-content-mt content)
                                          (as-content-flags content) (as-content-arguments content)
                                          (as-content-plist content))))
                     :index? t)
                    (let ((*cfasl-table-schema* ':keyhash))
(kb-dump-write-records
                     directory "kb-hl-support" kb-hl-supports
                     (lambda (kb-hl-support stream)
                       (let ((content (lookup-kb-hl-support-content (kb-hl-support-id kb-hl-support))))
                         (kb-dump-objects stream (kb-hlsc-argument content) (kb-hlsc-dependents content))))
                     :index? t))
                    (kb-dump-bookkeeping-assertions directory)
                    ;; rule-utility-experience.cfasl: no heading; nothing is kept
                    (with-kb-dump-output (stream directory "rule-utility-experience" :copyright nil)
                      (cfasl-output 0 stream))
                    (kb-dump-write-records
                     directory "unrepresented-terms" unrepresented-terms
                     (lambda (pair stream) (cfasl-output (cdr pair) stream)))
                    (let ((*cfasl-table-schema* '(:auto :set)))
(kb-dump-write-records
                     directory "indices" constants
                     (lambda (constant stream) (cfasl-output (constant-index constant) stream))
                     :index? t))
                    (let ((*cfasl-table-schema* '(:auto :set)))
(kb-dump-write-records
                     directory "nat-indices" narts
                     (lambda (nart stream) (cfasl-output (nart-index nart) stream))
                     :index? t))
                    (let ((*cfasl-table-schema* '(:auto :set)))
(kb-dump-write-records
                     directory "unrepresented-term-indices" unrepresented-terms
                     (lambda (pair stream)
                       (cfasl-output (lookup-unrepresented-term-index (car pair)) stream))
                     :index? t))
                    ;; assertion-indices.cfasl: only the assertions that have an index
                    (let ((*cfasl-table-schema* '(:auto :set)))
(with-kb-dump-output (stream directory "assertion-indices")
                      (loop for assertion across assertions
                            for dump-id from 0
                            for index = (assertion-index assertion)
                            do (when index
                                 (cfasl-output dump-id stream)
                                 (cfasl-output index stream)))))
                    (let ((*cfasl-table-schema* '(:auto :set)))
(with-kb-dump-output (stream directory "auxiliary-indices")
                      (kb-dump-objects stream (get-auxiliary-index (unbound-rule-index)) nil)))
                    (let ((*cfasl-table-schema* '(:dictionary :set)))
(with-kb-dump-output (stream directory "bookkeeping-indices")
                      (cfasl-output (bookkeeping-binary-gaf-arg2-index) stream)))
                    (let ((*cfasl-table-schema* '(:auto :keyhash)))
(with-kb-dump-output (stream directory "kb-hl-support-indexing" :copyright nil)
                      (cfasl-output *kb-hl-support-index* stream)))
                    (let ((*cfasl-table-schema* ':keyhash))
(with-kb-dump-output (stream directory "rule-set")
                      (cfasl-output *rule-set* stream)))
                    (kb-dump-write-records
                     directory "nart-hl-formula" narts
                     (lambda (nart stream) (cfasl-output (nart-hl-formula nart) stream))
                     :index? t)
                    (with-kb-dump-output (stream directory "misc")
                      (kb-dump-objects stream nil *skolem-axiom-table* nil (kb-loaded)))
                    (kb-dump-sbhl-graphs directory)
                    ;; sbhl-cache.cfasl: a cache by microtheory is a dictionary of
                    ;; dictionaries of lists, one over all microtheories a dictionary
                    ;; (for #$isa a fort-id-index) of sets; then what a newer dump held
                    ;; besides, of the same two forms by turns
                    (with-kb-dump-output (stream directory "sbhl-cache")
                      (loop for cache in (list* *isa-cache* *all-mts-isa-cache* *genls-cache*
                                                *all-mts-genls-cache* *genl-predicate-cache*
                                                *genl-inverse-cache* *all-mts-genl-predicate-cache*
                                                *all-mts-genl-inverse-cache*
                                                *sbhl-cache-unported-objects*)
                            for schema in '((:dictionary (:dictionary nil)) :set
                                            (:dictionary (:dictionary nil)) (:dictionary :set)
                                            (:dictionary (:dictionary nil)) (:dictionary (:dictionary nil))
                                            (:dictionary :set) (:dictionary :set)
                                            (:dictionary (:dictionary nil)) (:dictionary :set)
                                            (:auto :set) (:auto :set) (:auto :set) (:auto :set))
                            do (let ((*cfasl-table-schema* schema))
                                 (cfasl-output cache stream))))
                    (with-kb-dump-output (stream directory "cardinality-estimates")
                      (kb-dump-objects stream *local-instance-cardinality* *local-quoted-instance-cardinality*
                                       *local-spec-cardinality* *total-instance-cardinality*
                                       *total-quoted-instance-cardinality* *total-spec-cardinality*
                                       *total-genl-cardinality* *generality-estimate-table*))
                    (with-kb-dump-output (stream directory "arg-type-cache")
                      (kb-dump-objects stream *arg-type-cache* nil nil nil))
                    (with-kb-dump-output (stream directory "defns-cache")
                      (kb-dump-objects stream *has-suf-defn-cache* *iff-defns* *suf-defns* *nec-defns*
                                       *has-quoted-suf-defn-cache* *quoted-iff-defns* *quoted-suf-defns*
                                       *quoted-nec-defns* *suf-defn-cache* *suf-quoted-defn-cache*
                                       *suf-function-cache* *suf-quoted-function-cache* nil nil nil))
                    (let ((*cfasl-table-schema* '(:dictionary :set)))
(with-kb-dump-output (stream directory "somewhere-cache")
                      (kb-dump-objects stream *some-pred-assertion-somewhere-cache* nil nil nil)))
                    (with-kb-dump-output (stream directory "arity-cache")
                      (kb-dump-objects stream *kb-arity-table* *kb-arity-min-table* *kb-arity-max-table* nil))
                    (let ((*cfasl-table-schema* '(:dictionary nil)))
(with-kb-dump-output (stream directory "tva-cache")
                      (cfasl-output *tva-cache-registry* stream)))
                    ;; the two files of the tva cache's contents are opened by the loader and must exist
                    (with-kb-dump-output (stream directory "tva-cache-contents" :copyright nil))
                    (with-kb-dump-output (stream directory "tva-cache-contents-index" :copyright nil))
                    ;; the caching policies: no heading, no common symbols; taken from the
                    ;; dump this KB was loaded from, with the handles of this dump
                    (let ((source (and *kb-loaded-from-directory*
                                       (get-standard-kb-sbhl-caching-policies-filename
                                        *kb-loaded-from-directory*))))
                      (when (and source (probe-file source))
                        (let ((policies (let ((*cfasl-common-symbols* nil)
                                              (*cfasl-dump-id-tables* nil))
                                          (load-sbhl-caching-policies source)))
                              (*cfasl-common-symbols* nil))
                          (with-kb-dump-output (stream directory "standard-kb-sbhl-caching-policies"
                                                       :copyright nil)
                            (cfasl-output policies stream))))))
                  (list :constants (length constants) :narts (length narts)
                        :assertions (length assertions) :deductions (length deductions)
                        :kb-hl-supports (length kb-hl-supports) :clause-strucs (length clause-strucs)
                        :unrepresented-terms (length unrepresented-terms)
                        :invalid-handles *cfasl-dump-dangling-count*))))))))))

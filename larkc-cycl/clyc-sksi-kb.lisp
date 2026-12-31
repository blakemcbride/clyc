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

;;; [Clyc] EXTENSION :sksi. NEW, not ported. Cyc keeps where a source is in
;;; the KB too: #$sqlProgramForSKS, #$serverOfSKS, #$portNumberForSKS,
;;; #$userNameForSKS, #$structuredKnowledgeSourceName, #$hostDBNameForSKS,
;;; #$subProtocolForSKS, #$filenameForSKS, and #$subKS-Direct between a
;;; database and its tables. These functions read that description.
;;;
;;; The rule of the drivers stands: a sentence in the KB opens no connection.
;;; SKSI-REGISTER-SOURCE-FROM-KB is called at the Lisp prompt, and the caller
;;; must repeat the host (or the file) that the KB names, so that a fact
;;; somebody else asserted cannot send a password somewhere unseen.
;;; #$passwordForSKS is never read: the password is an argument.
;;;
;;; The other way round, SKSI-REIFY-PHYSICAL-SCHEMA writes what a registered
;;; source's table looks like into the KB (its columns as #$PhysicalFieldFn
;;; terms), which the comment of #$physicalFields says is how those facts
;;; usually come to be.

(defun sksi-kb-parent-source (ks)
  "The source KS is directly a part of (#$subKS-Direct WHOLE KS), or NIL."
  (first (sksi-kb-values "subKS-Direct" ks 2 1)))

(defun sksi-kb-connection-spec (ks)
  "What the KB says of where the source KS is: a plist of :DRIVER, :HOST,
:PORT, :DATABASE, :USER, :TABLE and :FILE, each only if the KB gives it for
KS or for the source KS is a part of. Never a password. Look at it before
SKSI-REGISTER-SOURCE-FROM-KB."
  (let* ((ks (sksi-ks ks))
         (parent (sksi-kb-parent-source ks))
         (spec nil))
    (flet ((value (name) (or (sksi-kb-value name ks) (and parent (sksi-kb-value name parent))))
           (note (key value) (when value (setf spec (append spec (list key value))))))
      (let* ((program (value "sqlProgramForSKS"))
             (protocol (value "subProtocolForSKS"))
             (file (value "filenameForSKS"))
             (program-name (and (constant-p program) (string-downcase (constant-name program))))
             (protocol-name (and (stringp protocol) (string-downcase protocol))))
        (note :driver
              (cond ((or (and program-name (search "postgres" program-name))
                         (and protocol-name (search "postgres" protocol-name)))
                     :postgresql)
                    ((or (and program-name (or (search "mysql" program-name) (search "maria" program-name)))
                         (and protocol-name (or (search "mysql" protocol-name) (search "maria" protocol-name))))
                     :mysql)
                    ((or (and program-name (search "sqlite" program-name))
                         (and protocol-name (search "sqlite" protocol-name))
                         (and (stringp file) (null program) (null protocol)))
                     :sqlite)))
        (note :host (let ((host (value "serverOfSKS"))) (and (stringp host) host)))
        (note :port (let ((port (value "portNumberForSKS"))) (and (integerp port) port)))
        (note :user (let ((user (value "userNameForSKS"))) (and (stringp user) user)))
        ;; the database: named for the table's source, or the name of the
        ;; source this one is a part of, or its own name when it is no part
        (let ((host-db (sksi-kb-value "hostDBNameForSKS" ks))
              (own-name (sksi-kb-value "structuredKnowledgeSourceName" ks))
              (parent-name (and parent (or (sksi-kb-value "structuredKnowledgeSourceName" parent)
                                           (sksi-kb-value "hostDBNameForSKS" parent)))))
          (note :database (cond ((stringp host-db) host-db)
                                ((stringp parent-name) parent-name)))
          (note :table (or (and (stringp own-name) (or (stringp host-db) (stringp parent-name)) own-name)
                           (let ((schema (first (sksi-kb-values "physicalSchemaSourceMap" ks 2 1))))
                             (and schema
                                  (let ((name (sksi-kb-value "schemaName-SKS" schema)))
                                    (and (stringp name) name))))
                           (and (stringp own-name) own-name))))
        (note :file (and (stringp file) file))))
    spec))

(defun sksi-register-source-from-kb (ks &key confirm-host confirm-file password port
                                             tls tls-ca-file allow-cleartext-password)
  "Register the database source KS with what the KB says of it (see
SKSI-KB-CONNECTION-SPEC). CONFIRM-HOST must be the host the KB names (for a
SQLite source CONFIRM-FILE the file): a connection goes only where the one
at the Lisp prompt says, and this shows that they saw where. PASSWORD is
given here; the KB's #$passwordForSKS is not read. PORT, if given, is used
in place of the KB's (the OpenCyc KB cannot hold one: it has no way to tell
that a number is a #$NetworkPortNumber, so #$portNumberForSKS takes none,
on the OpenCyc server as here)."
  (let* ((ks (sksi-ks ks))
         (spec (sksi-kb-connection-spec ks))
         (driver (getf spec :driver)))
    (unless driver
      (error "The KB does not say what kind of database ~a is (#$sqlProgramForSKS, #$subProtocolForSKS or #$filenameForSKS)." ks))
    (unless (getf spec :table)
      (error "The KB names no table for ~a (#$structuredKnowledgeSourceName, or #$schemaName-SKS of its physical schema)." ks))
    (cond ((eq driver :sqlite)
           (unless (getf spec :file)
             (error "The KB names no file for ~a (#$filenameForSKS)." ks))
           (unless (and (stringp confirm-file) (string= confirm-file (getf spec :file)))
             (error "The KB says ~a is the file ~s. Give :CONFIRM-FILE with that name to open it." ks (getf spec :file)))
           (sksi-register-source ks :driver :sqlite :file (getf spec :file) :table (getf spec :table)))
          (t
           (unless (and (getf spec :host) (getf spec :database) (getf spec :user))
             (error "The KB does not say all of host, database and user for ~a: ~s" ks spec))
           (unless (and (stringp confirm-host) (string= confirm-host (getf spec :host)))
             (error "The KB says ~a is on the host ~s~@[, port ~d~]. Give :CONFIRM-HOST with that name to connect to it."
                    ks (getf spec :host) (getf spec :port)))
           (sksi-register-source ks :driver driver :host (getf spec :host) :port (or port (getf spec :port))
                                    :database (getf spec :database) :user (getf spec :user)
                                    :password password :table (getf spec :table)
                                    :tls tls :tls-ca-file tls-ca-file
                                    :allow-cleartext-password allow-cleartext-password)))))

(defun sksi-reify-physical-schema (ks &key mt)
  "Assert, in the microtheory MT, the columns of the registered source KS as
fields of its physical schema: for each column C of the schema PS
  (#$physicalFields PS (#$PhysicalFieldFn PS C))
  (#$fieldName (#$PhysicalFieldFn PS C) C)
  (#$indexicalForPhysicalField (#$PhysicalFieldFn PS C) (#$ThePhysicalFieldValueFn PS C))
Returns the number of sentences asserted (those already there are not counted)."
  (let* ((ks (sksi-ks ks))
         (source (or (sksi-find-source ks) (error "~a is not registered." ks)))
         (schema (or (first (sksi-kb-values "physicalSchemaSourceMap" ks 2 1))
                     (error "~a has no physical schema (#$physicalSchemaSourceMap)." ks)))
         (mt (or mt (sksi-kb-value "sksPhysicalSchemaDescriptionMt" ks)
                 (error "Give :MT, the microtheory for the description.")))
         (count 0))
    (dolist (column (sksi-source-column-names source))
      (let ((field (list #$PhysicalFieldFn schema column)))
        (dolist (sentence (list (list #$physicalFields schema field)
                                (list #$fieldName field column)
                                (list #$indexicalForPhysicalField field
                                      (list #$ThePhysicalFieldValueFn schema column))))
          (unless (ignore-errors (new-cyc-query sentence mt '(:max-transformation-depth 0 :max-number 1)))
            (if (cyc-assert sentence mt)
                (incf count)
                (error "The KB did not take ~s: ~s" sentence (ignore-errors (why-not-wff sentence mt))))))))
    count))

;;; ------------------------------------------------------------------
;;; A table described in one call. Cyc's simple mapping of a table (its
;;; #$objectSchemaColumnPredicate: "for each row, the referent X of the
;;; primary key value and the referent Y of the column are such that
;;; (PRED X Y)") is what most tables need; this writes the facts for it in
;;; the standard vocabulary, the same facts one would assert by hand.

(defun sksi-map-table (ks &key key columns collection object-function content-mt
                               (mt #$UniversalVocabularyMt))
  "Describe a table in the KB so that each of its rows is an object with
properties. KS is the source (a constant, or a name: the constant is made if
there is none). KEY is the name of the column that identifies a row. COLUMNS
is a list of (COLUMN-NAME PREDICATE [FUNCTION]): each row says (PREDICATE
<its object> <the column's value>), the value wrapped as (FUNCTION value)
when FUNCTION, a unary function, is given, or put where :VALUE stands when
FUNCTION is a term, as in (#$SKSIDateDecodeFn :VALUE \"YYYY-MM-DD\") for a
column of dates. The object of a row is
(OBJECT-FUNCTION <key>) when OBJECT-FUNCTION, a unary function, is given,
else (#$SourceSchemaObjectFn KS <logical schema> <key>). COLLECTION: every
such object is an instance of it. CONTENT-MT is the microtheory the rows are
seen from. The schemas are the constants named as KS with -PS and -LS added,
made if absent; the facts are asserted in MT. Returns KS, the physical
schema and the logical schema. Attach the rows with SKSI-REGISTER-SOURCE."
  (unless (and (stringp key) (plusp (length key)))
    (error "Give :KEY, the name of the column that identifies a row."))
  (unless (and (listp columns)
               (every (lambda (column)
                        (and (listp column) (<= 2 (length column) 3)
                             (stringp (first column)) (fort-p (second column))
                             (or (null (third column)) (fort-p (third column))
                                 ;; a term with :VALUE where the column's value goes
                                 (and (consp (third column))
                                      (some-tree-find-if (lambda (x) (eq x :value)) (third column))))))
                      columns))
    (error "Give :COLUMNS as a list of (\"column\" PREDICATE [FUNCTION]), FUNCTION a unary function or a term with :VALUE in it."))
  (flet ((constant (name) (or (find-constant name) (cyc-create-new-permanent name))))
    (let* ((ks (if (stringp ks) (constant ks) (sksi-ks ks)))
           (name (constant-name ks))
           (ps (constant (format nil "~a-PS" name)))
           (ls (constant (format nil "~a-LS" name)))
           (number 0))
      (labels ((note (sentence)
                 (unless (cyc-assert sentence mt)
                   (error "The KB did not take ~s: ~s" sentence
                          (ignore-errors (why-not-wff sentence mt)))))
               (logical () (list #$TheLogicalFieldValueFn ls #$Thing (incf number)))
               (physical (column) (list #$ThePhysicalFieldValueFn ps column)))
        (note (list #$isa ks #$StructuredKnowledgeSource))
        (note (list #$isa ps #$PhysicalSchema))
        (note (list #$isa ls #$LogicalSchema))
        (note (list #$isa ls #$ObjectDefiningSchema))
        (note (list #$physicalSchemaSourceMap ps ks))
        (note (list #$logicalSchemaSourceMap ls ks))
        (note (list #$logicalPhysicalSchemaMap ls ps))
        (when content-mt (note (list #$contentMt ks content-mt)))
        ;; the fields of the physical schema first, as Cyc's own workflow
        ;; has them: this makes the term for each column's value known to
        ;; the KB, without which a decoding that wraps the column in a
        ;; function with typed arguments ((#$YearsDuration <age>)) is
        ;; refused as ill-formed (so on the OpenCyc server too; asked)
        (dolist (column (remove-duplicates (cons key (mapcar #'first columns)) :test #'string=))
          (let ((field (list #$PhysicalFieldFn ps column)))
            (note (list #$physicalFields ps field))
            (note (list #$indexicalForPhysicalField field (physical column)))))
        (let ((object (logical)))
          (note (list #$fieldDecoding ls object ps
                      (if object-function
                          (list object-function (physical key))
                          (list #$SourceSchemaObjectFn ks ls (physical key)))))
          (when collection
            (note (list #$meaningSentenceOfSchema ls (list #$isa object collection))))
          (loop for (column predicate function) in columns
                do (let ((value (logical)))
                     (note (list #$fieldDecoding ls value ps
                                 (cond ((consp function) (subst (physical column) :value function))
                                       (function (list function (physical column)))
                                       (t (physical column)))))
                     (note (list #$meaningSentenceOfSchema ls (list predicate object value))))))
        (values ks ps ls)))))

;;; ------------------------------------------------------------------
;;; A copy of a source's rows as assertions. Cyc's SKSI can bring what a
;;; source says into the KB (its forward inference over content, and
;;; "saturation"); here it is one call from the Lisp prompt. The copy stays
;;; when the source is detached or changes, and is journaled and saved like
;;; any other assertion.

(defun sksi-source-sentences (ks &key predicates)
  "Every sentence the registered source KS gives now, of PREDICATES only if
given: its rows read through its meaning sentences, a conditional one only
where its condition holds (asked from the source's first content
microtheory)."
  (let* ((ks (sksi-ks ks))
         (source (or (sksi-find-source ks) (error "~a is not registered." ks)))
         (sentences nil)
         (seen (make-hash-table :test #'equal))
         (conditions (make-hash-table :test #'equal)))
    (multiple-value-bind (meanings content-mts) (sksi-source-description ks)
      (let ((columns (sksi-source-column-names source))
            (rows (sksi-source-all-rows source)))
        (flet ((collect ()
                 (dolist (row rows)
                   (let ((alist (mapcar #'cons columns row)))
                     (loop for (sentence decodings condition) in meanings
                           do (when (or (null predicates) (member (first sentence) predicates))
                                (let ((ground (sksi-ground sentence decodings alist)))
                                  (when (and (consp ground)
                                             (not (gethash ground seen))
                                             (or (null condition)
                                                 (ignore-errors
                                                  (sksi-condition-holds? condition decodings alist conditions))))
                                    (setf (gethash ground seen) t)
                                    (push ground sentences)))))))))
          (if content-mts
              (with-inference-mt-relevance (first content-mts) (collect))
              (collect)))))
    (nreverse sentences)))

(defun sksi-import-source (ks mt &key predicates)
  "Assert in the microtheory MT every sentence the registered source KS gives
now (of PREDICATES only, if given). Two values: how many the KB took, and
the sentences it refused. Called at the Lisp prompt; the source itself is
not changed."
  (let ((taken 0) (refused nil))
    (dolist (sentence (sksi-source-sentences ks :predicates predicates))
      (if (ignore-errors (cyc-assert sentence mt))
          (incf taken)
          (push sentence refused)))
    (values taken (nreverse refused))))

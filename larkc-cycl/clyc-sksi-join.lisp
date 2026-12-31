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

;;; [Clyc] EXTENSION :sksi. NEW, not ported. A whole conjunction as one SQL
;;; statement: the literals that one database table answers, and the
;;; comparisons among their values, become one SELECT with the table joined
;;; to itself and the comparisons in its WHERE. Cyc's SKSI does this (the KB
;;; speaks of #$SKSISupportedComparisonPredicate, comparisons "which SKSI
;;; removal modules can convert to server side constraints"). For a SPARQL
;;; endpoint the same plan becomes one SELECT of several triple patterns
;;; (SKSI-SPARQL-JOIN-ROWS in clyc-sksi-sparql.lisp).
;;;
;;; It is done only where the statement gives the whole answer, so that the
;;; engine need not also join literal by literal:
;;; (Sources whose rows are here, files, tables in memory and functions, get
;;; the same plan and are joined in Lisp: SKSI-LOCAL-JOIN-ROWS.)
;;;  - the question is one conjunction of positive literals, each either a
;;;    comparison or a literal that exactly one meaning sentence of exactly
;;;    one active source in view answers, and all of the same database (one
;;;    table, or several tables registered with the same file, or the same
;;;    server, database and user);
;;;  - the KB itself has no fact of those predicates;
;;;  - every variable stands where the meaning sentence has a logical value
;;;    that is a column as it stands, or a term made of one column (the same
;;;    term wherever the variable is used again);
;;;  - a comparison's arguments are numbers and variables that are columns.
;;; Anything else is left to the engine, which asks the literals one by one.
;;;
;;; What the database returns is still made into sentences and unified with
;;; the question here, and each comparison is checked again on the values, so
;;; a database that compares more freely than CycL does adds no answer.

(defparameter *sksi-comparison-operators*
  '(("greaterThan" . ">") ("lessThan" . "<")
    ("greaterThanOrEqualTo" . ">=") ("lessThanOrEqualTo" . "<=")
    ("numericallyEquals" . "="))
  "The comparison predicates a statement can carry, by name, with the SQL operator of each.")

(defun sksi-comparison-operator (predicate)
  (and (constant-p predicate)
       (cdr (assoc (constant-name predicate) *sksi-comparison-operators* :test #'string=))))

;;; [Clyc] The other comparisons the KB says a source can make
;;; (#$SKSISupportedComparisonPredicate) and Clyc can work out: these are not
;;; written into the statement (text is compared differently from one database
;;; to the next), they are checked here on each row the statement returns.
;;; The predicates "intended to only be solved via an external knowledge
;;; source" (#$sksiEquals, #$sksiDifferent, #$sksiEqualsAny, #$sksiLaterThan,
;;; #$sksiLaterThanOrCooriginatingWith) have no other meaning than this: a
;;; question with one of them is answered only as part of such a conjunction.
;;; #$equals itself stays with the engine, which also knows the equalities
;;; the KB asserts.
(defparameter *sksi-checked-comparisons*
  '(("sksiEquals" . :equal) ("sksiDifferent" . :not-equal) ("sksiEqualsAny" . :equal-any)
    ("sksiLaterThan" . "laterThan")
    ("sksiLaterThanOrCooriginatingWith" . "startsNoEarlierThanStartingOf")
    ("different" . "different") ("laterThan" . "laterThan")
    ("substring" . "substring") ("substring-CaseInsensitive" . "substring-CaseInsensitive")
    ("stringSubword" . "stringSubword")
    ("prefixSubstring" . "prefixSubstring") ("suffixSubstring" . "suffixSubstring"))
  "The comparison predicates checked on the rows of a statement, by name: each
with :EQUAL, :NOT-EQUAL or :EQUAL-ANY, or the name of the predicate whose
evaluation decides it.")

(defun sksi-checked-comparison (predicate)
  (and (constant-p predicate)
       (cdr (assoc (constant-name predicate) *sksi-checked-comparisons* :test #'string=))))

(defun sksi-comparison-side (term)
  "TERM worked out, when it is a term of a function that evaluates."
  (if (consp term)
      (or (ignore-errors (catch :sksi-missing (sksi-evaluate term))) term)
      term))

(defun sksi-checked-comparison-holds? (check sentence)
  "Whether the closed comparison SENTENCE holds, by CHECK of *SKSI-CHECKED-COMPARISONS*."
  (let ((a (second sentence)) (b (third sentence)))
    (case check
      (:equal (sksi-values-equal? (sksi-comparison-side a) (sksi-comparison-side b)))
      (:not-equal (not (sksi-values-equal? (sksi-comparison-side a) (sksi-comparison-side b))))
      (:equal-any
       (and (consp b)
            (member (first b) (list #$TheSet #$TheList))
            (let ((value (sksi-comparison-side a)))
              (and (some (lambda (element) (sksi-values-equal? value (sksi-comparison-side element)))
                         (rest b))
                   t))))
      (t (let ((predicate (and (stringp check) (find-constant check))))
           (and predicate
                (multiple-value-bind (value valid?)
                    (ignore-errors (cyc-evaluate (list predicate a b)))
                  (and valid? value t))))))))

(defun sksi-tree-variables (tree)
  (cond ((variable-p tree) (list tree))
        ((consp tree) (union (sksi-tree-variables (car tree)) (sksi-tree-variables (cdr tree))))
        (t nil)))

(defun sksi-join-single-column (expression)
  "The one column EXPRESSION is made of, when it is a term with exactly one
physical value in it and nothing to evaluate; else NIL."
  (let ((columns nil))
    (labels ((walk (object)
               (cond ((sksi-physical-value-p object) (push (third object) columns))
                     ((consp object) (walk (car object)) (walk (cdr object))))))
      (walk expression))
    (and (= 1 (length columns))
         (not (sksi-evaluated-expression? expression))
         (first columns))))

(defun sksi-join-template (expression)
  "EXPRESSION with its physical value replaced by a mark: two terms made the
same way from a column have the same template."
  (cond ((sksi-physical-value-p expression) :column)
        ((consp expression) (cons (sksi-join-template (car expression))
                                  (sksi-join-template (cdr expression))))
        (t expression)))

(defun sksi-join-literal-plan (asent)
  "How the one database source that answers ASENT answers it: a plist of
:SOURCE, :SENTENCE, :DECODINGS, :CONSTRAINTS (column values the literal
fixes) and :VARIABLES, an alist from each variable of ASENT to (KIND COLUMN
TEMPLATE) with KIND :BARE or :TERM. NIL when the conditions at the head of
this file do not hold for it."
  (let ((found nil) (count 0)
        (predicate (atomic-sentence-predicate asent)))
    (dolist (source *sksi-sources*)
      (when (and (sksi-source-active? source)
                 (ignore-errors (sksi-source-visible? (sksi-source-ks source))))
        (loop for meaning in (sksi-source-description (sksi-source-ks source))
              do (when (and (eq (first (first meaning)) predicate)
                            (= (length (first meaning)) (length asent)))
                   (incf count)
                   (setf found (cons source meaning))))))
    (when (and (= count 1)
               (member (sksi-source-driver (car found))
                       '(:sqlite :postgresql :mysql :sparql :csv :ntriples :memory :function))
               (fort-p predicate)
               (zerop (or (ignore-errors (with-every-mt-relevant (num-predicate-extent-index predicate))) 1)))
      (destructuring-bind (source sentence decodings &optional condition) found
        (let ((constraints (sksi-column-constraints asent sentence decodings))
              (condition-constraints (sksi-condition-constraints condition decodings))
              (variables nil))
          (when (and (listp constraints)
                     ;; every part of the condition must be one the statement carries
                     (= (length condition-constraints) (length (sksi-condition-conjuncts condition))))
            (loop for pattern in (rest sentence)
                  for arg in (rest asent)
                  do (cond ((variable-p arg)
                            (let* ((expression (and (sksi-logical-value-p pattern)
                                                    (cdr (assoc pattern decodings :test #'equal))))
                                   (column (and expression (sksi-join-single-column expression))))
                              (unless column (return-from sksi-join-literal-plan nil))
                              ;; a column with a code mapping is not compared in the store
                              (when (assoc column (cdr (assoc :mappings decodings)) :test #'string=)
                                (return-from sksi-join-literal-plan nil))
                              (let ((entry (list (if (sksi-physical-value-p expression) :bare :term)
                                                 column (sksi-join-template expression)))
                                    (old (assoc arg variables)))
                                ;; the variable twice in one literal: the same column and make
                                (cond ((null old) (push (cons arg entry) variables))
                                      ((not (equal (cdr old) entry))
                                       (return-from sksi-join-literal-plan nil))))))
                           ((not (fully-bound-p arg))
                            (return-from sksi-join-literal-plan nil))))
            (list :source source :sentence sentence :decodings decodings
                  :constraints (union constraints condition-constraints :test #'equal)
                  :variables (nreverse variables))))))))

(defparameter *sksi-local-drivers* '(:csv :ntriples :memory :function)
  "The kinds of source whose rows Clyc holds or fetches itself; a conjunction over them is joined here.")

(defun sksi-local-source? (source)
  (and (member (sksi-source-driver source) *sksi-local-drivers*) t))

(defun sksi-same-database? (a b)
  (or (eq a b)
      (and (not (sksi-local-source? a))
           (eq (sksi-source-driver a) (sksi-source-driver b))
           (equal (sksi-source-spec a) (sksi-source-spec b)))))

(defun sksi-joinable? (a b)
  "Whether literals of the sources A and B can be answered together: tables
of one database or one endpoint (one statement), or two sources whose rows
are here (files, tables in memory, functions), which are joined in Lisp."
  (or (sksi-same-database? a b)
      (and (sksi-local-source? a) (sksi-local-source? b))))

;;; The same plan for sources whose rows are here. The engine would join
;;; them literal by literal, one small problem for each row of the first
;;; literal: with a file of 150,000 rows that either passes the productivity
;;; limit (and then the question gives nothing, without a word) or, with the
;;; limit lifted, takes minutes. Here the rows of each literal are fetched
;;; once and joined by hashing on the columns the shared variables stand in.

(defun sksi-local-join-rows (plan)
  "The rows of PLAN over local sources, in the shape a database gives them
for SKSI-JOIN-STATEMENT: for each table literal in order, the values of all
the columns of its source."
  (let* ((literals (getf plan :literals))
         (tables (remove-if-not (lambda (literal) (eq :table (first literal))) literals))
         (comparisons (remove-if-not (lambda (literal)
                                       (and (eq :compare (first literal))
                                            (not (eq :check (third literal)))))
                                     literals))
         ;; for each table literal: (ALIAS ROWS VARIABLE-COLUMNS)
         (parts (mapcar (lambda (literal)
                          (destructuring-bind (asent literal-plan alias) (rest literal)
                            (declare (ignore asent))
                            (list alias
                                  (sksi-source-matching-rows (getf literal-plan :source)
                                                             (getf literal-plan :constraints))
                                  (loop for (variable nil column) in (getf literal-plan :variables)
                                        collect (cons variable column)))))
                        tables))
         (bound nil)      ; variable to (ALIAS . COLUMN), where a tuple has its value
         (tuples (list nil)) ; each an alist from ALIAS to its row
         (pending comparisons))
    (labels ((value (tuple variable)
               (let ((place (cdr (assoc variable bound))))
                 (cdr (assoc (cdr place) (cdr (assoc (car place) tuple)) :test #'string=))))
             (nothing? (value) (or (null value) (equal value "")))
             (comparison-ready? (literal)
               (every (lambda (arg) (or (realp arg) (assoc arg bound))) (rest (second literal))))
             (comparison-holds? (literal tuple)
               (destructuring-bind (asent operator &optional check) (rest literal)
                 (declare (ignore check))
                 (flet ((side (arg) (if (realp arg) arg (value tuple arg))))
                   (sksi-compare-values operator (side (second asent)) (side (third asent))))))
             (filter ()
               (let ((ready (remove-if-not #'comparison-ready? pending)))
                 (when ready
                   (setf pending (set-difference pending ready))
                   (setf tuples (remove-if-not (lambda (tuple)
                                                 (every (lambda (literal) (comparison-holds? literal tuple)) ready))
                                               tuples))))))
      (loop while parts
            do (let* ((sharing (remove-if-not (lambda (part) (some (lambda (pair) (assoc (car pair) bound)) (third part)))
                                              parts))
                      ;; the next literal: one that shares a variable with
                      ;; what is joined so far, the one with the fewest rows
                      (part (first (sort (copy-list (or sharing parts)) #'< :key (lambda (part) (length (second part))))))
                      (alias (first part))
                      (shared (remove-if-not (lambda (pair) (assoc (car pair) bound)) (third part)))
                      (joined nil) (count 0))
                 (setf parts (remove part parts))
                 (flet ((add (tuple row)
                          (when (> (incf count) *sksi-max-rows*)
                            (error "A conjunction over the sources gives more than ~:d rows." *sksi-max-rows*))
                          (push (acons alias row tuple) joined)))
                   (if (null shared)
                       ;; nothing in common (or the first literal): every pair
                       (dolist (tuple tuples)
                         (dolist (row (second part)) (add tuple row)))
                       (let ((table (make-hash-table :test #'equal)))
                         (dolist (row (second part))
                           (let ((key (loop for (nil . column) in shared
                                            for value = (cdr (assoc column row :test #'string=))
                                            if (nothing? value) do (return :nothing)
                                            collect (sksi-index-key value))))
                             (unless (eq key :nothing) (push row (gethash key table)))))
                         (dolist (tuple tuples)
                           (let ((key (loop for (variable) in shared
                                            for value = (value tuple variable)
                                            if (nothing? value) do (return :nothing)
                                            collect (sksi-index-key value))))
                             (unless (eq key :nothing)
                               (dolist (row (gethash key table)) (add tuple row))))))))
                 (setf tuples joined)
                 (loop for (variable . column) in (third part)
                       do (unless (assoc variable bound)
                            (push (cons variable (cons alias column)) bound)))
                 (filter)))
      ;; as a database gives them: the columns of each literal, in the literals' order
      (mapcar (lambda (tuple)
                (loop for literal in tables
                      append (mapcar #'cdr (cdr (assoc (fourth literal) tuple)))))
              tuples))))

(defun sksi-join-table-name (source)
  (if (eq :sqlite (sksi-source-driver source))
      (sksi-sql-identifier (sksi-source-table source))
      (sksi-postgresql-table-name (sksi-source-table source))))

(defun sksi-join-plan (contextualized-dnf-clause)
  "The plan for the whole clause, or NIL: a plist of :SOURCE, :LITERALS (for
each positive literal in order, (:TABLE ASENT PLAN) or (:COMPARE ASENT
OPERATOR)) and :VARIABLES (an alist from a variable to (ALIAS KIND COLUMN
TEMPLATE), its first place)."
  (when (and (clyc-extension-enabled? :sksi)
             *sksi-sources*
             (not *sksi-suppress?*)
             (null *sksi-only-source*)
             (null (neg-lits contextualized-dnf-clause))
             (some #'sksi-source-active? *sksi-sources*))
    (let ((literals nil) (source nil) (variables nil) (alias 0) (tables 0) (comparisons 0))
      (dolist (contextualized-asent (pos-lits contextualized-dnf-clause))
        (let* ((asent (second contextualized-asent))
               (operator (and (consp asent) (= 3 (length asent))
                              (sksi-comparison-operator (first asent)))))
          (cond (operator
                 (incf comparisons)
                 (push (list :compare asent operator) literals))
                ((and (consp asent) (= 3 (length asent))
                      (sksi-checked-comparison (first asent)))
                 ;; checked on the rows, not written into the statement
                 (incf comparisons)
                 (push (list :compare asent :check (sksi-checked-comparison (first asent)))
                       literals))
                (t
                 (let ((plan (and (consp asent) (ignore-errors (sksi-join-literal-plan asent)))))
                   (unless plan (return-from sksi-join-plan nil))
                   ;; (#$sksDoesNotAllowConjunctiveRemoval KS): never for this source
                   (when (sksi-kb-values "sksDoesNotAllowConjunctiveRemoval"
                                         (sksi-source-ks (getf plan :source)) 1 0)
                     (return-from sksi-join-plan nil))
                   ;; one table, or tables of one database (the same file, or
                   ;; the same server, database and user): one connection
                   (cond ((null source) (setf source (getf plan :source)))
                         ((not (sksi-joinable? source (getf plan :source)))
                          (return-from sksi-join-plan nil)))
                   (incf alias) (incf tables)
                   (loop for (variable kind column template) in (getf plan :variables)
                         do (let ((first-place (assoc variable variables)))
                              (cond ((null first-place)
                                     (push (list variable alias kind column template) variables))
                                    ;; used again: it must be made the same way
                                    ((not (and (eq kind (third first-place))
                                               (equal template (fifth first-place))))
                                     (return-from sksi-join-plan nil)))))
                   (push (list :table asent plan alias) literals))))))
      (when (and source
                 ;; one literal alone is answered as well without this
                 (or (> tables 1) (plusp comparisons))
                 (<= tables 8)
                 ;; a comparison compares numbers and variables that are columns
                 (every (lambda (literal)
                          (or (eq (first literal) :table)
                              ;; a checked comparison: every variable of it
                              ;; is given by a table literal
                              (and (eq (third literal) :check)
                                   (every (lambda (variable) (assoc variable variables))
                                          (sksi-tree-variables (second literal))))
                              (every (lambda (arg)
                                       (or (realp arg)
                                           (let ((place (assoc arg variables)))
                                             (and place (eq :bare (third place))))))
                                     (rest (second literal)))))
                        literals))
        (list :source source :literals (nreverse literals) :variables variables)))))

(defun sksi-join-statement (plan)
  "The SELECT of PLAN as a list of strings and (:PARAMETER VALUE) entries."
  (let* ((variables (getf plan :variables))
         (select nil) (from nil) (where nil))
    (flet ((place (alias column) (format nil "t~d.~a" alias (sksi-sql-identifier column)))
           (also (&rest parts) (setf where (append where (if where (list " AND ") nil) parts))))
      (dolist (literal (getf plan :literals))
        (ecase (first literal)
          (:table
           (destructuring-bind (asent literal-plan alias) (rest literal)
             (declare (ignore asent))
             (dolist (column (sksi-source-column-names (getf literal-plan :source)))
               (push (place alias column) select))
             (push (format nil "~a t~d" (sksi-join-table-name (getf literal-plan :source)) alias) from)
             (loop for (column . value) in (getf literal-plan :constraints)
                   do (also (format nil "~a = " (place alias column)) (list :parameter value)))
             (loop for (variable kind column) in (getf literal-plan :variables)
                   do (let ((first-place (assoc variable variables)))
                        (declare (ignorable kind))
                        (unless (and (= alias (second first-place))
                                     (string= column (fourth first-place)))
                          (also (format nil "~a = ~a" (place alias column)
                                        (place (second first-place) (fourth first-place)))))))))
          (:compare
           (destructuring-bind (asent operator &optional check) (rest literal)
             (declare (ignore check))
             (flet ((side (arg)
                      (if (realp arg)
                          (sksi-sql-literal arg)
                          (let ((first-place (assoc arg variables)))
                            (place (second first-place) (fourth first-place))))))
               (unless (eq operator :check)
                 (also (format nil "~a ~a ~a" (side (second asent)) operator (side (third asent)))))))))))
    (append (list (format nil "SELECT ~{~a~^, ~} FROM ~{~a~^, ~}" (nreverse select) (nreverse from)))
            (and where (cons " WHERE " where))
            (list (format nil " LIMIT ~d" (1+ *sksi-max-rows*))))))

(defparameter *sksi-count-cache-seconds* 60
  "How long the number of rows of a database table, asked for the planner's cost, is kept.")

(defvar *sksi-table-counts* (make-hash-table :test #'eq :weakness :key)
  "From a source to (TIME . COUNT), the number of rows its table had when last asked.")

(defun sksi-db-table-count (source)
  "The number of rows of the table of the SQL source SOURCE (one SELECT
count(*), kept *SKSI-COUNT-CACHE-SECONDS*), or NIL when it cannot be had."
  (let ((entry (gethash source *sksi-table-counts*))
        (now (get-universal-time)))
    (if (and entry (<= (- now (car entry)) *sksi-count-cache-seconds*))
        (cdr entry)
        (let ((count (ignore-errors
                      (first (first (sksi-db-run-statement-1
                                     source
                                     (list (format nil "SELECT count(*) FROM ~a"
                                                   (sksi-join-table-name source)))))))))
          (when (stringp count) (setf count (sksi-csv-number count)))
          (setf count (and (integerp count) (>= count 0) count))
          ;; a failure is kept as well, so that a store that is down is not
          ;; asked again for every literal of a plan
          (setf (gethash source *sksi-table-counts*) (cons now count))
          count))))

(defun sksi-db-run-statement (source statement)
  "The rows of STATEMENT for a conjunction; see SKSI-DB-RUN-STATEMENT-1."
  (sksi-db-run-statement-1 source statement))

(defun sksi-db-run-statement-1 (source statement)
  "The rows of STATEMENT (strings and (:PARAMETER VALUE) entries) on the
connection of SOURCE, one caller at a time, tried once more on a new
connection when it fails."
  (bt:with-lock-held ((sksi-source-lock source))
    (flet ((attempt ()
             (unless (sksi-source-handle source)
               (sksi-db-open source))
             (let ((values (loop for part in statement
                                 when (consp part) collect (second part))))
               (ecase (sksi-source-driver source)
                 (:sqlite
                  (values (sksi-sqlite-query
                           (sksi-source-handle source)
                           (format nil "~{~a~}" (mapcar (lambda (part) (if (consp part) "?" part)) statement))
                           values)))
                 (:postgresql
                  (let ((index 0))
                    (values (sksi-pg-query
                             (sksi-source-handle source)
                             (format nil "~{~a~}"
                                     (mapcar (lambda (part)
                                               (if (consp part) (format nil "$~d" (incf index)) part))
                                             statement))
                             (mapcar #'sksi-db-parameter-text values)))))
                 (:mysql
                  (values (sksi-mysql-query
                           (sksi-source-handle source)
                           (format nil "~{~a~}"
                                   (mapcar (lambda (part)
                                             (if (consp part)
                                                 (let ((value (second part)))
                                                   (sksi-sql-literal
                                                    (if (stringp value)
                                                        value
                                                        (or (sksi-csv-number (sksi-db-parameter-text value))
                                                            value))))
                                                 part))
                                           statement)))))))))
      (let ((rows (handler-case (attempt)
                    (sksi-data-error () nil)
                    (error ()
                      (sksi-db-close source)
                      (handler-case (attempt)
                        (sksi-data-error () nil)
                        (error (condition)
                          (sksi-db-close source)
                          (error condition)))))))
        (when (> (length rows) *sksi-max-rows*)
          (error "The table of ~a gives more than ~:d rows for one question."
                 (sksi-source-ks source) *sksi-max-rows*))
        rows))))

(defun sksi-run-sparql-join (source plan)
  (bt:with-lock-held ((sksi-source-lock source))
    (sksi-sparql-join-rows plan)))

(defun sksi-compare-values (operator a b)
  (and (realp a) (realp b)
       (cond ((string= operator ">") (> a b))
             ((string= operator "<") (< a b))
             ((string= operator ">=") (>= a b))
             ((string= operator "<=") (<= a b))
             ((string= operator "=") (= a b)))))

(defun removal-clyc-sksi-join-applicability (contextualized-dnf-clause)
  (and (ignore-errors (sksi-join-plan contextualized-dnf-clause))
       (list (new-subclause-spec
              nil
              (loop for index from 0 below (length (pos-lits contextualized-dnf-clause))
                    collect index)))))

(defun removal-clyc-sksi-join-cost (contextualized-dnf-clause)
  (if (ignore-errors (sksi-join-plan contextualized-dnf-clause))
      (car *sksi-function-source-cost*)
      0))

(defun removal-clyc-sksi-join-completeness ()
  :complete)

(defun removal-clyc-sksi-join-expand (contextualized-dnf-clause)
  (let ((plan (sksi-join-plan contextualized-dnf-clause)))
    (when plan
      (let* ((source (getf plan :source))
             (literals (getf plan :literals))
             ;; where the columns of each table literal start in a row
             (starts (let ((start 0))
                       (loop for literal in literals
                             when (eq :table (first literal))
                               collect (prog1 (cons (fourth literal) start)
                                         (incf start (length (sksi-source-column-names
                                                              (getf (third literal) :source))))))))
             (asents (mapcar #'second literals))
             (seen (make-hash-table :test #'equal)))
        (dolist (row (cond ((sksi-local-source? source)
                            ;; the rows are here: joined in Lisp
                            (sksi-local-join-rows plan))
                           ((eq :sparql (sksi-source-driver source))
                            ;; an endpoint: one query of several triple patterns
                            (sksi-run-sparql-join source plan))
                           (t (sksi-db-run-statement source (sksi-join-statement plan)))))
          (let ((grounds
                  (catch :sksi-join-none
                    (loop for literal in literals
                          collect (if (eq :table (first literal))
                                      (destructuring-bind (asent literal-plan alias) (rest literal)
                                        (declare (ignore asent))
                                        (let* ((columns (sksi-source-column-names (getf literal-plan :source)))
                                               (start (cdr (assoc alias starts)))
                                               (ground (sksi-ground
                                                        (getf literal-plan :sentence)
                                                        (getf literal-plan :decodings)
                                                        (mapcar #'cons columns
                                                                (subseq row start (+ start (length columns)))))))
                                          (if (consp ground)
                                              (sksi-nart-substitute ground)
                                              (throw :sksi-join-none nil))))
                                      ;; a comparison: filled in below
                                      :compare)))))
            (when grounds
              ;; the table literals fix the variables; the comparisons are then checked
              (let* ((table-asents (loop for literal in literals for asent in asents
                                         when (eq :table (first literal)) collect asent))
                     (table-grounds (remove :compare grounds))
                     (v-bindings (term-unify table-asents table-grounds t t)))
                (when v-bindings
                  (let ((filled (loop for literal in literals
                                      for asent in asents
                                      for ground in grounds
                                      collect (if (eq ground :compare)
                                                  (subst-bindings v-bindings asent)
                                                  ground))))
                    (when (and (every (lambda (literal sentence)
                                        (cond ((eq :table (first literal)) t)
                                              ((eq :check (third literal))
                                               (sksi-checked-comparison-holds? (fourth literal) sentence))
                                              (t (sksi-compare-values (third literal)
                                                                      (second sentence) (third sentence)))))
                                      literals filled)
                               (not (gethash filled seen)))
                      (setf (gethash filled seen) t)
                      (conjunctive-removal-callback
                       v-bindings
                       (mapcar (lambda (sentence) (list (make-hl-support :opaque sentence)))
                               filled))))))))))))
  nil)

(toplevel
  (inference-conjunctive-removal-module :removal-clyc-sksi-join
    (list :applicability 'removal-clyc-sksi-join-applicability
          :cost 'removal-clyc-sksi-join-cost
          :completeness-pattern '(:call removal-clyc-sksi-join-completeness)
          :expand 'removal-clyc-sksi-join-expand
          :documentation "[Clyc] EXTENSION :sksi. A conjunction of literals that one table of a registered database answers,
and of comparisons among their values, as one SELECT"
          :example "(#$and (#$age ?PERSON ?AGE) (#$livesIn ?PERSON ?CITY) (#$greaterThan ?AGE 60))"))
  (note-funcall-helper-function 'removal-clyc-sksi-join-completeness)
  (pushnew :removal-clyc-sksi-join *clyc-conjunctive-removal-modules-enabled*))

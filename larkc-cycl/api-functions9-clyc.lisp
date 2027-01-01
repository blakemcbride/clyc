;;; -*- Mode: LISP; Package: CLYC -*-
;;;
;;; [Clyc] NEW (2027-01-01). More API functions of the OpenCyc 4.0 server with
;;; no body in the LarKC release, written from the server's answers through
;;; its API port (tools/tests/real2-forms.txt). None changes the KB, reads a
;;; file or reaches outside the image.

(in-package :clyc)

(defun why-not-semantically-wf-wrt-types (sentence mt)
  "Why SENTENCE is ill formed apart from the types of its arguments: the text
EXPLANATION-OF-WHY-NOT-WFF gives for an operator that is no truth function,
a wrong number of arguments or a thing that is no formula, and NIL when the
only fault is an argument of the wrong type (as on the server:
(#$genls #$Dog #$PlanetMars) gives NIL, (#$genls #$Dog) the arity)."
  (when (member sentence (list #$True #$False))
    (error "Got a sentence that was neither atomic nor non-atomic in mt ~S: ~S" mt sentence))
  (let ((explanation (or (ignore-errors (explanation-of-why-not-wff sentence mt))
                         ;; what is given as the microtheory need not be one
                         (ignore-errors (explanation-of-why-not-wff sentence #$BaseKB)))))
    (and (stringp explanation)
         (not (search "Term " explanation :end2 (min 5 (length explanation))))
         (not (search "violates arg-" explanation))
         (not (search "-disjoint with" explanation))
         explanation)))

(defun query-term-arg-position-answerability-status (sentence arg-positions mt)
  "Each term of SENTENCE with whether a query could answer for it. With no
callback, as through the API, every one is :UNKNOWN on the server."
  (declare (ignore mt))
  (unless (listp arg-positions)
    (error "~S is not of type: LIST." arg-positions))
  (unless (listp sentence)
    (error "~S is not of type: LIST." sentence))
  (mapcar (lambda (term) (list term :unknown)) sentence))

(defun clyc-feature-expression-match-1 (expression whole)
  (cond ((symbolp expression)
         (and (member (symbol-name expression) *features*
                      :key #'symbol-name :test #'string-equal)
              t))
        ((and (consp expression) (symbolp (car expression))
              (listp (cdr (last expression))))
         (let ((operator (symbol-name (car expression)))
               (args (cdr expression)))
           (cond ((string-equal operator "AND")
                  (every (lambda (arg) (clyc-feature-expression-match-1 arg whole)) args))
                 ((string-equal operator "OR")
                  (and (some (lambda (arg) (clyc-feature-expression-match-1 arg whole)) args) t))
                 ;; of its first argument only, and of none as well (the
                 ;; server gives T for (NOT) and for (NOT :A :B))
                 ((string-equal operator "NOT")
                  (not (clyc-feature-expression-match-1 (car args) whole)))
                 (t (error "~S is not a well-formed feature expression" whole)))))
        (t (error "~S is not a well-formed feature expression" whole))))

(defun feature-expression-match (expression)
  "Whether the feature expression EXPRESSION (a feature name, or AND, OR or
NOT of feature expressions, the operators as keywords or plain symbols)
holds of this image's features. These are SBCL's, so a feature of the
server's Java runtime (:SL2JAVA) does not hold here."
  (clyc-feature-expression-match-1 expression expression))

(defun pph-output-map-get-string-offset (output-map)
  "The offset at which the strings of OUTPUT-MAP begin: 0 for anything, as on the server."
  (declare (ignore output-map))
  0)

(defun run-all-inference-unit-tests (&rest ignore)
  "The test suites are not part of OpenCyc: :NOT-RUN, as on the server."
  (declare (ignore ignore))
  :not-run)

(defun run-all-evaluatable-relation-tests (&rest ignore)
  (declare (ignore ignore))
  :not-run)

(defun run-all-removal-module-tests (&rest ignore)
  (declare (ignore ignore))
  :not-run)

(defun run-link-parser-tests ()
  :not-run)

(defun new-adhoc-isa-concept-filter-spec (collection &optional (mt #$InferencePSC))
  "The concept filter for the instances of COLLECTION, as the server builds it."
  (list #$ConceptFilterSpecificationWithMtFn
        (list #$TheSetOf '?term (list #$isa '?term collection))
        #$ConceptOnlyFilterParameter
        #$TriggerFromConcept
        mt))

(defun rtp-syntactic-constraint (category)
  "The template parser has no syntactic constraints in OpenCyc: NIL for anything."
  (declare (ignore category))
  nil)

(defun hl-wff? (cnf &optional mt)
  "Whether CNF has the form of an HL clause, a list of the negative and the
positive literals. The types of the arguments are not looked at (the server
gives T for (NIL ((#$isa #$Dog #$Dog))))."
  (declare (ignore mt))
  (unless (listp cnf)
    (error "~S is not of type: LIST." cnf))
  (unless (listp (first cnf))
    (error "~S is not of type: LIST." (first cnf)))
  (flet ((literals? (object)
           (and (listp object)
                (every (lambda (literal)
                         (and (consp literal)
                              (or (fort-p (car literal)) (variable-p (car literal))
                                  (ignore-errors (el-var? (car literal))))))
                       object))))
    (and (= 2 (length cnf))
         (literals? (first cnf))
         (literals? (second cnf))
         t)))

;;; Second batch (2027-01-01), each from the server's answers. The PRINT-
;;; functions of the server (PRINT-ASSERT, PRINT-KILL, PRINT-CREATE ...) are
;;; not here: they carry the operation out (PRINT-KILL killed #$Dog on the
;;; throwaway server, PRINT-CREATE made a constant), and stay undefined.

(defun default-reformulator-mode-precedence (mode)
  "OpenCyc has no reformulator modes: NIL for anything."
  (declare (ignore mode))
  nil)

(defun show-remote-user (user)
  "There is no remote user outside a page request: NIL."
  (declare (ignore user))
  nil)

(defun enforce-must (test format-string &rest arguments)
  "NIL when TEST holds; otherwise an error whose text is FORMAT-STRING with ARGUMENTS."
  (unless (stringp format-string)
    (error "~S is not of type: STRING." format-string))
  (unless test
    (error "~?" format-string arguments))
  nil)

(defun report-error (format-string &rest arguments)
  "Not implemented on the server, which signals this error for any arguments."
  (declare (ignore format-string arguments))
  (error "Unimplemented method : UserIO.report_error()."))

(defun typed-denots-of-string-at-place (string type place)
  "The one reading the server gives for a name with no entry of its own: the
thing named STRING among the instances of TYPE in PLACE."
  (unless (typep string 'sequence)
    (error "~S is not of type: SEQUENCE." string))
  (list (list #$InstanceNamedFn string
              (list #$SubcollectionOfWithRelationToFn type #$inRegion place))))

(defun nl-trie-semtrans-templates-of-string (string)
  "OpenCyc's lexicon has no semantic translation templates in its trie: NIL."
  (unless (typep string 'sequence)
    (error "~S is not of type: SEQUENCE." string))
  nil)

(defun nl-trie-search (string)
  "The assertions that give STRING as a name of a term, whatever its case:
those of #$prettyString and #$prettyString-Canonical (the lexicon OpenCyc
has). Read from the table DENOTS-OF-STRING keeps."
  (unless (typep string 'sequence)
    (error "~S is not of type: SEQUENCE." string))
  (and (stringp string)
       (string/= "" (clyc-denots-key string))
       (let ((key (clyc-denots-key string))
             (result nil))
         (dolist (entry (gethash key (denots-of-string-table)))
           (dolist (pred (cdr entry))
             (dolist (assertion (with-every-mt-relevant
                                  (gather-gaf-arg-index (car entry) 1 pred)))
               (let ((stored (ignore-errors (gaf-arg2 assertion))))
                 ;; a stored "the Lamborghini" is found by "Lamborghini" as
                 ;; well, as on the server
                 (when (and (stringp stored)
                            (let ((stored-key (clyc-denots-key stored)))
                              (or (string= key stored-key)
                                  (string= (concatenate 'string "the " key) stored-key))))
                   (pushnew assertion result))))))
         (nreverse result))))

;;; Third batch (2027-01-01).

(defun fi-rename-variables-int (assertion new-variables &optional mt)
  "The FI form of CYC-RENAME-VARIABLES, which does the work."
  (cyc-rename-variables assertion new-variables mt))

(defun filter-terms-for-arg-constraints (terms relation argnum constraints)
  "On the server this gives back its last argument, which must be a list,
whatever the terms and the place are (NIL for NIL); the filtering is not in
OpenCyc."
  (declare (ignore terms relation argnum))
  (unless (listp constraints)
    (error "~S is not of type: LIST." constraints))
  constraints)

(defun filter-terms-for-arg-constraints-at-argpos (terms sentence arg-position constraints)
  (declare (ignore terms sentence arg-position))
  (unless (listp constraints)
    (error "~S is not of type: LIST." constraints))
  constraints)

(defun get-schedules-for-cycl-query (query)
  "OpenCyc keeps no scheduled queries: NIL for anything."
  (declare (ignore query))
  nil)

(defun pph-phrase-output-list-string (output-list)
  (unless (listp output-list)
    (error "~S is not of type: LIST." output-list))
  nil)

(defun simple-boolean-query-external-id (id-string properties)
  "Meant to ask the sentence with the compact id ID-STRING. The server wraps
what the id names in a list and so refuses every sentence; the same answer
is given here."
  (unless (typep id-string 'sequence)
    (error "~S is not of type: SEQUENCE." id-string))
  (unless (listp properties)
    (error "~S is not of type: LIST." properties))
  (when properties
    (error "~S is not of type: SEQUENCE." (first properties)))
  (let ((decoded (ignore-errors
                  (flexi-streams:with-input-from-sequence (stream (url-safe-base64-bytes id-string))
                    (cfasl-input stream)))))
    (list :error (format nil "The sentence ~S is not a valid CycL sentence." (list decoded)))))

(defmacro do-indexed-terms ((var &optional (progress-message "mapping Cyc indexed terms")) &body body)
  "BODY for every indexed term, the constants and the reified function terms."
  `(do-forts (,var ,progress-message) ,@body))

(defmacro do-all-fort-quoted-instances ((var collection &optional mt tv done) &body body)
  "BODY for every reified term that is a quoted instance of COLLECTION."
  (declare (ignore done))
  `(dolist (,var (all-quoted-instances ,collection ,mt ,tv))
     (when (fort-p ,var) ,@body)))

;;; Fourth batch (2027-01-01): the XML functions of the old browser tools.
;;; On the server each writes its XML to the page being made and gives NIL;
;;; called through the API there is no page, and NIL is all there is.

(defun clyc-xml-string-argument (object)
  (unless (typep object 'sequence)
    (error "~S is not of type: SEQUENCE." object)))

(defun xml-get-genls (&optional (string nil given?))
  (when given? (clyc-xml-string-argument string))
  nil)

(defun xml-get-isas (&optional (string nil given?))
  (when given? (clyc-xml-string-argument string))
  nil)

(defun xml-get-upwards-closure (&optional (string nil given?))
  (when given? (clyc-xml-string-argument string))
  nil)

(defun xml-get-genls-from-string (&optional (string nil given?))
  (when given? (clyc-xml-string-argument string))
  nil)

(defun xml-get-isas-from-string (&optional (string nil given?))
  (when given? (clyc-xml-string-argument string))
  nil)

(defun xml-get-upwards-closure-from-string (&optional (string nil given?))
  (when given? (clyc-xml-string-argument string))
  nil)

(defun xml-complete (string)
  (clyc-xml-string-argument string)
  nil)

(defun xml-query-variable (&optional (variable nil given?))
  (when given? (clyc-xml-string-argument variable))
  nil)

(defun serialize-external-xml-tag-for-cycl-term (term)
  (when (null term)
    (error "Got invalid type for object: NIL."))
  nil)

(defun make-date-relative-guid (year month day number)
  "Not implemented on the server, which signals this error."
  (declare (ignore year month day number))
  (error "Unimplemented method : Guids.make_date_relative_guid()."))

(defun reset-term-classification-tree ()
  "OpenCyc keeps no classification tree: NIL."
  nil)

;;; Fifth batch (2027-01-01).

(defun new-adhoc-concept-filter-spec (terms &optional (mt #$InferencePSC))
  "The concept filter for just TERMS. (The server prints an unbound symbol
in the microtheory's place; #$InferencePSC, as NEW-ADHOC-ISA-CONCEPT-FILTER-SPEC
has it, stands there.)"
  (list #$ConceptFilterSpecificationWithMtFn terms
        #$ConceptOnlyFilterParameter #$TriggerFromConcept mt))

(defun new-adhoc-genls-concept-filter-spec (collection &optional (mt #$InferencePSC))
  "The concept filter for the kinds of COLLECTION."
  (list #$ConceptFilterSpecificationWithMtFn
        (list #$TheSetOf '?term (list #$genls '?term collection))
        #$ConceptOnlyFilterParameter #$TriggerFromConcept mt))

(defun canon-assert-isomorphic? (sentence-1 sentence-2 &optional mt)
  "On the server NIL for every pair of sentences asked, the same sentence
twice and a renaming of its variables included, and T for two equal atoms;
the comparison of canonical forms is not in OpenCyc."
  (declare (ignore mt))
  (and (atom sentence-1) (atom sentence-2) (equal sentence-1 sentence-2)))

(defun canonicalize-and-return-skolem-vars (sentence &optional mt)
  "The canonical clauses of SENTENCE, each with its variable bindings when
it has any; a skolem term is among them as (?SKOLEMFUNCTIONFN . VAR)."
  (when (consp sentence)
    (mapcar (lambda (entry)
              (if (and (consp entry) (second entry))
                  entry
                  (list (first entry))))
            (el-to-hl sentence mt))))

(defun guest-warn (&optional message)
  "A warning for a guest user; nobody logs in to Clyc. NIL."
  (declare (ignore message))
  nil)

(defun ensure-private-stream (stream)
  "STREAM when it is one, NIL otherwise (the server's NIL for NIL)."
  (and (streamp stream) stream))

(defun get-kb-mini-dump-timestamp ()
  "The universal time now: no mini dump of the KB is kept."
  (get-universal-time))

(defun cyc-find-constant (&optional name)
  "On the server every call signals this error, whatever is given."
  (declare (ignore name))
  (error "Arg1 of FindConstantFn must be a string: NIL."))

(defun kb-lookup-kb-hl-supports-mentioning-term (term)
  "The stored HL supports whose sentence mentions TERM."
  (and (fort-p term)
       (ignore-errors (lookup-kb-hl-supports-mentioning-term term))))

;;; Sixth batch (2027-01-01).

;; (PRINT-NOT-READABLE is a condition of Common Lisp: its name cannot be a
;; function here.)

(defun check-denot (string denot mt &optional flag)
  "NIL on the server for every call tried, a true denotation included."
  (declare (ignore string denot mt flag))
  nil)

(defun relational-noun-possessed-argnums (pred mt term argnum-1 argnum-2)
  "NIL on the server for every call tried; OpenCyc has no relational nouns."
  (declare (ignore pred mt term argnum-1 argnum-2))
  nil)

(defun html-generate-phrase (object &optional (mt nil mt-given?))
  "The English for OBJECT as HTML: a constant's phrase is a link to its page
in the browser, a string or a number stands as it is."
  (declare (ignore mt))
  (cond ((and (constant-p object) mt-given?) (constant-name object))
        ((constant-p object)
         (format nil "<a href=\"cg?CB-CF&~a\" target=\"_self\">~a</a>"
                 (constant-internal-id object)
                 (or (ignore-errors (generate-phrase object)) (constant-name object))))
        ((stringp object) object)
        (t (princ-to-string object))))

(defun pph-output-map-get-arg-position (map)
  (unless (listp map)
    (error "~S is not of type: LIST." map))
  nil)

(defun pph-output-map-to-html (map)
  (unless (listp map)
    (error "~S is not of type: LIST." map))
  "")

(defun pph-output-map-to-text (map)
  (unless (listp map)
    (error "~S is not of type: LIST." map))
  nil)

(defun pph-output-map-get-items (map)
  (unless (listp map)
    (error "~S is not of type: LIST." map))
  nil)

(defun show-generation-function-documentation (&optional function)
  "It writes to the page being made; NIL."
  (declare (ignore function))
  nil)

(defun set-task-processor-verbosity (level)
  "Clyc's task processors write no trace: NIL, as on the server."
  (declare (ignore level))
  nil)

(defun report-file-not-available (name)
  "It writes a notice to the page being made; NIL."
  (declare (ignore name))
  nil)

(defun get-all-sdbc-database-sub-protocols ()
  "The database kinds the server's SDBC layer names."
  (list "sybase-iq" "db2" "st" "derby" "sybase" "odbc" "microsoft-sqlserver" "sqlserver"
        "oracle" "mysql" "postgresql"))

(defmacro verify-in-api (form)
  "NIL on the server for any form, which is not evaluated."
  (declare (ignore form))
  nil)

;;; Seventh batch (2027-01-01).

(defun html-generate-text (object &optional (mt nil mt-given?))
  "The English for OBJECT as an HTML sentence: as HTML-GENERATE-PHRASE, with a
capital first letter and a full stop."
  (declare (ignore mt))
  (flet ((capital (string)
           (if (plusp (length string))
               (concatenate 'string (string (char-upcase (char string 0))) (subseq string 1))
               string)))
    (cond ((and (constant-p object) mt-given?)
           (format nil "~a." (constant-name object)))
          ((constant-p object)
           (format nil "<a href=\"cg?CB-CF&~a\" target=\"_self\">~a</a>."
                   (constant-internal-id object)
                   (capital (or (ignore-errors (generate-phrase object)) (constant-name object)))))
          ((stringp object) (format nil "~a." (capital object)))
          (t (format nil "~a." object)))))

(defun num-hlmt-index (mt)
  "The number of assertions at the microtheory index of MT. (For a
microtheory whose assertions are not indexed by it, as #$BaseKB, the server
gives a small number of another kind, 604; 0 here.)"
  (if (fort-p mt) (num-mt-index mt) 0))

;;; Eighth batch (2027-01-01): the store-level functions of the stored HL
;;; supports (a support that is not an assertion, kept because a deduction
;;; rests on it), over the structures of kb-hl-supports.lisp. They are the
;;; fellows of KB-CREATE-ASSERTION and the like: the layer the HL storage
;;; modules call.

(defun clyc-kb-hl-support-checked (kb-hl-support)
  (unless (kb-hl-support-p kb-hl-support)
    (error "~S is not of type STRUCTURE." kb-hl-support))
  kb-hl-support)

(defun kb-create-kb-hl-support (hl-support justification)
  "A new stored support for HL-SUPPORT, justified by JUSTIFICATION."
  (create-kb-hl-support hl-support justification))

(defun kb-remove-kb-hl-support (kb-hl-support)
  (remove-kb-hl-support (clyc-kb-hl-support-checked kb-hl-support)))

(defun kb-rejustify-kb-hl-support (kb-hl-support)
  (tms-rejustify-kb-hl-support (clyc-kb-hl-support-checked kb-hl-support)))

(defun kb-lookup-kb-hl-support (hl-support)
  "The stored support for HL-SUPPORT, a list (MODULE SENTENCE MT TV), or NIL."
  (destructuring-bind (&optional module sentence mt tv &rest more) (and (listp hl-support) hl-support)
    (declare (ignore module sentence mt tv))
    (when (or more (not (= (length hl-support) 4)))
      (error "The value ~S failed to match the pattern (MODULE SENTENCE MT TV)." hl-support)))
  (lookup-kb-hl-support hl-support))

(defun kb-kb-hl-support-argument (kb-hl-support)
  "The deduction that justifies KB-HL-SUPPORT."
  (kb-hl-support-content-get-argument
   (kb-hl-support-content (clyc-kb-hl-support-checked kb-hl-support))))

(defun kb-kb-hl-support-arguments (kb-hl-support)
  (let ((argument (kb-kb-hl-support-argument kb-hl-support)))
    (and argument (list argument))))

(defun kb-kb-hl-support-dependents (kb-hl-support)
  "The deductions that rest on KB-HL-SUPPORT."
  (set-contents-element-list
   (kb-hl-support-content-get-dependents
    (kb-hl-support-content (clyc-kb-hl-support-checked kb-hl-support)))))

(defun kb-kb-hl-support-set-argument (kb-hl-support deduction)
  (kb-hl-support-content-set-argument
   (kb-hl-support-content (clyc-kb-hl-support-checked kb-hl-support)) deduction)
  kb-hl-support)

(defun kb-kb-hl-support-set-dependents (kb-hl-support dependents)
  (kb-hl-support-content-set-dependents
   (kb-hl-support-content (clyc-kb-hl-support-checked kb-hl-support)) dependents)
  kb-hl-support)

(defun kb-kb-hl-support-add-dependent (kb-hl-support deduction)
  (kb-hl-support-add-dependent (clyc-kb-hl-support-checked kb-hl-support) deduction)
  kb-hl-support)

;;; The helpers of the server's test files, which answer NIL for anything.

(defun test-error (message)
  (declare (ignore message))
  nil)

(defun test-verify (value message)
  (declare (ignore value message))
  nil)

(defun test-verify-new (value message)
  (declare (ignore value message))
  nil)

(defun uncanon-test (sentence mt)
  "T when SENTENCE is taken apart and put together again in MT; an error
for what is no sentence or is not well formed there."
  (unless (consp sentence)
    (error "Expected a cons, got ~S" sentence))
  (unless (el-wff-assertible? sentence mt)
    (error "Formula ~S was not well formed." sentence))
  t)

;;; Ninth batch (2027-01-01).

(defun kb-remove-nart (nart)
  "Take the reified function term NART out of the KB (the store-level
fellow of KB-CREATE-NART)."
  (unless (nart-p nart)
    (error "~S is not of type STRUCTURE." nart))
  (remove-nart nart))

(defun kb-timestamp-asserted-assertion (assertion who when why second)
  "Stamp the asserted ASSERTION with the cyclist, the day, the purpose and
the second."
  (timestamp-asserted-assertion assertion who when why second))

(defvar *clyc-low-memory-callbacks* nil
  "Functions registered with REGISTER-LOW-MEMORY-CALLBACK. Clyc raises no
low-memory event, so none is called.")

(defun register-low-memory-callback (function)
  "Note FUNCTION, the name of a defined function, to be called when memory
runs low; NIL. (SBCL signals no such event to Clyc: the list is kept and
nothing calls it.)"
  (cond ((and (symbolp function) function (fboundp function))
         (pushnew function *clyc-low-memory-callbacks*)
         nil)
        ((and (symbolp function) function)
         (error "~S is not fboundp." function))
        (t (error "~S is not of type: FUNCTION." function))))

(defun regex-version ()
  "What does the regular expressions here. (The server answers \"Native
Java Regular Expressions\".)"
  "Clyc regular expressions (Common Lisp)")

(defmacro ctime (place &body body)
  "[Cyc] Execute BODY and set PLACE, a variable, to the seconds it took."
  (cond ((null place) `(error "Nihil ex nihil; can't set NIL."))
        ((not (symbolp place)) `(error "~S is not of type: SYMBOL." ',place))
        (t (let ((start (gensym "START")))
             `(let ((,start (get-internal-real-time)))
                ,@body
                (setq ,place (/ (float (- (get-internal-real-time) ,start))
                                internal-time-units-per-second))
                nil)))))

;;; Tenth batch (2027-01-01).

(macrolet ((def (name key)
             `(defmacro ,name (interpretation value)
                "[Clyc] Set this part of INTERPRETATION, a variable that holds the
property list of an interpretation, to VALUE; the new list."
                (unless (and interpretation (symbolp interpretation))
                  (error "Nihil ex nihil; can't set ~S." interpretation))
                `(setf ,interpretation
                       (let ((plist (copy-list ,interpretation)))
                         (if (loop for tail on plist by #'cddr thereis (eq (car tail) ,',key))
                             (progn (setf (getf plist ,',key) ,value) plist)
                             (append plist (list ,',key ,value))))))))
  (def set-nl-interp-cycl :cycl)
  (def set-nl-interp-weight :weight)
  (def set-nl-interp-head-inflections :inflections)
  (def set-nl-interp-justification :justification)
  (def set-nl-interp-phrase-types :phrase-types)
  (def set-nl-interp-pragmatics :pragmatics))

(defun subindex-leaves (subindex)
  "[Cyc] The indexing leaves (assertions) anywhere below SUBINDEX, a term's
index or a part of one."
  (cond ((intermediate-index-p subindex)
         (let ((result nil))
           (maphash (lambda (key below)
                      (declare (ignore key))
                      (setf result (nconc result (subindex-leaves below))))
                    (intermediate-index-dictionary subindex))
           result))
        ((consp subindex) (copy-list subindex)) ; a simple index: the assertions themselves
        ((final-index-p subindex)
         (copy-list (set-element-list subindex)))
        (t (error "~S is not of type STRUCTURE." subindex))))

(defmacro with-space-profiling ((&key stream) &body body)
  "[Cyc] Execute BODY, reporting the space it used on STREAM. (The report is
a piece the OpenCyc server lacks: ADD-SPACE-PROBE is not defined there, and
every use is an error. Here BODY is run and nothing is reported.)"
  (declare (ignore stream))
  `(progn ,@body))

(defun nav-malformed-link (link)
  "A page of the navigator for a link it cannot follow; outside a page
request there is no stream to write it to, which is the server's error."
  (declare (ignore link))
  (error "Got invalid type for object: NIL. Wanted type: STREAMP Actual type: NIL"))

;;; Macros that set a scene for a part of the server Clyc does not have:
;;; the body is run (the server's answers for each are in real2).

(defmacro with-termination-on-lost-connection (&body body)
  "The value of the first form of BODY, and 0 with no form, as on the server."
  (if body `(prog1 ,@body) 0))

(defmacro with-all-spec-predicates (predicate &body body)
  `(progn ,predicate nil ,@body))

(defmacro with-pph-demerit-cutoff ((&optional cutoff) &body body)
  `(progn ,cutoff ,@body))

(defmacro with-role-player-instance-level-relations ((relations) &body body)
  `(progn ,relations ,@body))

(defmacro with-role-player-type-level-relations ((relations) &body body)
  `(progn ,relations ,@body))

(defmacro with-sub-situation-instance-level-relations ((relations) &body body)
  `(progn ,relations ,@body))

(toplevel
  (dolist (name '(why-not-semantically-wf-wrt-types query-term-arg-position-answerability-status
                  feature-expression-match pph-output-map-get-string-offset
                  run-all-inference-unit-tests run-all-evaluatable-relation-tests
                  run-all-removal-module-tests run-link-parser-tests
                  new-adhoc-isa-concept-filter-spec
                  rtp-syntactic-constraint hl-wff?
                  default-reformulator-mode-precedence show-remote-user enforce-must
                  report-error typed-denots-of-string-at-place
                  nl-trie-semtrans-templates-of-string nl-trie-search
                  fi-rename-variables-int filter-terms-for-arg-constraints
                  filter-terms-for-arg-constraints-at-argpos get-schedules-for-cycl-query
                  pph-phrase-output-list-string simple-boolean-query-external-id
                  xml-get-genls xml-get-isas xml-get-upwards-closure xml-get-genls-from-string
                  xml-get-isas-from-string xml-get-upwards-closure-from-string xml-complete
                  xml-query-variable serialize-external-xml-tag-for-cycl-term
                  make-date-relative-guid reset-term-classification-tree
                  new-adhoc-concept-filter-spec new-adhoc-genls-concept-filter-spec
                  canon-assert-isomorphic? canonicalize-and-return-skolem-vars guest-warn
                  ensure-private-stream get-kb-mini-dump-timestamp cyc-find-constant
                  kb-lookup-kb-hl-supports-mentioning-term
                  check-denot relational-noun-possessed-argnums
                  html-generate-phrase pph-output-map-get-arg-position pph-output-map-to-html
                  pph-output-map-to-text pph-output-map-get-items
                  show-generation-function-documentation set-task-processor-verbosity
                  report-file-not-available get-all-sdbc-database-sub-protocols
                  html-generate-text num-hlmt-index
                  kb-create-kb-hl-support kb-remove-kb-hl-support kb-rejustify-kb-hl-support
                  kb-lookup-kb-hl-support kb-kb-hl-support-argument kb-kb-hl-support-arguments
                  kb-kb-hl-support-dependents kb-kb-hl-support-set-argument
                  kb-kb-hl-support-set-dependents kb-kb-hl-support-add-dependent
                  test-error test-verify test-verify-new uncanon-test
                  kb-remove-nart kb-timestamp-asserted-assertion
                  register-low-memory-callback regex-version
                  subindex-leaves nav-malformed-link))
    (register-api-predefined-function name))
  (dolist (name '(set-nl-interp-cycl set-nl-interp-weight set-nl-interp-head-inflections
                  set-nl-interp-justification set-nl-interp-phrase-types set-nl-interp-pragmatics
                  with-space-profiling ctime verify-in-api do-indexed-terms do-all-fort-quoted-instances
                  with-termination-on-lost-connection with-all-spec-predicates
                  with-pph-demerit-cutoff with-role-player-instance-level-relations
                  with-role-player-type-level-relations
                  with-sub-situation-instance-level-relations))
    (register-api-predefined-macro name)))

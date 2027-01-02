;;; -*- Mode: LISP; Package: CLYC -*-
;;;
;;; [Clyc] NEW (2026-12-31). API functions of the OpenCyc 4.0 server with no
;;; body in the LarKC release, written from the server's answers through its
;;; API port (tools/tests/real1-forms.txt). Unlike the functions of
;;; api-hollow-clyc.lisp these answer differently for different arguments.

(in-package :clyc)

;;; What a natural-language interpretation should return: a property list

(defun clyc-nl-spec-request (spec key)
  (unless (listp spec) (error "~s is not of type: LIST." spec))
  (let ((copy (copy-list spec)))
    (if (loop for tail on copy by #'cddr thereis (eq (car tail) key))
        (progn (setf (getf copy key) t)
               ;; (the server gives the list with that key alone set again)
               (loop for (k v) on copy by #'cddr
                     when (or (eq k key) v) append (list k (if (eq k key) t v))))
        (append copy (list key t)))))

(defun clyc-nl-spec-get (spec key)
  (unless (listp spec) (error "~s is not of type: LIST." spec))
  ;; (a list of odd length is searched as far as it goes, as on the server)
  (loop for tail on spec by #'cddr
        when (eq (car tail) key) return (cadr tail)))

(macrolet ((def (request return? get key)
             `(progn
                (defun ,request (spec)
                  "[Clyc] SPEC with this part of an interpretation asked for."
                  (clyc-nl-spec-request spec ,key))
                (defun ,return? (spec)
                  "[Clyc] Whether SPEC asks for this part of an interpretation."
                  (clyc-nl-spec-get spec ,key))
                (defun ,get (interpretation)
                  "[Clyc] This part of INTERPRETATION."
                  (clyc-nl-spec-get interpretation ,key)))))
  (def nl-interp-spec-request-cycl nl-interp-spec-return-cycl? get-nl-interp-cycl :cycl)
  (def nl-interp-spec-request-justification nl-interp-spec-return-justification?
       get-nl-interp-justification :justification)
  (def nl-interp-spec-request-phrase-types nl-interp-spec-return-phrase-types?
       get-nl-interp-phrase-types :phrase-types)
  (def nl-interp-spec-request-head-inflections nl-interp-spec-return-head-inflections?
       get-nl-interp-head-inflections :inflections)
  (def nl-interp-spec-request-weight nl-interp-spec-return-weight? get-nl-interp-weight :weight)
  (def nl-interp-spec-request-pragmatics nl-interp-spec-return-pragmatics?
       get-nl-interp-pragmatics :pragmatics))

(defun new-nl-interpretation-spec ()
  "[Clyc] The default: the CycL and the pragmatics."
  (list :cycl t :pragmatics t))

(defun nl-interpretation-spec-p (object)
  "[Clyc] T for a property list (a list of even length)."
  (and (listp object) (null (cdr (last object))) (evenp (length object))))

(defun nl-interpretation-p (object)
  (nl-interpretation-spec-p object))

;; (2026-12-31, second probe)
(defun new-nl-interpretation (&optional interpretation)
  "[Clyc] INTERPRETATION when it is a property list, else NIL."
  (and (consp interpretation) (nl-interpretation-p interpretation) interpretation))

(defun new-nl-output-spec (output)
  "[Clyc] OUTPUT with the default of what an interpretation returns."
  (list output (new-nl-interpretation-spec)))

;;; The paraphraser's output maps: (CYCL (STRING ...) ...)

(defun pph-output-map-get-cycl (map)
  (unless (listp map) (error "~s is not of type: LIST." map))
  (first map))

(defun pph-output-map-get-string (map)
  (unless (listp map) (error "~s is not of type: LIST." map))
  (let ((second (second map)))
    (unless (listp second) (error "~s is not of type: LIST." second))
    (first second)))

(defun pph-output-maps-p (object)
  "[Clyc] ASSUMPTION: the server said yes to the empty list only, and no to
every list tried for PPH-OUTPUT-MAP-P."
  (null object))

;;; Small list accessors

(defun interval-token-value (token)
  "[Clyc] The third element of TOKEN."
  (cond ((listp token) (third token))
        ((stringp token) (char token 2))
        (t (error "~s is not of type: LIST." token))))

(defun string-token-value (token)
  "[Clyc] TOKEN without its first element."
  (unless (listp token) (error "~s is not of type: LIST." token))
  (rest token))

(defun failing-it-form-identifier (form &optional more)
  (list* nil form more))

(defun tl-assertion-term-to-el (term)
  "[Clyc] (#$ist MT FORMULA) from a term (FUNCTION MT FORMULA)."
  (list #$ist
        (and (consp term) (second term))
        (and (consp term) (third term))))

;;; English

(defun generate-text (object)
  "[Clyc] The phrase for OBJECT as a sentence of text: a capital first and a
full stop. A string is taken as it is."
  (let ((phrase (cond ((stringp object) object)
                      ((numberp object) (princ-to-string object))
                      ((and (symbolp object) object) (pph-symbol-string object))
                      (t (generate-phrase object)))))
    (when (and (stringp phrase) (plusp (length phrase)))
      (concatenate 'string (string (char-upcase (char phrase 0))) (subseq phrase 1) "."))))

(defun pph-symbol-string (object)
  "[Clyc] How a symbol or a constant is named in a paraphrase; NIL for a
string or a number."
  (cond ((null object) "NIL")
        ((keywordp object) (format nil ":~a" (symbol-name object)))
        ((symbolp object) (format nil "the symbol ~a" (symbol-name object)))
        ((fort-p object) (generate-phrase object))
        (t nil)))

(defun pph-identify-type (object)
  "[Clyc] The kinds of thing OBJECT is for the paraphraser, most specific
first. ASSUMPTION beyond what was asked of the server (constants, function
terms, the logical operators, quantifiers, atomic sentences, strings, numbers
and symbols): any other function term is a plain :NAUT."
  (flet ((isa-in-any? (term col)
           (and (fort-p term) (ignore-errors (with-all-mts (isa? term col))))))
    (cond ((constant-p object) '(:constant :object))
          ((nart-p object) '(:nart :object))
          ((stringp object) '(:string :object))
          ((floatp object) '(:float :number :object))
          ((numberp object) '(:number :object))
          ((null object) '(:list :object))
          ((keywordp object) '(:keyword :symbol :object))
          ((and (symbolp object) (el-var? object)) '(:variable :symbol :object))
          ((symbolp object) '(:non-cycl-symbol :symbol :object))
          ((consp object)
           (let ((head (car object)))
             (cond ((member head (list #$and #$or)) '(:coordination :cycl-sentence :list :object))
                   ((eq head #$not) '(:simple-negation :negation :cycl-sentence :list :object))
                   ((eq head #$implies) '(:implication :cycl-sentence :list :object))
                   ((eq head #$thereExists) '(:existential :cycl-sentence :list :object))
                   ((eq head #$forAll) '(:universal :cycl-sentence :list :object))
                   ((eq head #$equiv) '(:cycl-sentence :list :object))
                   ((eq head #$YearFn) '(:year-naut :date-naut :naut :list :object))
                   ((isa-in-any? head #$RuleMacroPredicate)
                    '(:rmp-sentence :atomic-sentence :cycl-sentence :list :object))
                   ((isa-in-any? head #$Predicate) '(:atomic-sentence :cycl-sentence :list :object))
                   ((isa-in-any? head #$CollectionDenotingFunction)
                    '(:collection-denoting-nat :naut :list :object))
                   ((isa-in-any? head #$Function-Denotational) '(:naut :list :object))
                   (t '(:list :object)))))
          (t '(:object)))))

;;; The installation

(defun cyc-revision-string-s1p-format ()
  "[Clyc] The revision as sMAJORpMINOR."
  (destructuring-bind (major minor &rest more) (cyc-revision-numbers)
    (declare (ignore more))
    (format nil "s~dp~d" major minor)))

(defun cyc-html-feature ()
  "[Clyc] T: there is an HTML browser."
  t)

;;; The parameters of a paraphrase (2026-12-31, third probe): a table, and
;;; one function for each parameter that puts a value in it and gives the
;;; table back. The server prints the table as #<... (EQL ALIST) size=N>.
;;; Clyc's generator does not read most of them yet.

(defun new-pph-parameters (&optional property-list)
  "[Clyc] A new table of paraphrase parameters, filled from PROPERTY-LIST."
  (unless (listp property-list) (error "~s is not of type: LIST." property-list))
  (let ((table (make-hash-table :test #'eql)))
    (loop for (key value) on property-list by #'cddr
          do (setf (gethash key table) value))
    table))

(macrolet ((def (&rest names)
             `(progn
                ,@(mapcar (lambda (name)
                            (let ((key (intern (subseq (symbol-name name) 4) :keyword)))
                              `(defun ,name (parameters value)
                                 "[Clyc] Put VALUE for this parameter in the table PARAMETERS and give the table back."
                                 (unless (hash-table-p parameters)
                                   (error "~s is not a table of paraphrase parameters." parameters))
                                 (setf (gethash ,key parameters) value)
                                 parameters)))
                          names)
                (toplevel (dolist (name ',names) (register-api-predefined-function name))))))
  (def set-add-determiners-before-variables? set-demerit-cutoff set-genlpreds-backoff-limit
       set-hide-explicit-universals? set-max-digits-without-comma set-maximize-links?
       set-pph-agreement set-pph-background-discourse set-pph-discourse-contexts-to-update
       set-pph-generation-count set-pph-lexical-context set-pph-semantic-mt
       set-pph-sentential-force set-pph-timeout set-prefer-terse-paraphrase?
       set-quantify-variables? set-significant-digits-cutoff set-use-indexical-dates?
       set-use-smart-variable-replacement? set-use-title-capitalization?))

;;; Macros that only set the scene for their body. The memory areas of the
;;; C version of SubL do not exist here (nor in the Java server, where the
;;; body's value comes back the same); the others bind a state of the
;;; lexicon or of the paraphraser that Clyc does not have.

(macrolet ((def (&rest names)
             `(progn
                ,@(mapcar (lambda (name)
                            `(defmacro ,name (&body body)
                               "[Clyc] Runs BODY; there is nothing here for it to set up."
                               `(progn ,@body)))
                          names)
                (toplevel (dolist (name ',names) (register-api-predefined-macro name))))))
  (def with-static-area with-thread-private-area with-working-area
       with-nl-trie-case-sensitivity-off with-nl-trie-case-sensitivity-on
       without-unlexified-term-discovery-logging destroying-new-pph-phrases-when-done
       maximizing-pph-links with-all-predicates))

(defmacro without-sbhl-caches (&body body)
  "[Clyc] Runs BODY with the SBHL caches set aside: every question walks the graph."
  `(let ((*suspend-sbhl-cache-use?* t)) ,@body))

(defun get-static-area () "[Clyc] NIL: there are no memory areas." nil)
(defun get-working-area () "[Clyc] NIL: there are no memory areas." nil)
(defun get-thread-private-area () "[Clyc] NIL: there are no memory areas." nil)

;;; The installation, continued

(defun http-port ()
  "[Clyc] The port of the KB browser."
  (browser-port))

(defun http-server-base-url ()
  "[Clyc] The address of the KB browser, which listens on this machine only."
  (format nil "http://127.0.0.1:~d/" (browser-port)))

(defun http-server-cgi-base-url ()
  (format nil "~acgi-bin/" (http-server-base-url)))

(defun is-regex-implementation-available? ()
  "[Clyc] T: regular expressions in Java's syntax are matched by clyc-regex.lisp."
  t)

(defun is-regular-expressions-support-available? ()
  (is-regex-implementation-available?))

(defvar *clyc-java-api-lease-activity-display* nil)
(defun set-java-api-lease-activity-display (value)
  "[Clyc] Keeps VALUE and gives it back; nothing displays lease activity here."
  (setf *clyc-java-api-lease-activity-display* value))

(defvar *clyc-term-classification-tree-mt* nil)
(defun set-term-classification-tree-mt (mt)
  (setf *clyc-term-classification-tree-mt* mt))

(defun make-set-from-list (list &optional (test #'eql))
  "[Clyc] A set of the elements of LIST."
  (construct-set-from-list (if (listp list) list (list list)) test))

(toplevel
  (dolist (name '(new-pph-parameters get-static-area get-working-area get-thread-private-area
                  http-port http-server-base-url http-server-cgi-base-url
                  is-regex-implementation-available? is-regular-expressions-support-available?
                  set-java-api-lease-activity-display set-term-classification-tree-mt
                  make-set-from-list))
    (register-api-predefined-function name))
  (register-api-predefined-macro 'without-sbhl-caches))

;;; (2026-12-31, fourth probe)

(defun sbhl-cached-relations-for-node (pred node &optional mt)
  "[Clyc] The cached nodes (see sbhl/sbhl-cache.lisp) that NODE has the
relation PRED to in some microtheory."
  (declare (ignore mt))
  (when (and (fort-p pred) (fort-p node)
             (member pred (list #$isa #$genls #$genlPreds #$genlInverse #$quotedIsa)))
    (let ((relations (ignore-errors (cached-all-mts-relations-for-node pred node))))
      (if (listp relations) (copy-list relations) nil))))

(defun simple-boolean-query-cycl (sentence mt)
  "[Clyc] As on the OpenCyc 4.0 server, where it fails for every sentence
tried: the list (:ERROR message) about SENTENCE consed to MT."
  (list :error (format nil "The sentence ~s is not a valid CycL sentence."
                       (cons sentence mt))))

(defun sample-different-leaf-specs (n col &optional mt)
  "[Clyc] One of the most specific specs of COL (the server gives one whatever N is)."
  (declare (ignore n))
  (if (fort-p col)
      (let ((sample (ignore-errors (sample-leaf-specs col 1 mt))))
        (or sample (list col)))
      (list col)))

(defun sample-different-leaf-instances (n col &optional mt)
  "[Clyc] One of the instances of COL (the server gives one whatever N is)."
  (declare (ignore n))
  ;; 2027-01-01 (forms test gap2): an error for what is no term, as the
  ;; server with the arguments in the other order
  (unless (fort-p col) (error "~s is not of type: FORT." col))
  (ignore-errors (sample-leaf-instances col 1 mt)))

(defun note-progress ()
  "[Clyc] NIL: no progress is being shown."
  nil)

(defun possibly-lexify-terrorist-attack (term)
  "[Clyc] :DONE, as on the server for everything; there is no lexicon to add to."
  (declare (ignore term))
  :done)

(defmacro with-error-handler (handler &body body)
  "[Clyc] Runs BODY; an error in it calls the function HANDLER (of no argument)."
  `(handler-bind ((error (lambda (condition)
                           (declare (ignore condition))
                           (funcall ,handler))))
     ,@body))

(toplevel
  (dolist (name '(sbhl-cached-relations-for-node simple-boolean-query-cycl
                  sample-different-leaf-specs sample-different-leaf-instances
                  note-progress possibly-lexify-terrorist-attack))
    (register-api-predefined-function name))
  (register-api-predefined-macro 'with-error-handler))

(toplevel
  (dolist (name '(nl-interp-spec-request-cycl nl-interp-spec-return-cycl? get-nl-interp-cycl
                  nl-interp-spec-request-justification nl-interp-spec-return-justification?
                  get-nl-interp-justification nl-interp-spec-request-phrase-types
                  nl-interp-spec-return-phrase-types? get-nl-interp-phrase-types
                  nl-interp-spec-request-head-inflections nl-interp-spec-return-head-inflections?
                  get-nl-interp-head-inflections nl-interp-spec-request-weight
                  nl-interp-spec-return-weight? get-nl-interp-weight
                  nl-interp-spec-request-pragmatics nl-interp-spec-return-pragmatics?
                  get-nl-interp-pragmatics new-nl-interpretation-spec nl-interpretation-spec-p
                  nl-interpretation-p interval-token-value string-token-value
                  failing-it-form-identifier tl-assertion-term-to-el generate-text
                  pph-symbol-string pph-identify-type cyc-revision-string-s1p-format
                  cyc-html-feature new-nl-interpretation new-nl-output-spec
                  pph-output-map-get-cycl pph-output-map-get-string pph-output-maps-p))
    (register-api-predefined-function name)))

;;; [Clyc] 2026-12-31, night. Of the 110 names the API reference marked
;;; "not defined", the server defines 30 (asked: fboundp of each); 80 are
;;; in no system. These two macros are among the 30, written from its
;;; answers: (with-paraphrase-precision P form...) binds the precision,
;;; (with-paraphrase-mappings M form...) evaluates M, which must be NIL or
;;; a mapping table, and then the forms.

(defmacro with-paraphrase-precision (precision &body body)
  `(let ((*paraphrase-precision* ,precision))
     ,@body))

(defmacro with-paraphrase-mappings (mappings &body body)
  (let ((value (gensym "MAPPINGS")))
    `(let ((,value ,mappings))
       (when (or (stringp ,value) (numberp ,value))
         (error "Got invalid type for object: ~s." ,value))
       ,@body)))

(toplevel
  (register-api-predefined-macro 'with-paraphrase-precision)
  (register-api-predefined-macro 'with-paraphrase-mappings))

;; On the server both answer NIL (the first writes the start banner on the
;; console, the second switches a trace of the task processor).
(defun herald-start () nil)
(defun show-api-tp-msgs () nil)

(toplevel
  (register-api-predefined-function 'herald-start)
  (register-api-predefined-function 'show-api-tp-msgs))

;;; [Clyc] 2026-12-31, night: English API functions the server has and Clyc
;;; lacked, from its answers. (cycl-term-to-nl and its fellows, which give
;;; each word with the HTML of a browser link, are not written.)

(defun cycl-term-to-nl-string (v-term &rest options)
  "A list of one string: English for V-TERM. On the server a sentence gives
(NIL) here; Clyc gives its sentence."
  (declare (ignore options))
  (when (null v-term)
    (error "Got invalid type for object: NIL."))
  (list (generate-phrase v-term)))

(defun cycl-terms-to-nl-strings (terms &rest options)
  "English for each of TERMS."
  (declare (ignore options))
  (unless (listp terms) (error "~s is not of type: LIST." terms))
  (mapcar #'generate-phrase terms))

(defun all-lexicon-string-predicates ()
  "The predicates that relate a word to one of its strings: #$properNameStrings
and the instances of #$SpeechPartPredicate (the server's list; the OpenCyc
KB has no fact of any of them)."
  (remove-duplicates
   (cons #$properNameStrings
         (ignore-errors (with-all-mts (all-instances #$SpeechPartPredicate))))
   :from-end t))

(defun hostname ()
  "The name of the machine Clyc runs on."
  (or (ignore-errors (machine-instance)) "localhost"))

;; NIL on the server whatever is given
(defun cycl-term-to-search-query (v-term) (declare (ignore v-term)) nil)
(defun maybe-use-english () nil)
(defun list-of-all-errors () nil)
(defun cvs-id (string) (declare (ignore string)) nil)

(toplevel
  (dolist (name '(cycl-term-to-nl-string cycl-terms-to-nl-strings all-lexicon-string-predicates
                  hostname cycl-term-to-search-query maybe-use-english list-of-all-errors cvs-id))
    (register-api-predefined-function name)))

;;; [Clyc] 2027-01-01, from the server's answers.

(defun rules-mentioning (v-term)
  "The rules that mention V-TERM, among those in the microtheories now
relevant; a rule indexed twice on the term comes twice, as on the server
(177 for #$isa). NIL for what is no term of the KB."
  (and (fort-p v-term)
       (remove-if-not (lambda (assertion)
                        (and (rule-assertion? assertion)
                             (relevant-mt? (assertion-mt assertion))))
                      (all-term-assertions v-term))))

;; What the server answers, whatever the state: tables of its own that Clyc
;; does not keep.
(defun pad-table-initialized? () t)
(defun nl-trie-rotation-index-initialized? () nil)
(defun must-use-static-memory-for-nl-trie () t)
(defun get-tkb-image-root () nil)
(defun funcall-stats () nil)
(defun pph-output-map-p (object) (declare (ignore object)) nil)

(toplevel
  (dolist (name '(rules-mentioning pad-table-initialized? nl-trie-rotation-index-initialized?
                  must-use-static-memory-for-nl-trie get-tkb-image-root funcall-stats
                  pph-output-map-p))
    (register-api-predefined-function name)))

;; [Clyc] 2027-01-01: seven more that answer NIL on the server whatever the
;; state (they clear or show tables of its own); none is named by the KB.
(defun clear-paraphrase-caches () nil)
(defun clear-pg-caches () nil)
(defun verify-not (object) (declare (ignore object)) nil)
(defun trace-me () nil)
(defun show-new-kb-state () nil)
(defun clear-new-kb-state () nil)
(defun reset-term-classification-tree () nil)

(toplevel
  (dolist (name '(clear-paraphrase-caches clear-pg-caches verify-not trace-me
                  show-new-kb-state clear-new-kb-state reset-term-classification-tree))
    (register-api-predefined-function name)))


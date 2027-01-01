;;; -*- Mode: LISP; Package: CLYC -*-
;;;
;;; [Clyc] NEW. Functions the OpenCyc 4.0 server defines whose bodies were
;;; not in the LarKC release (tools/tests/server-has-missing.txt). Each is
;;; written from its name, its declared arguments and the server's answers
;;; (tools/tests/gap2-forms.txt).

(in-package :clyc)

;; [Clyc] 2026-12-30: *parse-indexical-dates?* is defined in a file (or at a place) that loads
;; later; without this the LET below bound it as a lexical variable, so the
;; binding reached nothing outside its own form (notes/port-bugs.md).
(declaim (special *parse-indexical-dates?*))

;;; Negation predicates

(defun all-negation-preds (pred &optional mt)
  "[Cyc] all of the negation-predicates of PRED"
  (all-negation-predicates pred mt))

(defun all-negation-inverses (pred &optional mt tv)
  "[Cyc] all of the negation-inverses of PRED"
  (sbhl-all-implied-disjoins (get-sbhl-module #$negationInverse) pred mt tv))

(defun negation-pred? (pred1 pred2 &optional mt)
  "[Cyc] Is PRED2 a negation predicate of PRED1?"
  (and (member pred2 (all-negation-predicates pred1 mt)) t))

(defun negation-inverse? (pred1 pred2 &optional mt tv)
  "[Cyc] Is PRED2 a negation inverse of PRED1?"
  (and (member pred2 (all-negation-inverses pred1 mt tv)) t))

(defun some-negation-pred-or-inverse? (pred &optional mt tv)
  (and (or (all-negation-predicates pred mt tv)
           (all-negation-inverses pred mt tv))
       t))

(defun max-floor-mts-of-negation-pred-paths (pred1 pred2 &optional tv)
  "[Cyc] In what (most-genl) mts is PRED2 a negation predicate of PRED1?"
  (declare (ignore tv))
  (let* ((preds (remove-duplicates
                 (append (list pred1 pred2)
                         (with-every-mt-relevant (all-genl-predicates pred1))
                         (with-every-mt-relevant (all-genl-predicates pred2)))))
         (candidates (append (link-assertion-mts preds #$negationPreds)
                             (link-assertion-mts preds #$genlPreds))))
    (clyc-max-mts-where candidates (lambda (mt) (negation-pred? pred1 pred2 mt)))))

(defun max-floor-mts-of-negation-inverse-paths (pred1 pred2 &optional tv)
  "[Cyc] In what (most-genl) mts is PRED2 a negation inverse of PRED1?"
  (let* ((preds (remove-duplicates
                 (append (list pred1 pred2)
                         (with-every-mt-relevant (all-genl-predicates pred1))
                         (with-every-mt-relevant (all-genl-predicates pred2)))))
         (candidates (append (link-assertion-mts preds #$negationInverse)
                             (link-assertion-mts preds #$genlPreds))))
    (clyc-max-mts-where candidates (lambda (mt) (negation-inverse? pred1 pred2 mt tv)))))

(defun clyc-max-mts-where (candidates test)
  "As MAX-MTS-WHERE, but #$BaseKB stays beside #$UniversalVocabularyMt: the
server names both for a negation link."
  (let ((passing (remove-if-not test (remove-duplicates candidates :test #'equal))))
    (remove-if (lambda (mt)
                 (some (lambda (other)
                         (and (not (equal other mt))
                              (genl-mt? mt other)
                              (not (genl-mt? other mt))))
                       passing))
               passing)))

;;; ASSUMPTION for the six MIN-MTS-OF-...-PATHS: the server answers with a
;;; list of microtheory sets, one set for each way the link holds. The sets
;;; seen all had one member, the microtheory MAX-FLOOR-MTS-OF-...-PATHS
;;; names, so each of its microtheories is given as a set of one.

(defun min-mts-of-genls-paths (spec genl &optional tv)
  (mapcar #'list (max-floor-mts-of-genls-paths spec genl tv)))

(defun min-mts-of-isa-paths (v-term collection &optional tv)
  (mapcar #'list (max-floor-mts-of-isa-paths v-term collection tv)))

(defun max-floor-mts-of-genl-pred-paths (spec genl)
  (max-floor-mts-of-genl-predicate-paths spec genl))

(defun min-mts-of-genl-pred-paths (spec genl &optional tv)
  (mapcar #'list (max-floor-mts-of-genl-predicate-paths spec genl tv)))

(defun min-mts-of-genl-inverse-paths (spec genl &optional tv)
  (mapcar #'list (max-floor-mts-of-genl-inverse-paths spec genl tv)))

(defun min-mts-of-negation-pred-paths (pred1 pred2 &optional tv)
  (mapcar #'list (max-floor-mts-of-negation-pred-paths pred1 pred2 tv)))

(defun min-mts-of-negation-inverse-paths (pred1 pred2 &optional tv)
  (mapcar #'list (max-floor-mts-of-negation-inverse-paths pred1 pred2 tv)))

;;; Taxonomy

(defun not-genls? (col not-genl &optional mt tv)
  "[Cyc] Return whether collection NOT-GENL is not a genl of COL."
  ;; The server answers T whenever the genls link does not hold.
  (not (genl? col not-genl mt tv)))

(defun all-instances-with-max (col max)
  "At most MAX of the instances of COL."
  (let ((all (all-instances col)))
    (if (> (length all) max) (subseq all 0 max) all)))

(defun all-specs-with-max (col max)
  "At most MAX of the specs of COL."
  (let ((all (all-specs col)))
    (if (> (length all) max) (subseq all 0 max) all)))

(defun all-fort-instances (col &optional mt tv)
  "[Cyc] The instances of COL that are forts."
  (remove-if-not #'fort-p (all-instances col mt tv)))

(defun gt-superior? (predicate superior inferior &optional mt)
  "[Cyc] Returns whether fort SUPERIOR is hierarchically higher (wrt transitive PREDICATE) to fort INFERIOR?"
  (gt-has-superior? predicate inferior superior mt))

(defun gt-inferior? (predicate arg1 arg2 &optional mt)
  "[Cyc] Returns whether fort ARG1 is hierarchically lower (wrt transitive PREDICATE) to fort ARG2?"
  (gt-has-superior? predicate arg1 arg2 mt))

;;; Evaluation definitions the KB names

(defun cyc-string-search (substring string)
  "The position of SUBSTRING in STRING, whatever the case of the letters."
  (and (stringp substring) (stringp string)
       (search substring string :test #'char-equal)))

(defun cyc-remove-substring (string substring)
  "STRING without any occurrence of SUBSTRING."
  (if (or (not (stringp string)) (not (stringp substring)) (zerop (length substring)))
      string
      (with-output-to-string (out)
        (loop with start = 0
              for found = (search substring string :start2 start)
              do (write-string string out :start start :end (or found (length string)))
              while found
              do (setf start (+ found (length substring)))))))

(defun cyc-numeric-string (object)
  "[Cyc] defnIff for a string of digits."
  (and (stringp object) (every #'digit-char-p object)))

(defun cyc-universal-date (object)
  "[Cyc] defnIff for #$UniversalDate"
  (and (universal-date-p object) t))

(defun cyc-universal-second (object)
  "[Cyc] defnIff for #$UniversalSecond"
  (and (universal-second-p object) t))

(defun cyc-system-real-number (object)
  "[Cyc] defnIff for #$SubLRealNumber"
  (realp object))

(defun cyc-maybe-prime-number? (object)
  "Whether OBJECT is a positive integer with no divisor between itself and 1.
The server counts 1."
  (and (integerp object)
       (plusp object)
       (or (< object 4)
           (and (oddp object)
                (if (< object 1000000000000)
                    (loop for d from 3 to (isqrt object) by 2
                          never (zerop (mod object d)))
                    (loop for base in '(2 3 5 7 11 13 17 19 23 29 31 37)
                          always (clyc-strong-probable-prime? object base)))))))

(defun clyc-strong-probable-prime? (n base)
  (let ((d (1- n)) (s 0))
    (loop while (evenp d) do (setf d (ash d -1)) (incf s))
    (let ((x (clyc-expt-mod base d n)))
      (or (= x 1) (= x (1- n))
          (loop repeat (1- s)
                do (setf x (mod (* x x) n))
                thereis (= x (1- n)))))))

(defun clyc-expt-mod (base power modulus)
  (let ((result 1) (b (mod base modulus)))
    (loop while (plusp power)
          do (when (oddp power) (setf result (mod (* result b) modulus)))
             (setf b (mod (* b b) modulus) power (ash power -1)))
    result))

(defun suf-defn? (collection function)
  "Whether FUNCTION is asserted as a sufficient definition of COLLECTION."
  (and (fort-p collection)
       (with-every-mt-relevant
         (member function (pred-values collection #$defnSufficient 1 2)
                 :test (lambda (fn value)
                         (or (eq fn value)
                             (and (consp value) (eq fn (second value)))))))
       t))

;;; Trees, variables and assertions

(defun symbol-in-tree-p (symbol tree)
  "Whether the non-NIL SYMBOL is somewhere in TREE."
  (and symbol
       (labels ((walk (x)
                  (cond ((eq x symbol) t)
                        ((consp x) (or (walk (car x)) (walk (cdr x))))
                        (t nil))))
         (walk tree))))

(defun variable-lookup (variable bindings)
  "[Cyc] The value of VARIABLE in BINDINGS."
  (cdr (assoc variable bindings)))

(defun unknown-assertion? (assertion)
  "Whether ASSERTION has the truth value unknown."
  (and (assertion-p assertion)
       (valid-assertion? assertion)
       (eq (assertion-truth assertion) :unknown)))

(defun mal-variables (sentence)
  "The variables of SENTENCE whose names are not valid variable names."
  (let ((result nil))
    (labels ((walk (x)
               (cond ((consp x) (walk (car x)) (walk (cdr x)))
                     ((and (el-var? x) (not (valid-el-var? x)))
                      (pushnew x result)))))
      (walk sentence))
    (nreverse result)))

(defun system-code-initializations-run-p ()
  t)

(defun find-visible-assertions-cycl (sentence &optional mt)
  "The assertions of SENTENCE in the microtheories MT sees, or in any
microtheory when MT is not given."
  (let ((all (ignore-errors (find-kb-assertions sentence nil))))
    (if (and mt (not (member mt (list #$EverythingPSC #$InferencePSC))))
        (remove-if-not (lambda (assertion)
                         (genl-mt? mt (assertion-mt assertion)))
                       all)
        all)))

(defun find-visible-assertion-cycl (sentence &optional mt)
  (first (find-visible-assertions-cycl sentence mt)))

(defun sentence-assertions-in-mt (sentence mt truth)
  "The assertions of SENTENCE that MT sees."
  ;; The server gives the true assertion when asked for :false too.
  (declare (ignore truth))
  (find-visible-assertions-cycl sentence mt))

;;; Canonicalizer entry points

(defun canonicalize-cycl (sentence &optional (mt *mt*))
  "[Cyc] Converts the EL sentence SENTENCE to its canonical HL representation."
  ;; [Clyc] As on the server, this makes no function term (an unstored one
  ;; stays a list), and a quantifier that only says what a free variable says
  ;; ((#$implies (#$thereExists ?Y (P ?X ?Y)) (Q ?X)), a leading #$forAll) is
  ;; taken off first, as the assert does (forms test czerfam).
  (let ((*clyc-czer-create-narts?* nil))
    (canonicalize-cycl-sentence (or (ignore-errors (sentence-without-universal-quantifiers sentence))
                                    sentence)
                                mt)))

(defun canonicalize-wf-cycl (sentence &optional (mt *mt*))
  "[Cyc] Canonicalize sentence, skipping wff check (assumes well-formed)."
  (canonicalize-wf-cycl-sentence sentence mt))

(defun canonicalize-ask (sentence &optional (mt *mt*))
  (canonicalize-ask-sentence sentence mt))

(defun extract-el-clauses (thing)
  "The clauses of the canonical form THING with its HL variables turned back
into the EL variables its binding lists name."
  (mapcar (lambda (entry)
            (destructuring-bind (clause &optional blist &rest ignore) entry
              (declare (ignore ignore))
              (sublis (mapcar (lambda (pair) (cons (cdr pair) (car pair))) blist)
                      clause)))
          thing))

(defun clyc-canon-clauses (object mt ask?)
  (let ((canon (if ask? (canonicalize-ask-sentence object mt) (canonicalize-cycl-sentence object mt))))
    (if (consp canon)
        (sort (mapcar (lambda (entry) (prin1-to-string (first entry))) canon) #'string<)
        canon)))

(defun canon-equal? (object1 object2 &optional (mt *mt*) clausal-form verbosify?)
  "Whether the two sentences have the same canonical form."
  (declare (ignore clausal-form verbosify?))
  (and (equal (clyc-canon-clauses object1 mt nil) (clyc-canon-clauses object2 mt nil)) t))

(defun canon-assert-equal? (object1 object2 &optional (mt *mt*) clausal-form verbosify?)
  (canon-equal? object1 object2 mt clausal-form verbosify?))

(defun canon-query-equal? (object1 object2 &optional (mt *mt*) clausal-form verbosify?)
  "Whether the two questions have the same canonical form."
  (declare (ignore clausal-form verbosify?))
  (and (equal (clyc-canon-clauses object1 mt t) (clyc-canon-clauses object2 mt t)) t))

(defun unquoted-symbol-in-tree-p (symbol tree)
  ;; ASSUMPTION: the server's answers for this are those of SYMBOL-IN-TREE-P
  ;; in every case tried, a symbol under QUOTE included.
  (symbol-in-tree-p symbol tree))

(defun hl-var-for-default-el-var (el-var)
  "The HL variable whose default EL name EL-VAR is: ?VAR3 gives variable 3."
  (let* ((name (and (symbolp el-var) (string-upcase (symbol-name el-var))))
         (id (and name
                  (> (length name) 4)
                  (string= "?VAR" name :end2 4)
                  (every #'digit-char-p (subseq name 4))
                  (parse-integer name :start 4))))
    (if id
        (find-variable-by-id id)
        (error "~s is not the default name of an HL variable" el-var))))

;;; The argument constraints on the variables of a formula

(defun clyc-relation-variable-constraints (var relation mt accessor)
  (when (and (consp relation) (fort-p (first relation)))
    (let ((result nil))
      (loop for tail = (rest relation) then (cdr tail)
            while (consp tail)
            for arg = (car tail)
            for argnum from 1
            when (eq arg var)
              do (dolist (col (funcall accessor (first relation) argnum mt))
                   (pushnew col result)))
      ;; The server names the constraints of the later argument place first.
      result)))

(defun relation-variable-isa-constraints (var relation mt)
  "The collections the argument places VAR fills in RELATION must be instances of."
  (clyc-relation-variable-constraints var relation mt #'argn-isa))

(defun relation-variable-genl-constraints (var relation mt)
  "The collections the argument places VAR fills in RELATION must be specs of."
  (clyc-relation-variable-constraints var relation mt #'argn-genl))

(defun clyc-min-cols-in-order (cols mt)
  "COLS without those that have a proper spec among them, order kept."
  (remove-if (lambda (col)
               (some (lambda (other)
                       (and (not (eq other col))
                            (genl? other col mt)
                            (not (genl? col other mt))))
                     cols))
             cols))

(defun formula-variables-arg-constraints (formula mt &optional (var? #'cyc-var?))
  "A sentence that states what the argument places of FORMULA require of its
variables: #$isa conjuncts, then #$genls conjuncts, each variable in the
order it is first met. Negated parts of FORMULA are not looked at."
  (let ((vars nil) (isas nil) (genls nil))
    (labels ((note (table var cols)
               (let ((entry (assoc var table)))
                 (dolist (col cols)
                   (unless (member col (cdr entry))
                     (setf (cdr entry) (append (cdr entry) (list col)))))))
             (walk (x)
               (when (and (consp x) (not (eq (first x) #$not)))
                 (loop for tail = (rest x) then (cdr tail)
                       while (consp tail)
                       for arg = (car tail)
                       for argnum from 1
                       do (cond ((and (funcall var? arg) (fort-p (first x)))
                                 (unless (member arg vars)
                                   (setf vars (append vars (list arg)))
                                   (push (list arg) isas)
                                   (push (list arg) genls))
                                 (when (and (= argnum 1) (fort-p (third x)) (null (cdddr x)))
                                   (cond ((eq (first x) #$isa) (note isas arg (list (third x))))
                                         ((eq (first x) #$genls) (note genls arg (list (third x))))))
                                 (note isas arg (argn-isa (first x) argnum mt))
                                 (note genls arg (argn-genl (first x) argnum mt)))
                                ((consp arg) (walk arg)))))))
      (walk formula))
    (let ((conjuncts
            (append
             (loop for var in vars
                   append (loop for col in (clyc-min-cols-in-order (cdr (assoc var isas)) mt)
                                collect (list #$isa var col)))
             (loop for var in vars
                   append (loop for col in (clyc-min-cols-in-order (cdr (assoc var genls)) mt)
                                collect (list #$genls var col))))))
      (cond ((null conjuncts) nil)
            ((null (rest conjuncts)) (first conjuncts))
            (t (cons #$and conjuncts))))))

(defun sample-leaf-instances (col &optional (n 1) mt tv)
  "N of the instances of COL, picked at random."
  (let ((pool (remove-duplicates (all-instances col mt tv)))
        (result nil))
    (check-type n integer)
    (loop repeat n
          while pool
          do (let ((pick (nth (random (length pool)) pool)))
               (push pick result)
               (setf pool (remove pick pool))))
    (nreverse result)))

(defun cyc-find-or-create-nart (nat &optional mt)
  "[Cyc] The NART of the function term NAT, made when there is none."
  (declare (ignore mt))
  (if (nart-p nat)
      nat
      (progn
        (unless (and (consp nat) (fort-p (first nat)))
          (error "~s is not a function term" nat))
        (or (find-nart nat)
            (find-or-create-nart (nart-substitute-recursive nat))))))

;;; Inference accessors

(defun inference-error-suspend-status-p (object)
  (and (consp object)
       (eq :error (first object))
       (consp (rest object))
       (null (cddr object))))

(defun asent-sense-and-mt-to-problem-query (asent sense mt)
  "The problem query of the one literal ASENT with SENSE in MT."
  (let ((contextualized (list mt asent)))
    (if (eq sense :neg)
        (list (list (list contextualized) nil))
        (list (list nil (list contextualized))))))

(defun query-properties-from-legacy-ask-parameters (&optional backchain number time depth)
  "The query properties that stand for the four arguments of the old ask
functions."
  (append (cond ((null backchain) nil)
                ((eq backchain t) (list :max-transformation-depth nil))
                (t (list :max-transformation-depth backchain)))
          (and number (list :max-number number))
          (and time (list :max-time time))
          (and depth (list :max-proof-depth depth))
          (list :cache-inference-results? nil
                :answer-language :el
                :allowed-rules :all
                :return :bindings
                :result-uniqueness :bindings
                :allow-hl-predicate-transformation? nil
                :allow-unbound-predicate-transformation? nil
                :allow-evaluatable-predicate-transformation? nil
                :productivity-limit 2000000
                :intermediate-step-validation-level :none
                :negation-by-failure? nil)))

(defun new-continuable-inference (sentence &optional mt query-properties)
  "[Cyc] A new inference for SENTENCE in MT that has not been run."
  (new-continuable-inference-int sentence mt nil query-properties))

(defun find-problem-by-id (store id)
  (id-index-lookup (problem-store-problem-id-index store) id))

(defun find-proof-by-id (store id)
  (id-index-lookup (problem-store-proof-id-index store) id))

(defun find-strategy-by-id (store id)
  (id-index-lookup (problem-store-strategy-id-index store) id))

(defun find-problem-by-el-query (store el-query &optional (mt *mt*))
  "The problem of STORE that the question EL-QUERY in MT makes."
  (let ((canon (canonicalize-ask-sentence el-query mt)))
    (and (consp canon)
         (find-problem-by-query
          store
          (mapcar (lambda (entry)
                    (destructuring-bind (neg pos) (first entry)
                      (list (mapcar (lambda (asent) (list mt asent)) neg)
                            (mapcar (lambda (asent) (list mt asent)) pos))))
                  canon)))))

(defun problem-store-strategy-count (store)
  (id-index-count (problem-store-strategy-id-index store)))

(defun problem-store-rejected-proof-count (store)
  (let ((count 0))
    (do-problem-store-proofs (id proof store)
      (when (proof-rejected? proof) (incf count)))
    count))

(defun problem-store-first-link-of-type (store type)
  (do-problem-store-links (id link store)
    (when (eq type (problem-link-type link))
      (return-from problem-store-first-link-of-type link)))
  nil)

(defun clyc-problem-store-link-type-count (store type)
  (let ((count 0))
    (do-problem-store-links (id link store)
      (when (eq type (problem-link-type link)) (incf count)))
    count))

(defun problem-store-rewrite-link-count (store)
  (clyc-problem-store-link-type-count store :rewrite))

(defun problem-store-restriction-link-count (store)
  (clyc-problem-store-link-type-count store :restriction))

(defun problem-store-residual-transformation-link-count (store)
  (clyc-problem-store-link-type-count store :residual-transformation))

(defun problem-store-tactic-of-type-with-status-count (store &optional type status)
  (let ((count 0))
    (do-problem-store-problems (id problem store)
      (dolist (tactic (problem-tactics problem))
        (when (and (or (null status) (eq status (tactic-status tactic)))
                   (or (null type) (eq type (tactic-type tactic))))
          (incf count))))
    count))

(defun clyc-collection-size (collection)
  (cond ((hash-table-p collection) (hash-table-count collection))
        ((listp collection) (length collection))
        (t (set-contents-size collection))))

(defun problem-argument-link-count (problem)
  (clyc-collection-size (problem-argument-links problem)))

(defun problem-dependent-link-count (problem)
  (clyc-collection-size (problem-dependent-links problem)))

(defun problem-executed-tactics (problem)
  (remove-if-not #'tactic-executed? (problem-tactics problem)))

(defun problem-executed-tactic-count (problem)
  (length (problem-executed-tactics problem)))

(defun problem-discarded-tactic-count (problem)
  (count-if #'tactic-discarded? (problem-tactics problem)))

(defun inference-hl-mts (inference)
  "The microtheories of the literals of INFERENCE's question."
  (let ((result nil))
    (dolist (clause (inference-hl-query inference))
      (dolist (literals clause)
        (dolist (literal literals)
          (pushnew (first literal) result :test #'equal))))
    (nreverse result)))

(defun inference-answer-justification-proofs (justification)
  (inf-ans-just-proofs justification))

(defun inference-answer-el-sentence (answer)
  "The question of ANSWER's inference with the answer's values in place of its variables."
  (sublis (inference-answer-el-bindings answer)
          (inference-input-el-query (inference-answer-inference answer))
          :test #'equal))

(defun inference-answer-bindings-equal? (answer1 answer2)
  (and (equal (inference-answer-bindings answer1) (inference-answer-bindings answer2)) t))

(defun inference-answers-to-bindings (answers answer-language)
  "The bindings of each of ANSWERS."
  ;; The server gives the EL variables for :HL too.
  (declare (ignore answer-language))
  (mapcar #'inference-answer-el-bindings answers))

;;; The macros that define a function the KB names

(defun deregister-kb-function (function-symbol)
  "[Cyc] Note that SYMBOL is no longer expected to be a function symbol referenced by the KB."
  (remhash function-symbol *kb-function-table*)
  t)

(defmacro define-kb (name arglist &body body)
  "[Cyc] Define NAME as a function the KB refers to."
  `(progn (define ,name ,arglist ,@body)
          (register-kb-function ',name)
          ',name))

(defmacro define-after-adding (name arglist &body body)
  `(define-kb ,name ,arglist ,@body))

(defmacro define-after-removing (name arglist &body body)
  `(define-kb ,name ,arglist ,@body))

(defmacro define-rule-after-adding (name arglist &body body)
  `(define-kb ,name ,arglist ,@body))

(defmacro define-rule-after-removing (name arglist &body body)
  `(define-kb ,name ,arglist ,@body))

(defmacro define-collection-defn (name arglist &body body)
  `(define-kb ,name ,arglist ,@body))

(defmacro define-evaluation-defn (name arglist &body body)
  `(define-kb ,name ,arglist ,@body))

(defmacro define-expansion-defn (name arglist &body body)
  `(define-kb ,name ,arglist ,@body))

(defmacro with-the-cyclist ((cyclist) &body body)
  "[Cyc] Run BODY with CYCLIST as the cyclist."
  `(let ((*the-cyclist* ,cyclist))
     ,@body))

(defmacro progress-cdolist ((var list &optional message) &body body)
  "[Cyc] DOLIST that notes its progress under MESSAGE."
  (declare (ignore message))
  `(dolist (,var ,list)
     ,@body))

;;; More canonicalizer entry points

(defun canon-forms-equal? (cnfs1 cnfs2 &optional mt)
  "Whether the two canonical forms have the same clauses."
  (declare (ignore mt))
  (flet ((clauses (forms)
           (sort (mapcar (lambda (entry) (prin1-to-string (first entry))) forms) #'string<)))
    (and (listp cnfs1) (listp cnfs2)
         (equal (clauses cnfs1) (clauses cnfs2)))))

(defun test-canonicalize-assert-sentence (sentence &optional (mt *mt*))
  (values (canonicalize-assert-sentence sentence mt)))

(defun test-canonicalize-assert (sentence &optional (mt *mt*))
  (values (canonicalize-assert-sentence sentence mt)))

(defun find-assertions-via-tl (sentence &optional (mt *mt*))
  "The assertions of SENTENCE in MT."
  (find-assertions-cycl sentence mt))

(defun simplify-transitive-redundancies (sentence)
  "SENTENCE without each conjunct (PRED X B) that another conjunct (PRED X A)
gives by the transitivity of PRED."
  ;; ASSUMPTION: seen on the server for #$genls only; #$genlPreds and
  ;; #$genlMt are treated alike.
  (if (and (consp sentence) (eq (first sentence) #$and))
      (flet ((implies? (pred a b)
               (and (fort-p a) (fort-p b) (not (eq a b))
                    (cond ((eq pred #$genls) (genl? a b))
                          ((eq pred #$genlPreds) (genl-predicate? a b))
                          ((eq pred #$genlMt) (genl-mt? a b))))))
        (let* ((conjuncts (rest sentence))
               (kept (remove-if
                      (lambda (lit)
                        (and (consp lit) (= (length lit) 3)
                             (some (lambda (other)
                                     (and (not (eq other lit))
                                          (consp other) (= (length other) 3)
                                          (eq (first other) (first lit))
                                          (equal (second other) (second lit))
                                          (implies? (first lit) (third other) (third lit))))
                                   conjuncts)))
                      conjuncts)))
          (cond ((null kept) sentence)
                ((null (rest kept)) (first kept))
                (t (cons #$and kept)))))
      sentence))

;;; #$InstantiateFn and #$FindOrInstantiateFn

(defun cyc-instantiate (prefix mt set)
  "[Cyc] A new constant whose name begins with PREFIX, asserted in MT to be an element of SET."
  (unless (and (stringp prefix) (valid-constant-name-p prefix) (fort-p set) (collection? set)
               (possibly-mt-p mt))
    (throw-unevaluatable))
  (let ((constant (cyc-create-new-ephemeral (uniquify-constant-name prefix))))
    (unless (and constant (cyc-assert (list #$isa constant set) mt))
      (throw-unevaluatable))
    constant))

(defun cyc-find-or-instantiate (prefix mt set)
  "[Cyc] An element of SET in MT: one that exists, or else a new constant whose name begins with PREFIX."
  (unless (and (fort-p set) (collection? set) (possibly-mt-p mt))
    (throw-unevaluatable))
  (or (first (all-fort-instances set mt))
      (cyc-instantiate prefix mt set)))

;;; #$HTMLForTextContainingStringsFn

(defun cyc-html-for-text-containing-strings (text string-set)
  "TEXT cut down to the sentences that hold one of the strings of STRING-SET,
each occurrence in bold, with ... where sentences were left out between two
that stay."
  (let ((strings (and (consp string-set) (eq (first string-set) #$TheSet)
                      (remove-if-not #'stringp (rest string-set)))))
    (unless (and (stringp text) strings)
      (throw-unevaluatable))
    (let ((sentences nil) (start 0))
      ;; A sentence ends at a full stop, question mark or exclamation mark.
      (loop for i from 0 below (length text)
            when (member (char text i) '(#\. #\? #\!))
              do (push (string-trim " " (subseq text start (1+ i))) sentences)
                 (setf start (1+ i)))
      (let ((tail (string-trim " " (subseq text start))))
        (when (plusp (length tail)) (push tail sentences)))
      (setf sentences (nreverse sentences))
      (let ((pieces nil) (skipped? nil) (any? nil))
        (dolist (sentence sentences)
          (if (some (lambda (s) (search s sentence)) strings)
              (progn
                (when (and skipped? any?) (push "..." pieces))
                (dolist (s strings)
                  (setf sentence
                        (with-output-to-string (out)
                          (loop with from = 0
                                for found = (search s sentence :start2 from)
                                do (write-string sentence out :start from :end (or found (length sentence)))
                                while found
                                do (format out "<b>~a</b>" s)
                                   (setf from (+ found (length s)))))))
                (push sentence pieces)
                (setf any? t skipped? nil))
              (setf skipped? t)))
        (unless any? (throw-unevaluatable))
        (format nil "~{~a~^ ~}" (nreverse pieces))))))

;;; Syntax checks the KB names

(defun cyc-syntactic-formula (object)
  "[Cyc] defnIff: OBJECT is a syntactically well-formed sentence."
  (and (consp object) (ignore-errors (el-wff-syntax? object)) t))

(defun cyc-syntactic-formula-arity-ok (object)
  "[Cyc] defnIff: OBJECT is a syntactically well-formed sentence with the right number of arguments."
  (cyc-syntactic-formula object))

(defun why-not-query-ok (formula &optional (mt *mt*))
  "[Cyc] Why FORMULA is not a well-formed question in MT."
  (let ((*wff-formula* formula)
        (*wff-original-formula* formula))
    (why-not-wff-ask formula mt)))

;;; Small utilities

(defun cyc-url (object)
  "[Cyc] defnIff: OBJECT is a string that begins with a scheme and ://."
  (and (stringp object)
       (let ((mark (search "://" object)))
         (and mark (plusp mark)
              (every #'alpha-char-p (subseq object 0 mark))
              (> (length object) (+ mark 3))))
       t))

(defmacro noting-activity (message &body body)
  "[Cyc] Run BODY, noting MESSAGE before and DONE after."
  (let ((text (gensym "MESSAGE")))
    `(let ((,text ,message))
       (check-type ,text string)
       ,@body)))

(defun abort-current-controlling-inference ()
  "[Cyc] Abort the inference that controls this one, when there is one."
  (let ((inference (current-controlling-inference)))
    (when inference
      (inference-abort inference))))

(defun html-escaped-to-unicode-vector (html-string)
  "The code points of HTML-STRING with &#N; and the named entities decoded."
  (let ((codes nil) (i 0) (n (length html-string)))
    (loop while (< i n)
          do (let* ((ch (char html-string i))
                    (end (and (char= ch #\&) (position #\; html-string :start i)))
                    (name (and end (subseq html-string (1+ i) end)))
                    (code (cond ((null name) nil)
                                ((and (> (length name) 1) (char= (char name 0) #\#)
                                      (every #'digit-char-p (subseq name 1)))
                                 (parse-integer name :start 1))
                                (t (cdr (assoc name '(("amp" . 38) ("lt" . 60) ("gt" . 62)
                                                      ("quot" . 34) ("apos" . 39) ("nbsp" . 160))
                                               :test #'string=))))))
               (if code
                   (progn (push code codes) (setf i (1+ end)))
                   (progn (push (char-code ch) codes) (incf i)))))
    (coerce (nreverse codes) 'vector)))

(defun unicode-vector-to-display (unicode-vector)
  "A string for the code points of UNICODE-VECTOR: those above 127 as &uXXXX;."
  (with-output-to-string (out)
    (map nil (lambda (code)
               (if (< code 128)
                   (write-char (code-char code) out)
                   (format out "&u~4,'0X;" code)))
         unicode-vector)))

(defun return-uncanon (formula mt)
  "FORMULA canonicalized in MT and turned back into an EL formula."
  (let ((canon (canonicalize-cycl-sentence formula mt)))
    (if (consp canon)
        (let ((formulas
                (mapcar (lambda (entry)
                          (destructuring-bind (cnf &optional blist &rest ignore) entry
                            (declare (ignore ignore))
                            (nart-expand
                             (sublis (mapcar (lambda (pair) (cons (cdr pair) (car pair))) blist)
                                     (cnf-formula cnf)))))
                        canon)))
          (if (rest formulas) (cons #$and formulas) (first formulas)))
        canon)))

;;; [Clyc] NEW, 2026-12-27: functions the OpenCyc 4.0 server has under a
;;; readable name and Clyc lacked (tools/tests/server-functions-missing.txt).
;;; None of them is in the LarKC source; each is written from the server's
;;; answers on a fixed set of sample objects (forms test gap3).

(defun non-empty-string? (object)
  "Is OBJECT a string with at least one character?"
  (and (stringp object) (plusp (length object))))

;; BOOLEAN (T unless its argument is NIL) is left out: the name is a type of
;; COMMON-LISP and may not be defined as a function there.

(defun cyc-squared (number)
  "NUMBER times itself."
  (check-type number 'numberp)
  (* number number))

(defun clyc-date-fields-or-error (date)
  "The fields of DATE, a date term, most significant first; an error for
anything else."
  (let ((fields (catch :unevaluatable
                  (let ((*parse-indexical-dates?* nil))
                    (parse-date date)))))
    (unless (and (consp fields) (every #'integerp fields))
      (error "~s is not a date" date))
    fields))

(macrolet ((define-date-extractor (name index)
             `(defun ,name (date)
                ,(format nil "Field ~d of DATE (the year is field 0), or NIL when DATE is not that exact." index)
                (nth ,index (clyc-date-fields-or-error date)))))
  (define-date-extractor extract-date-year 0)
  (define-date-extractor extract-date-month-number 1)
  (define-date-extractor extract-date-day 2)
  (define-date-extractor extract-date-hour 3)
  (define-date-extractor extract-date-minute 4)
  (define-date-extractor extract-date-second 5))

(defun extract-date-millisecond (date)
  "The millisecond of DATE; NIL for a date to the second or coarser."
  (clyc-date-fields-or-error date)
  nil)

(defun clyc-date-truncated-to (date count)
  (let ((fields (clyc-date-fields-or-error date)))
    (when (< (length fields) count)
      (error "~s is not exact enough" date))
    (date-term (subseq fields 0 count))))

(defun cyc-hour-of-date (date)
  "The hour DATE is in, as a date term."
  (clyc-date-truncated-to date 4))

(defun cyc-minute-of-date (date)
  "The minute DATE is in, as a date term."
  (clyc-date-truncated-to date 5))

(defun comment-if-fort (object)
  "The comment of OBJECT when it is a constant or a stored function term."
  (and (fort-p object) (comment object)))

(defun sentence-variables (sentence)
  "The variables in SENTENCE, bound or free, each once."
  (let ((variables nil))
    (labels ((walk (object)
               (cond ((el-var? object) (pushnew object variables))
                     ((consp object) (walk (car object)) (walk (cdr object))))))
      (walk sentence))
    variables))

(defun bind-all-free-vars (sentence)
  "SENTENCE with a #$thereExists around it for each of its free variables."
  (let ((free (cond ((el-var? sentence) (list sentence))
                    ((consp sentence) (ignore-errors (sentence-free-variables sentence))))))
    (when (and (rest free) (consp sentence))
      ;; in the order the variables first appear
      (let ((order (reverse (sentence-variables sentence))))
        (setf free (sort (copy-list free) #'< :key (lambda (v) (or (position v order) 0))))))
    ;; the first variable of the sentence is bound innermost, as on the server
    (dolist (variable free sentence)
      (setf sentence (list #$thereExists variable sentence)))))

(defun nat-function (nat)
  "The function of NAT, a function term stored or not."
  (cond ((nart-p nat) (first (nart-hl-formula nat)))
        ((consp nat) (first nat))))

(defun kb-lookup-nart (formula)
  "The stored function term with FORMULA, or NIL."
  (and (consp formula) (ignore-errors (find-nart formula))))

(defun term-of-unit (nart)
  "The formula of NART, a stored function term; NIL for anything else."
  (and (nart-p nart) (nart-hl-formula nart)))

(defun powerset (list)
  "Every sublist of LIST that keeps its order."
  (check-type list 'listp)
  (if (null list)
      (list nil)
      (let ((rest (powerset (rest list))))
        (append rest (mapcar (lambda (subset) (cons (first list) subset)) rest)))))

(defun var-names-in-string (string)
  "The names of the variables written in STRING (?X and the like), last first."
  (check-type string 'stringp)
  (let ((names nil) (index 0) (length (length string)))
    (loop while (< index length)
          do (if (char= (char string index) #\?)
                 (let ((end (or (position-if-not (lambda (char) (or (alphanumericp char) (find char "-_?")))
                                                 string :start (1+ index))
                                length)))
                   (when (> end (1+ index))
                     (pushnew (subseq string index end) names :test #'string=))
                   (setf index (max end (1+ index))))
                 (incf index)))
    names))

(defun negative-scalar-interval? (object)
  "Is OBJECT a number below zero, or a quantity of one?"
  (cond ((realp object) (minusp object))
        ((and (consp object) (fort-p (first object)) (realp (second object))
              (null (cddr object)))
         (minusp (second object)))))

;; TIME-HAS-ARRIVED? is left out: the server answers T for every number (5,
;; -2.5, 0 and one of thirty digits), so what it compares is not known.

;; The internal id strings: the CFASL encoding of an object with the ids of
;; this image (a constant by its internal id, not its GUID), as hexadecimal
;; digits or in the URL-safe base 64 of the compact external strings.
(defun clyc-internal-cfasl-bytes (object)
  (flexi-streams:with-output-to-sequence (stream)
    (cfasl-output object stream)))

(defun hl-internal-id-string (object)
  "The CFASL encoding of OBJECT in this image's ids, as hexadecimal digits."
  (with-output-to-string (out)
    (map nil (lambda (byte) (format out "~:@(~2,'0x~)" byte))
         (clyc-internal-cfasl-bytes object))))

(defun compact-hl-internal-id-string (object)
  "The CFASL encoding of OBJECT in this image's ids, as a short string."
  (url-safe-base64 (clyc-internal-cfasl-bytes object)))

(defun hl-internal-id-string-p (object)
  "Could OBJECT be an HL-INTERNAL-ID-STRING: an even number of hexadecimal digits?"
  (and (stringp object) (evenp (length object))
       (every (lambda (char) (digit-char-p char 16)) object)))

(defun compact-hl-internal-id-string-p (object)
  "Could OBJECT be a COMPACT-HL-INTERNAL-ID-STRING?"
  (and (stringp object)
       (every (lambda (char) (or (alphanumericp char) (find char "-_"))) object)))

(defun clyc-object-from-cfasl-bytes (bytes)
  (let ((object (flexi-streams:with-input-from-sequence (stream bytes)
                  (cfasl-input stream))))
    (if (consp object)
        (or (ignore-errors (find-nart object)) object)
        object)))

(defun find-object-by-hl-internal-id-string (string)
  "The object whose HL-INTERNAL-ID-STRING is STRING."
  (check-type string 'stringp)
  (when (plusp (length string))
    (let ((bytes (make-array (floor (length string) 2) :element-type '(unsigned-byte 8))))
      (dotimes (i (length bytes))
        (setf (aref bytes i) (parse-integer string :start (* 2 i) :end (+ 2 (* 2 i)) :radix 16)))
      (clyc-object-from-cfasl-bytes bytes))))

(defun find-object-by-compact-hl-internal-id-string (string)
  "The object whose COMPACT-HL-INTERNAL-ID-STRING is STRING."
  (unless (or (null string) (compact-hl-internal-id-string-p string))
    (error "~s is not a compact HL internal id string" string))
  (when (plusp (length string))
    ;; a string of the right characters that is no encoding gives NIL on the
    ;; server, not an error
    (ignore-errors (clyc-object-from-cfasl-bytes (url-safe-base64-bytes string)))))

(defun maybe-find-object-by-hl-internal-id-string (string)
  "As FIND-OBJECT-BY-HL-INTERNAL-ID-STRING, with NIL where that signals an error."
  (and (hl-internal-id-string-p string)
       (ignore-errors (find-object-by-hl-internal-id-string string))))

(defun maybe-find-object-by-compact-hl-internal-id-string (string)
  "As FIND-OBJECT-BY-COMPACT-HL-INTERNAL-ID-STRING, with NIL where that signals an error."
  (ignore-errors (find-object-by-compact-hl-internal-id-string string)))

(defun maybe-find-object-by-compact-hl-external-id-string (string)
  "As FIND-OBJECT-BY-COMPACT-HL-EXTERNAL-ID-STRING, with NIL where that signals an error."
  (ignore-errors (find-object-by-compact-hl-external-id-string string)))

;;; The relations between two stretches of time, as functions. Written from
;;; the server's answers for 13 date terms and intervals against each other
;;; and 20 other pairs (forms test gap4). A date, an interval made of dates or
;;; #$Always-TimeInterval has bounds; a number is a moment; of anything else
;;; only this is known, that a thing is at the same time as itself. The
;;; server also follows the time relations asserted between terms of the KB;
;;; that is not done here.

(defun clyc-temporal-bounds (object)
  "The first and the last second of OBJECT, or NIL."
  ;; an integer is a moment; a float is not (5 against 5.5 gives NIL for
  ;; every relation on the server)
  (cond ((integerp object) (values object object))
        ((realp object) nil)
        (t (multiple-value-bind (start end)
               (ignore-errors (time-interval-bounds object))
             (when (and (realp start) (realp end))
               (values start (1- end)))))))

(defmacro define-temporal-relation (name reflexive? (s1 e1 s2 e2) documentation test)
  `(defun ,name (earlier-arg later-arg)
     ,documentation
     (multiple-value-bind (,s1 ,e1) (clyc-temporal-bounds earlier-arg)
       (multiple-value-bind (,s2 ,e2) (clyc-temporal-bounds later-arg)
         (declare (ignorable ,s1 ,e1 ,s2 ,e2))
         (if (and ,s1 ,s2)
             (if ,test t nil)
             ,(if reflexive?
                  '(and (equal earlier-arg later-arg) t)
                  nil))))))

(define-temporal-relation starts-after-ending-of? nil (s1 e1 s2 e2)
  "Does the first begin after the second is over?" (> s1 e2))
(define-temporal-relation starts-after-starting-of? nil (s1 e1 s2 e2)
  "Does the first begin after the second begins?" (> s1 s2))
(define-temporal-relation ends-after-ending-of? nil (s1 e1 s2 e2)
  "Does the first end after the second ends?" (> e1 e2))
(define-temporal-relation ends-after-starting-of? nil (s1 e1 s2 e2)
  "Is the first not over before the second begins?" (>= e1 s2))
(define-temporal-relation not-starts-after-ending-of? t (s1 e1 s2 e2)
  "Does the first begin no later than the second ends?" (<= s1 e2))
(define-temporal-relation not-starts-after-starting-of? t (s1 e1 s2 e2)
  "Does the first begin no later than the second begins?" (<= s1 s2))
(define-temporal-relation not-ends-after-ending-of? t (s1 e1 s2 e2)
  "Does the first end no later than the second ends?" (<= e1 e2))
(define-temporal-relation not-ends-after-starting-of? nil (s1 e1 s2 e2)
  "Is the first over before the second begins?" (< e1 s2))
(define-temporal-relation contiguous-after? nil (s1 e1 s2 e2)
  "Does the first begin at the moment the second is over?" (= s1 (1+ e2)))
(define-temporal-relation cotemporal? t (s1 e1 s2 e2)
  "Do the two begin and end together?" (and (= s1 s2) (= e1 e2)))
(define-temporal-relation temporal-bounds-identical? t (s1 e1 s2 e2)
  "Do the two begin and end together?" (and (= s1 s2) (= e1 e2)))
(define-temporal-relation temporally-cooriginating? t (s1 e1 s2 e2)
  "Do the two begin together?" (= s1 s2))
(define-temporal-relation temporally-coterminal? t (s1 e1 s2 e2)
  "Do the two end together?" (= e1 e2))
(define-temporal-relation starts-during? nil (s1 e1 s2 e2)
  "Does the first begin after the second begins and before it is over?"
  (and (< s2 s1) (<= s1 e2)))
(define-temporal-relation ends-during? nil (s1 e1 s2 e2)
  "Does the first end after the second begins and before it ends?"
  (and (< s2 e1) (< e1 e2)))
(define-temporal-relation overlaps-start? nil (s1 e1 s2 e2)
  "Does the first begin before the second and end inside it?"
  (and (< s1 s2) (<= s2 e1) (< e1 e2)))
(define-temporal-relation temporal-bounds-contain? nil (s1 e1 s2 e2)
  "Does the first begin before the second and end after it?"
  (and (< s1 s2) (< e2 e1)))
(define-temporal-relation temporal-bounds-intersect? t (s1 e1 s2 e2)
  "Do the two have a moment in common?" (and (<= s1 e2) (<= s2 e1)))
(define-temporal-relation temporally-subsumes? t (s1 e1 s2 e2)
  "Is the second inside the first, or the same?" (and (<= s1 s2) (<= e2 e1)))
(define-temporal-relation temporally-started-by? nil (s1 e1 s2 e2)
  "Is the second the first part of the first, and shorter?" (and (= s1 s2) (< e2 e1)))
(define-temporal-relation temporally-finished-by? nil (s1 e1 s2 e2)
  "Is the second the last part of the first, and shorter?" (and (= e1 e2) (< s1 s2)))

;;; Small utilities from the same list.

;; From the server's answers: 46341 times 46341 gives 4633 and 100000 times
;; 100000 gives 779264, the product modulo 2^24; a factor of 10^9 is an error
;; (and BIGNUMP is true of 2^29 - 1). ASSUMPTION: a fixnum there is an integer
;; below 2^24 in size.
(defun fixnum* (number-1 number-2)
  "The product of two small integers, cut to 24 bits."
  (flet ((small? (n) (and (integerp n) (< (abs n) (expt 2 24)))))
    (unless (and (small? number-1) (small? number-2))
      (error "FIXNUM* takes two fixnums, not ~s and ~s" number-1 number-2))
    (rem (* number-1 number-2) (expt 2 24))))

(defun el-zero-arity-formula-p (object)
  "Is OBJECT a formula with an operator and no argument?"
  (and (consp object) (null (cdr object))))

(defun atomic-sentence-arg4 (sentence)
  "The fourth argument of SENTENCE, or NIL."
  (and (consp sentence) (ignore-errors (nth 4 sentence))))

(defun intersect? (list-1 list-2)
  "Do the two lists have an element in common?"
  (unless (and (listp list-1) (listp list-2))
    (error "INTERSECT? takes two lists, not ~s and ~s" list-1 list-2))
  (and (some (lambda (element) (member element list-2)) list-1) t))

(defun supersetp (list-1 list-2)
  "Is every element of LIST-2 in LIST-1?"
  (unless (and (listp list-1) (listp list-2))
    (error "SUPERSETP takes two lists, not ~s and ~s" list-1 list-2))
  (and (subsetp list-2 list-1) t))

(defun sets-equal-equal? (list-1 list-2)
  "Have the two lists the same elements, compared with EQUAL?"
  (unless (and (listp list-1) (listp list-2))
    (error "SETS-EQUAL-EQUAL? takes two lists, not ~s and ~s" list-1 list-2))
  (and (subsetp list-1 list-2 :test #'equal)
       (subsetp list-2 list-1 :test #'equal)
       t))

(defun cyc-string-to-nth-code-point (string n)
  "The code of character N of STRING, counted from 0."
  (unless (and (stringp string) (integerp n))
    (error "~s and ~s are not a string and an index" string n))
  (char-code (char string n)))

(defun make-existential (variable sentence)
  "SENTENCE with VARIABLE bound by #$thereExists."
  (list #$thereExists variable sentence))

(defun compact-hl-external-id-string= (string-1 string-2)
  "Are the two the same compact HL external id string?"
  (and (stringp string-1) (stringp string-2) (string= string-1 string-2)))

;;; Fourth batch from the server's list (forms test gap6).

(defun deduction-supported-object (deduction)
  "The assertion DEDUCTION is an argument for."
  (unless (deduction-p deduction)
    (error "~s is not a deduction" deduction))
  (deduction-assertion deduction))

(defun kb-deduction-supported-object (deduction)
  "The assertion DEDUCTION is an argument for."
  (deduction-supported-object deduction))

(defun kb-rule-assertion? (object)
  "Is OBJECT an assertion that is a rule? NIL for a constant or function term,
an error for anything else, as on the server."
  (unless (or (assertion-p object) (fort-p object))
    (error "~s is not an assertion" object))
  (and (assertion-p object) (rule-assertion? object) t))

(defun all-constants ()
  "A list of every constant."
  (let ((constants nil))
    (do-constants (constant)
      (push constant constants))
    (nreverse constants)))

(defun kb-number-string ()
  "The number of the loaded KB, as a string."
  (and (kb-loaded) (princ-to-string (kb-loaded))))

(defun kb-loaded-string ()
  "The number of the loaded KB, as a string."
  (kb-number-string))

(defun default-el-var? (object)
  "Is OBJECT a variable with one of the names the system gives (?VAR0, ?VAR12)?"
  (and (symbolp object)
       (let ((name (symbol-name object)))
         (and (> (length name) 4)
              (string-equal "?VAR" name :end2 4)
              (every #'digit-char-p (subseq name 4))))))

(defun gather-predicate-rule-index-in-all-mts (predicate sense)
  "The rules with a literal of PREDICATE in their conclusion (SENSE :POS) or
condition (:NEG), whatever their microtheory."
  (and (fort-p predicate)
       (with-every-mt-relevant
         (case sense
           ((:pos :neg) (gather-predicate-rule-index predicate sense))
           ;; no sense: both, each rule once
           ((nil) (union (gather-predicate-rule-index predicate :pos)
                         (gather-predicate-rule-index predicate :neg)))))))

;; RULES-MENTIONING is not written: the server's count for a term lies between
;; the rules of all the term's rule indexes with and without duplicates (82
;; for #$genls, where Clyc's indexes hold 79 different rules in 86 entries),
;; and below both for #$different (65 for 67). What it leaves out is not
;; known.

;;; Fifth batch from the server's list (forms test gap7).

(defun clyc-quadratic-solution (a b c sign)
  (unless (and (realp a) (realp b) (realp c) (not (zerop a)))
    (error "~s, ~s and ~s are not the coefficients of a quadratic" a b c))
  (let ((discriminant (- (* b b) (* 4 a c))))
    (when (minusp discriminant)
      (error "No real solution"))
    (let ((root (if (rationalp discriminant)
                    (let ((numerator-root (isqrt (numerator discriminant)))
                          (denominator-root (isqrt (denominator discriminant))))
                      (if (and (= (* numerator-root numerator-root) (numerator discriminant))
                               (= (* denominator-root denominator-root) (denominator discriminant)))
                          (/ numerator-root denominator-root)
                          (sqrt (coerce discriminant 'double-float))))
                    (sqrt discriminant))))
      ;; the server has no fractions: 1/2 is 0.5 there, and 4/2 is 2
      (let ((solution (/ (+ (- b) (* sign root)) (* 2 a))))
        (if (and (rationalp solution) (not (integerp solution)))
            (coerce solution 'double-float)
            solution)))))

(defun cyc-quadratic-solution-positive (a b c)
  "The greater solution of a x^2 + b x + c = 0 for positive A: (-b + root) / 2a."
  (clyc-quadratic-solution a b c 1))

(defun cyc-quadratic-solution-negative (a b c)
  "The other solution of a x^2 + b x + c = 0: (-b - root) / 2a."
  (clyc-quadratic-solution a b c -1))

(defun expression-subst (new old expression)
  "EXPRESSION with NEW wherever OLD (an atom, compared with EQL) is."
  (cond ((eql expression old) new)
        ((consp expression)
         ;; the NIL that ends a list is not an element of it
         (cons (expression-subst new old (car expression))
               (if (null (cdr expression))
                   nil
                   (expression-subst new old (cdr expression)))))
        (t expression)))

(defun expression-nsubst (new old expression)
  "As EXPRESSION-SUBST; the original may destroy EXPRESSION."
  (expression-subst new old expression))

(defun make-existential-exact (variable-or-number number-or-variable sentence)
  "A #$thereExistExactly sentence from the three arguments as given."
  (list #$thereExistExactly variable-or-number number-or-variable sentence))

(defun make-existential-max (variable-or-number number-or-variable sentence)
  "A #$thereExistAtMost sentence from the three arguments as given."
  (list #$thereExistAtMost variable-or-number number-or-variable sentence))

(defun make-existential-min (variable-or-number number-or-variable sentence)
  "A #$thereExistAtLeast sentence from the three arguments as given."
  (list #$thereExistAtLeast variable-or-number number-or-variable sentence))

(defun cyc-substitute-quoted-formula-arg (argnum new-arg formula)
  "FORMULA with NEW-ARG as argument ARGNUM, inside #$Quote."
  (unless (and (integerp argnum) (consp formula))
    (error "~s is not an argument number of ~s" argnum formula))
  ;; a function term that is stored goes in as the stored term, as on the server
  (list #$Quote (replace-formula-arg argnum
                                     (or (and (consp new-arg) (ignore-errors (find-nart new-arg)))
                                         new-arg)
                                     formula)))

(defun gt-superior-in-what-mts (predicate inferior superior)
  "The microtheories in which INFERIOR is below SUPERIOR by PREDICATE,
#$genls, #$genlPreds or #$genlInverse; NIL for a term and itself. (The server
also answers for #$genlMt; that is not done.)"
  (and (fort-p predicate)
       (not (equal inferior superior))
       (remove-duplicates
        (apply #'append
               (remove-if-not
                #'listp
                (ignore-errors
                 (cond ((eq predicate #$genls) (min-mts-of-genls-paths inferior superior))
                       ((eq predicate #$genlPreds) (min-mts-of-genl-pred-paths inferior superior))
                       ((eq predicate #$genlInverse) (min-mts-of-genl-inverse-paths inferior superior)))))))))

(defparameter *term-classification-tree-mt* #$CurrentWorldDataCollectorMt-NonHomocentric
  "The microtheory the term classification tree is read in (the server's value).")

(defun term-classification-tree-mt ()
  *term-classification-tree-mt*)

(defun duplicate-nart-tuples ()
  "Lists of stored function terms that have the same formula; NIL in a sound KB."
  (let ((by-formula (make-hash-table :test #'equal))
        (duplicates nil))
    (do-narts (nart)
      (push nart (gethash (nart-hl-formula nart) by-formula)))
    (maphash (lambda (formula narts)
               (declare (ignore formula))
               (when (rest narts) (push narts duplicates)))
             by-formula)
    duplicates))

;;; Sixth batch from the server's list (forms test gap8).

(defun expression-sublis (alist expression)
  "EXPRESSION with each atom that is a key of ALIST (compared with EQL)
replaced by its value."
  (cond ((consp expression)
         (cons (expression-sublis alist (car expression))
               (if (null (cdr expression))
                   nil
                   (expression-sublis alist (cdr expression)))))
        (t (let ((pair (assoc expression alist)))
             (if pair (cdr pair) expression)))))

(defun expression-nsublis (alist expression)
  "As EXPRESSION-SUBLIS; the original may destroy EXPRESSION."
  (expression-sublis alist expression))

(defun assertion-find-if (test assertion)
  "The first part of ASSERTION that satisfies TEST: of a fact's formula, of a
rule's clause (conditions, then conclusions). NIL for what is no assertion."
  (unless (assertion-p assertion)
    (return-from assertion-find-if nil))
  (labels ((walk (object)
             (cond ((funcall test object) (return-from assertion-find-if object))
                   ((consp object)
                    (loop for rest on object
                          do (walk (car rest))
                             (when (and (cdr rest) (atom (cdr rest))) (walk (cdr rest))))))))
    (walk (if (gaf-assertion? assertion)
              (assertion-formula assertion)
              (assertion-cnf assertion)))
    nil))

(defun printed-forms-equal? (form-1 form-2)
  "Do the two print alike? A string counts as the form it would be read as,
so spacing, letter case and string quotes make no difference."
  (flet ((form (object)
           (if (stringp object)
               (handler-case (let ((*read-eval* nil))
                               (multiple-value-bind (form end) (read-from-string object)
                                 (if (= end (length object)) form object)))
                 (error () object))
               object)))
    (and (string-equal (princ-to-string (form form-1)) (princ-to-string (form form-2))) t)))

;;; Seventh batch (steps test skfn): skolem functions.

(defun skolem-function? (object)
  "Is OBJECT a skolem function: a constant that is an instance of #$SkolemFunction?"
  (and (fort-p object) (ignore-errors (skolem-function-p object)) t))

(defun reified-skolem-fn? (object)
  "Is OBJECT a skolem function of the KB?"
  (skolem-function? object))

;; The server gives no assertion for the skolem function of a rule it has
;; just made, nor for anything else tried. ASSUMPTION: the function reads the
;; #$skolem facts of older KBs, of which OpenCyc 4.0 has none.
(defun skolem-defn-assertions (object)
  "The assertions that define OBJECT, a skolem function; none in this KB."
  (declare (ignore object))
  nil)

;;; [Clyc] NEW 2026-12-28. Small utilities the OpenCyc 4.0 server has under
;;; these names, each written from the server's answers (the macros from
;;; what MACROEXPAND-1 gives there); forms test gap10.

(defmacro first-of (a b)
  "A when it is true, else B (A is evaluated twice, as on the server)."
  `(if ,a ,a ,b))

(defmacro fxor (a b)
  "True when just one of A and B is true."
  `(not (eq (not ,a) (not ,b))))

(defmacro fimplies (a b)
  "True unless A is true and B is not (T or NIL: the server's COR gives T)."
  `(and (or (not ,a) ,b) t))

(defmacro fequiv (a b)
  "True when A and B are both true or both false."
  `(eq (not ,a) (not ,b)))

(defmacro funcall-if (function &rest args)
  "FUNCTION applied to ARGS when FUNCTION is not NIL."
  `(when ,function (funcall ,function ,@args)))

(defmacro cinc-alist (key alist &optional (test 'eql) (delta 1))
  "Add DELTA to the number KEY has in ALIST, a place; a KEY not there is
added with 0 first."
  (let ((pair (gensym "PAIR")))
    `(let ((,pair (assoc ,key ,alist :test ',test)))
       (unless ,pair
         (setf ,pair (cons ,key 0))
         (push ,pair ,alist))
       (rplacd ,pair (+ (cdr ,pair) ,delta)))))

(defmacro cdec-alist (key alist &optional (test 'eql))
  "Take 1 from the number KEY has in ALIST."
  `(cinc-alist ,key ,alist ,test -1))

(defmacro csetf-delete (item place)
  "Delete ITEM from the sequence in PLACE."
  `(setf ,place (delete ,item ,place)))

(defmacro do-vector ((var vector &key done backward?) &body body)
  "BODY for each element of VECTOR, until DONE is true; from the end when
BACKWARD?."
  (let ((v (gensym "V")) (i (gensym "I")) (n (gensym "N")))
    `(let* ((,v ,vector) (,n (length ,v)))
       (dotimes (,i ,n)
         (when ,done (return))
         (let ((,var (aref ,v (if ,backward? (- ,n ,i 1) ,i))))
           ,@body)))))

(defmacro csome-vector ((var vector done) &body body)
  "BODY for each element of VECTOR until DONE is true."
  `(do-vector (,var ,vector :done ,done) ,@body))

(defmacro dolists (bindings &body body)
  "BODY with each (VAR LIST) of BINDINGS stepped together, until the
shortest list ends."
  (let ((tails (mapcar (lambda (b) (gensym (format nil "CURRENT-~a" (car b)))) bindings)))
    `(do ,(mapcar (lambda (b tail) `(,tail ,(cadr b) (cdr ,tail))) bindings tails)
         ((not (and ,@(reverse tails))))
       (let ,(mapcar (lambda (b tail) `(,(car b) (car ,tail))) bindings tails)
         ,@body))))

(defmacro mapexp ((result var list) exp &body body)
  "BODY with RESULT bound to the values of EXP for each VAR in LIST."
  `(let ((,result nil))
     (dolist (,var (reverse ,list))
       (push ,exp ,result))
     ,@body))

(deflexical *clyc-subl-special-operators*
  '(pwhen punless pif pcond clet csetq cdolist cdotimes cdo cdo-all-symbols progn fif fwhen
    funless cand cor cnot cpush cpushnew cpop cinc cdec ccatch cunwind-protect csome
    cmultiple-value-bind cdestructuring-bind csetf cprogv cdohash ctime cvs-id
    define defmacro deflexical defglobal defparameter defvar defconstant defstruct
    with-error-handler catch-error-message ignore-errors
    multiple-value-list nth-value function quote declare ret must check-type)
  "Operators that are part of the SubL language itself, for which the server's
MACRO-OPERATOR-P is false though they are macros here.")

(defun macro-operator-p (object)
  "Is OBJECT the name of a macro (and not an operator of SubL itself)?"
  (and (symbolp object)
       object
       (macro-function object)
       (not (member object *clyc-subl-special-operators* :test #'string=))
       (not (eq (symbol-package object) (find-package :common-lisp)))
       t))

(defun sethash (key table value)
  "Store VALUE under KEY in TABLE."
  (setf (gethash key table) value))

(defun lengths= (sequences n &optional count-dotted?)
  "Has every sequence in the list SEQUENCES the length N?"
  (declare (ignore count-dotted?)) ; [Clyc] 2026-12-30: the server takes a third argument; no effect seen
  (unless (listp sequences)
    (error "~s is not of type: LIST." sequences))
  (when sequences
    (unless (numberp n)
      (error "Not a number: ~s." n)))
  (dolist (s sequences t)
    (unless (typep s 'sequence)
      (error "~s is not of type: SEQUENCE." s))
    (unless (= (length s) n)
      (return nil))))

(defun set-char (string index char)
  "Put CHAR at INDEX of STRING; the string."
  (setf (char string index) char)
  string)

(defun tree-matches-pattern (tree pattern)
  "Is TREE the same as PATTERN, where :ANYTHING in PATTERN stands for any
part?"
  (cond ((eq pattern :anything) t)
        ((and (consp tree) (consp pattern))
         (and (tree-matches-pattern (car tree) (car pattern))
              (tree-matches-pattern (cdr tree) (cdr pattern))))
        ((or (consp tree) (consp pattern)) nil)
        (t (equal tree pattern))))

(defstruct (clyc-hash-table-iterator (:constructor make-clyc-hash-table-iterator (pairs)))
  pairs)

(defun make-hash-table-iterator (table)
  "A walk over the entries of TABLE as they are now."
  (unless (hash-table-p table)
    (error "~s is not of type: HASHTABLE." table))
  (let ((pairs nil))
    (maphash (lambda (k v) (push (cons k v) pairs)) table)
    (make-clyc-hash-table-iterator (nreverse pairs))))

(defun hash-table-iterator-p (object)
  (clyc-hash-table-iterator-p object))

(defun hash-table-iterator-done-p (iterator)
  "Has ITERATOR no entry left?"
  (null (clyc-hash-table-iterator-pairs iterator)))

(defun hash-table-iterator-key (iterator)
  (if (clyc-hash-table-iterator-pairs iterator)
      (car (first (clyc-hash-table-iterator-pairs iterator)))
      (error "The iterator is done")))

(defun hash-table-iterator-value (iterator)
  (if (clyc-hash-table-iterator-pairs iterator)
      (cdr (first (clyc-hash-table-iterator-pairs iterator)))
      (error "The iterator is done")))

(defun hash-table-iterator-next (iterator)
  "Step ITERATOR to its next entry; the iterator."
  (pop (clyc-hash-table-iterator-pairs iterator))
  iterator)

(defun destroy-hash-table-iterator (iterator)
  (setf (clyc-hash-table-iterator-pairs iterator) nil)
  nil)

(defun expression-ntransform (expression pred transform &optional transform-sequence-variables?
                                                         (transformation-limit *default-transformation-limit*))
  "EXPRESSION-TRANSFORM that changes EXPRESSION itself."
  (expression-ntransform-int expression pred transform transform-sequence-variables?
                             transformation-limit 0 nil nil))

(defun time-has-arrived? (universal-time)
  "Is UNIVERSAL-TIME past?"
  (unless (realp universal-time)
    (error "~s is not a time" universal-time))
  (< universal-time (get-universal-time)))

(defun short-bignum-p (object)
  "An integer too big for a fixnum of the server (24 bits) that fits in 32
bits with its sign."
  (and (integerp object) (<= (expt 2 24) object) (< object (expt 2 31))))

(defun assemble-fixnums-to-integer (sign &rest bytes)
  "The integer whose bytes, lowest first, are BYTES; negative when SIGN is."
  (let ((value 0) (shift 0))
    (dolist (b bytes)
      (setf value (+ value (ash (logand b 255) shift)))
      (incf shift 8))
    (if (and (realp sign) (minusp sign)) (- value) value)))

(defun package-locked-p (package)
  (unless (packagep package)
    (error "~s is not of type: PACKAGE." package))
  (and (sb-ext:package-locked-p package) t))

(defun kb-nart-hl-formula (object)
  "The formula of OBJECT, a function term. As on the server, any other KB
object is read by its number: the formula of the function term with the
number of that constant or assertion, if there is one."
  (let ((id (cond ((nart-p object) (nart-id object))
                  ((constant-p object) (constant-internal-id object))
                  ((assertion-p object) (assertion-id object))
                  (t (error "~s is not of type STRUCTURE." object)))))
    (let ((nart (and (integerp id) (find-nart-by-id id))))
      (and nart (nart-hl-formula nart)))))

(dolist (symbol '(macro-operator-p sethash lengths= set-char tree-matches-pattern
                  make-hash-table-iterator hash-table-iterator-p hash-table-iterator-done-p
                  hash-table-iterator-key hash-table-iterator-value hash-table-iterator-next
                  destroy-hash-table-iterator expression-ntransform time-has-arrived?
                  short-bignum-p assemble-fixnums-to-integer package-locked-p kb-nart-hl-formula))
  (register-api-predefined-function symbol))
(dolist (symbol '(first-of fxor fimplies fequiv funcall-if cinc-alist cdec-alist csetf-delete
                  do-vector csome-vector dolists mapexp))
  (register-api-predefined-macro symbol))

;;; [Clyc] NEW 2026-12-28, second batch of the day: the general macros of the
;;; server's list, each written from its expansion there (MACROEXPAND-1) and
;;; checked on values (forms test gap11). The macros that open files or
;;; start processes (WITH-TEXT-FILE, WITH-BINARY-FILE and the like) are not
;;; among them.

(defmacro cdocons ((var list &key done) &body body)
  "BODY with VAR on LIST and each of its tails, until DONE."
  `(do ((,var ,list (cdr ,var)))
       ((or ,done (atom ,var)))
     ,@body))

(defmacro cdovector ((var vector) &body body)
  `(do-vector (,var ,vector) ,@body))

(defmacro smart-csomevector ((var vector done) &body body)
  `(do-vector (,var ,vector :done ,done) ,@body))

(defmacro cmultiple-value-setq (vars form)
  `(multiple-value-setq ,vars ,form))

(defmacro cpush-all (items place)
  "Push each of ITEMS, a list or a vector, onto PLACE."
  (let ((item (gensym "ITEM")))
    `(map nil (lambda (,item) (push ,item ,place)) ,items)))

(defmacro cpush-end (item place)
  "Put ITEM at the end of the list in PLACE."
  `(setf ,place (nconc ,place (list ,item))))

(defmacro cpush-if (item place)
  "Push ITEM onto PLACE unless it is NIL."
  (let ((value (gensym "VALUE")))
    `(let ((,value ,item))
       (when ,value (push ,value ,place)))))

(defmacro cpushnew-all (items place &optional (test '#'eql) (key '#'identity))
  (let ((item (gensym "ITEM")))
    `(map nil (lambda (,item) (pushnew ,item ,place :test ,test :key ,key)) ,items)))

(defmacro cpushnew-end (item place &key (test '#'eql) (key '#'identity))
  "Put ITEM at the end of the list in PLACE unless it is a member."
  (let ((value (gensym "VALUE")))
    `(let ((,value ,item))
       (unless (member ,value ,place :test ,test :key ,key)
         (cpush-end ,value ,place)))))

(defmacro cpushnew-if (item place &optional (test '#'eql) (key '#'identity))
  (let ((value (gensym "VALUE")))
    `(let ((,value ,item))
       (when ,value (pushnew ,value ,place :test ,test :key ,key)))))

(defmacro ccatch-ignore (tag &body body)
  "BODY, with a throw to TAG caught and not kept."
  `(catch ,tag ,@body))

(defmacro cunwind-on-failure (protected-form &body cleanup)
  "PROTECTED-FORM; CLEANUP only when it does not finish."
  (let ((finished (gensym "FINISHED")))
    `(let ((,finished nil))
       (unwind-protect (progn ,protected-form (setf ,finished t))
         (unless ,finished ,@cleanup)))))

(defmacro cunwind-protect-with-fail-clause (protected-form fail-clause &body cleanup)
  "PROTECTED-FORM, then CLEANUP always, FAIL-CLAUSE first when it does not finish."
  (let ((finished (gensym "FINISHED")))
    `(let ((,finished nil))
       (unwind-protect (progn ,protected-form (setf ,finished t))
         (unwind-protect (unless ,finished ,fail-clause)
           ,@cleanup)))))

(defmacro do-list ((var list &key done) &body body)
  (let ((tail (gensym "TAIL")))
    `(do ((,tail ,list (cdr ,tail)))
         ((or ,done (null ,tail)))
       (let ((,var (car ,tail)))
         ,@body))))

(defmacro do-list-index ((index var list &key done) &body body)
  (let ((tail (gensym "TAIL")))
    `(do ((,tail ,list (cdr ,tail))
          (,index 0 (1+ ,index)))
         ((or ,done (null ,tail)))
       (let ((,var (car ,tail)))
         ,@body))))

(defmacro do-list-with-tail ((var tail-var list &key done) &body body)
  (let ((tail (gensym "TAIL")))
    `(cdocons (,tail ,list :done ,done)
       (let ((,var (car ,tail)) (,tail-var (cdr ,tail)))
         ,@body))))

(defmacro do-pairs ((var-1 var-2 list &key done) &body body)
  "BODY for every two elements of LIST, the earlier one in VAR-1."
  (let ((tail (gensym "TAIL")) (rest (gensym "REST")))
    `(cdocons (,tail ,list :done ,done)
       (let ((,var-1 (first ,tail)))
         (do ((,rest (rest ,tail) (cdr ,rest)))
             ((or ,done (null ,rest)))
           (let ((,var-2 (car ,rest)))
             ,@body))))))

(defmacro do-numbers ((var &key (start 0) end (delta 1) done) &body body)
  "BODY with VAR from START by DELTA while short of END, until DONE."
  (let ((limit (gensym "END")) (step (gensym "DELTA")))
    `(let ((,limit ,end) (,step ,delta))
       (do ((,var ,start (+ ,var ,step)))
           ((or ,done
                (and ,limit (if (minusp ,step) (<= ,var ,limit) (>= ,var ,limit)))))
         ,@body))))

(defmacro do-alist-keys ((key alist &key done) &body body)
  (let ((pair (gensym "PAIR")))
    `(do-list (,pair ,alist :done ,done)
       (let ((,key (car ,pair)))
         ,@body))))

(defmacro do-alist-values ((value alist &key done) &body body)
  (let ((pair (gensym "PAIR")))
    `(do-list (,pair ,alist :done ,done)
       (let ((,value (cdr ,pair)))
         ,@body))))

(defmacro do-plist-properties ((property plist &key done) &body body)
  (let ((tail (gensym "TAIL")))
    `(do ((,tail ,plist (cddr ,tail)))
         ((or ,done (null ,tail)))
       (let ((,property (car ,tail)))
         ,@body))))

(defmacro do-plist-values ((value plist &key done) &body body)
  (let ((tail (gensym "TAIL")))
    `(do ((,tail ,plist (cddr ,tail)))
         ((or ,done (null ,tail)))
       (let ((,value (cadr ,tail)))
         ,@body))))

(defmacro do-sequence-index ((index var sequence &key done) &body body)
  (let ((seq (gensym "SEQ")) (n (gensym "N")))
    `(let* ((,seq ,sequence) (,n (length ,seq)))
       (do ((,index 0 (1+ ,index)))
           ((or ,done (>= ,index ,n)))
         (let ((,var (elt ,seq ,index)))
           ,@body)))))

(defmacro do-sequence ((var sequence &key done) &body body)
  (let ((index (gensym "INDEX")))
    `(do-sequence-index (,index ,var ,sequence :done ,done) ,@body)))

(defmacro do-string ((char string &key char-num (start 0) end done) &body body)
  (let ((s (gensym "S")) (index (or char-num (gensym "INDEX"))))
    `(let ((,s ,string))
       (do-numbers (,index :start ,start :end (or ,end (length ,s)) :done ,done)
         (let ((,char (char ,s ,index)))
           ,@body)))))

(defmacro do-string-index ((index char string &key (start 0) end done) &body body)
  `(do-string (,char ,string :char-num ,index :start ,start :end ,end :done ,done) ,@body))

(defmacro do-vector-index ((index var vector &key done backward?) &body body)
  (let ((v (gensym "V")) (n (gensym "N")) (count (gensym "COUNT")))
    `(let* ((,v ,vector) (,n (length ,v)))
       (do ((,count 0 (1+ ,count)))
           ((or ,done (>= ,count ,n)))
         (let* ((,index (if ,backward? (- ,n ,count 1) ,count))
                (,var (aref ,v ,index)))
           ,@body)))))

(defmacro possibly-ignore-errors (test &body body)
  `(if ,test (ignore-errors ,@body) (progn ,@body)))

(defmacro warn-on-errors (&body body)
  "BODY, with an error turned into a warning. The value is NIL."
  ;; [Clyc] 2026-12-30 (macrouse): NIL also when there is no error, as on
  ;; the server ((warn-on-errors (+ 1 2)) is NIL).
  `(handler-case (progn ,@body nil)
     (error (e) (warn "~A" e) nil)))

(defmacro possibly-warn-on-errors (test &body body)
  `(if ,test (warn-on-errors ,@body) (progn ,@body)))

(defmacro punless-error (form &body body)
  "FORM, then BODY unless FORM signalled an error."
  (let ((failed (gensym "FAILED")))
    `(let ((,failed nil))
       (handler-case ,form (error () (setf ,failed t)))
       (unless ,failed ,@body))))

(defmacro pwhen-error (form &body body)
  "FORM, then BODY when FORM signalled an error."
  (let ((failed (gensym "FAILED")))
    `(let ((,failed nil))
       (handler-case ,form (error () (setf ,failed t)))
       (when ,failed ,@body))))

(defmacro silently (&body body)
  "BODY with nothing printed and warnings dropped."
  `(let ((*standard-output* (make-broadcast-stream))
         (*error-output* (make-broadcast-stream)))
     (handler-bind ((warning #'muffle-warning))
       ,@body)))

(defmacro with-lock-held ((lock) &body body)
  (let ((l (gensym "LOCK")) (held (gensym "HELD")))
    `(let ((,l ,lock) (,held nil))
       (unwind-protect (progn (setf ,held (seize-lock ,l)) ,@body)
         (when ,held (release-lock ,l))))))

(defmacro with-default-error-handling (&body body) `(progn ,@body))
(defmacro with-sublisp-error-handling (&body body) `(progn ,@body))

;; [Clyc] 2026-12-30 (forms test macrouse): the features of the OpenCyc 4.0
;; server (its *FEATURES*, asked). The feature macros of the API test these,
;; not the features of the Lisp underneath: on the server :UNIX and :LINUX
;; are no features, :CYC-OPENCYC and :CYC-LEXICON are.
(defparameter *clyc-cyc-features*
  '(:cyc-api-lockdown :cyc-browser :cyc-date :cyc-event :cyc-grapher :cyc-html
    :cyc-lexicon :cyc-opencyc :cyc-pph :cyc-quant :cyc-reformulator :cyc-regex
    :cyc-time :cyc-wordnet :sl2java))

(defun clyc-feature-expression-true? (expression)
  "Is EXPRESSION (a feature, or one built with :AND, :OR and :NOT) true of
the features of OpenCyc?"
  (cond ((atom expression) (and (member expression *clyc-cyc-features*) t))
        ((member (car expression) '(:not not))
         (not (clyc-feature-expression-true? (cadr expression))))
        ((member (car expression) '(:and and))
         (every #'clyc-feature-expression-true? (cdr expression)))
        ((member (car expression) '(:or or))
         (some #'clyc-feature-expression-true? (cdr expression)))
        (t nil)))

(defun clyc-feature-clause (clauses)
  (dolist (clause clauses nil)
    (when (or (and (symbolp (car clause)) (string= (car clause) "OTHERWISE"))
              (clyc-feature-expression-true? (car clause)))
      (return clause))))

(defmacro fcase-feature (&rest clauses)
  "The value of the first clause (FEATURE VALUE) whose feature this system
has; (OTHERWISE VALUE) for none. Chosen when the form is expanded."
  (cadr (clyc-feature-clause clauses)))

(defmacro pcase-feature (&rest clauses)
  `(progn ,@(cdr (clyc-feature-clause clauses))))

(defmacro fwhen-feature (feature value) `(fcase-feature (,feature ,value)))
(defmacro funless-feature (feature value) `(fcase-feature (,feature nil) (otherwise ,value)))
(defmacro fif-feature (feature then else) `(fcase-feature (,feature ,then) (otherwise ,else)))
(defmacro fimplies-feature (feature value) `(fcase-feature (,feature ,value) (otherwise t)))
(defmacro feature-match (feature) `(fwhen-feature ,feature t))
(defmacro pwhen-feature (feature &body body) `(pcase-feature (,feature ,@body)))
(defmacro punless-feature (feature &body body) `(pcase-feature (,feature) (otherwise ,@body)))
(defmacro pif-feature (feature then else) `(pcase-feature (,feature ,then) (otherwise ,else)))

;; The server compiles these checks away (ASSERT-TYPE expands to (IGNORE X)).
(defmacro assert-type (object type) (declare (ignore type)) `(progn ,object nil))
(defmacro assert-type-if-present (object type) (declare (ignore type)) `(progn ,object nil))
(defmacro assert-list-type (object type) (declare (ignore type)) `(progn ,object nil))
(defmacro assert-plist-type (object type) (declare (ignore type)) `(progn ,object nil))
(defmacro assert-must (form &rest format-args) (declare (ignore form format-args)) '(progn))

(dolist (symbol '(cdocons cdovector smart-csomevector cmultiple-value-setq cpush-all cpush-end
                  cpush-if cpushnew-all cpushnew-end cpushnew-if ccatch-ignore cunwind-on-failure
                  cunwind-protect-with-fail-clause do-list do-list-index do-list-with-tail do-pairs
                  do-numbers do-alist-keys do-alist-values do-plist-properties do-plist-values
                  do-sequence-index do-sequence do-string do-string-index do-vector-index
                  possibly-ignore-errors warn-on-errors possibly-warn-on-errors punless-error
                  pwhen-error silently with-lock-held with-default-error-handling
                  with-sublisp-error-handling fcase-feature pcase-feature fwhen-feature
                  funless-feature fif-feature fimplies-feature feature-match pwhen-feature
                  punless-feature pif-feature assert-type assert-type-if-present assert-list-type
                  assert-plist-type assert-must))
  (register-api-predefined-macro symbol))

;;; [Clyc] 2026-12-30 (forms test tall). The server's twenty-nine ALL-<temporal
;;; relation> functions, asked on four new events with eighteen temporal facts
;;; asserted among them, take no notice of the facts: each gives NIL, or the
;;; term alone (the reflexive relations), or signals an error, whatever is
;;; asserted (OpenCyc 4.0 has no stored fact of these predicates and, it
;;; seems, no working time module behind the names). They are defined here to
;;; answer as the server does, no more.
(defmacro define-clyc-idle-temporal-closure (name kind)
  `(defun ,name (term &optional mt tv)
     (declare (ignorable term mt tv))
     ,(ecase kind
        (:nil nil)
        (:self '(list term))
        (:error `(error "~S: the temporal relation module is not available" ',name)))))

(define-clyc-idle-temporal-closure all-contiguous-after :nil)
(define-clyc-idle-temporal-closure all-contiguous-after-inverse :nil)
(define-clyc-idle-temporal-closure all-cotemporal :self)
(define-clyc-idle-temporal-closure all-ends-after-ending-of :error)
(define-clyc-idle-temporal-closure all-ends-after-ending-of-inverse :nil)
(define-clyc-idle-temporal-closure all-ends-after-starting-of :error)
(define-clyc-idle-temporal-closure all-ends-after-starting-of-inverse :nil)
(define-clyc-idle-temporal-closure all-ends-during :error)
(define-clyc-idle-temporal-closure all-ends-during-inverse :nil)
(define-clyc-idle-temporal-closure all-overlaps-start :nil)
(define-clyc-idle-temporal-closure all-overlaps-start-inverse :error)
(define-clyc-idle-temporal-closure all-starts-after-ending-of :error)
(define-clyc-idle-temporal-closure all-starts-after-ending-of-inverse :nil)
(define-clyc-idle-temporal-closure all-starts-after-starting-of :error)
(define-clyc-idle-temporal-closure all-starts-after-starting-of-inverse :nil)
(define-clyc-idle-temporal-closure all-starts-during :error)
(define-clyc-idle-temporal-closure all-starts-during-inverse :nil)
(define-clyc-idle-temporal-closure all-temporal-bounds-contain :nil)
(define-clyc-idle-temporal-closure all-temporal-bounds-contain-inverse :error)
(define-clyc-idle-temporal-closure all-temporal-bounds-identical :self)
(define-clyc-idle-temporal-closure all-temporal-bounds-intersect :error)
(define-clyc-idle-temporal-closure all-temporally-cooriginating :self)
(define-clyc-idle-temporal-closure all-temporally-coterminal :self)
(define-clyc-idle-temporal-closure all-temporally-finished-by :nil)
(define-clyc-idle-temporal-closure all-temporally-finished-by-inverse :error)
(define-clyc-idle-temporal-closure all-temporally-started-by :error)
(define-clyc-idle-temporal-closure all-temporally-started-by-inverse :nil)
(define-clyc-idle-temporal-closure all-temporally-subsumes :self)
(define-clyc-idle-temporal-closure all-temporally-subsumes-inverse :error)

;;; [Clyc] 2026-12-30 (forms test gap14): four more names of the server's (BOOLEAN is a symbol of the Lisp
;;; package here and is left alone)
;;; list, each as the server answers on the arguments tried.

(defvar *clyc-start-universal-time* (get-universal-time))

(defun cycl-start-time ()
  "The universal time at which this image was built or started."
  *clyc-start-universal-time*)

(defun date-kb-loaded-p ()
  "Has a KB been loaded?"
  (and (plusp (constant-count)) t))

(defun keyword-for-pos (pos)
  "The keyword for a part of speech: :NOUN for #$CountNoun, :VERB for #$Verb,
NIL for what is no part of speech. ASSUMPTION: by the genls #$Noun and #$Verb;
the server's other keywords were not asked for."
  (when (fort-p pos)
    (let ((*relevant-mt-function* #'relevant-mt-is-everything)
          (*mt* #$EverythingPSC))
      (cond ((ignore-errors (genl? pos #$Noun)) :noun)
            ((ignore-errors (genl? pos #$Verb)) :verb)))))

(defun lexical-mt-for-language (language)
  "The microtheory with the lexicon of LANGUAGE: #$GeneralEnglishMt for
#$EnglishLanguage, NIL for anything else tried."
  (when (eq language #$EnglishLanguage) #$GeneralEnglishMt))

;;; [Clyc] RECONSTRUCTED 2026-12-30: :cache-inference-results?. Learned from
;;; the server (forms test qprops3 and the probe beside it): when the
;;; question is one atomic sentence, each conclusion a rule gives while the
;;; inference runs, from an antecedent proved without a rule, is stored at
;;; once in the microtheory of its literal as a deduction from the rule and
;;; what proved the antecedent. A lookup later in the same inference finds
;;; it, and so a conclusion that rests on another rule's conclusion is stored
;;; only when the search came to it after that one was stored (the server
;;; stores (R A D) from (Q A B) and (Q B D) when the question is closed, not
;;; when both places are open). A later question finds what was stored
;;; without rules, and it goes when a support goes. Nothing is stored for a
;;; conjunction, a disjunction, a negation or an implication.

(defun clyc-cacheable-conclusion? (sentence mt)
  (and (consp sentence)
       (fort-p (first sentence))
       (not (member mt (list #$InferencePSC #$EverythingPSC)))
       (not (clyc-tree-find-variable sentence))))

(defun clyc-tree-find-variable (tree)
  (cond ((consp tree) (or (clyc-tree-find-variable (car tree))
                          (clyc-tree-find-variable (cdr tree))))
        ((null tree) nil)
        (t (or (variable-p tree) (el-var? tree)))))

(defun clyc-proof-proven-literals (proof)
  "The positive literals PROOF proves, as (MT SENTENCE) pairs with PROOF's values in place."
  (let ((problem (proof-supported-problem proof)))
    (ignore-errors
     (let ((clauses (problem-query problem)))
       (and (consp clauses) (null (cdr clauses))
            (null (first (first clauses)))
            (apply-bindings (proof-bindings proof) (second (first clauses))))))))

(defun clyc-stored-literal-assertions (literals)
  "The assertions of LITERALS when each is stored as one, or NIL."
  (and literals
       (let ((assertions (mapcar (lambda (literal)
                                   (and (not (clyc-tree-find-variable literal))
                                        (ignore-errors
                                         (find-assertion-cycl (inference-answer-hl-to-el (second literal))
                                                              (first literal)))))
                                 literals)))
         (and (every #'assertion-p assertions) assertions))))

(defun clyc-cache-conclusion (sentence mt supports)
  (when (and (clyc-cacheable-conclusion? sentence mt) supports)
    (let ((el-sentence (inference-answer-hl-to-el sentence))
          ;; what proves that a new function term is one is no support
          (supports (remove-if (lambda (support)
                                 (and (not (assertion-p support))
                                      (eq #$termOfUnit (ignore-errors (first (support-sentence support))))))
                               supports)))
      ;; a conclusion with a new skolem term is stored, which an edit may
      ;; not do
      (let ((*inhibit-skolem-asserts?* nil))
        (ignore-errors
         ;; written to the journal when it can be read back: not with a
         ;; skolem term, whose name is made anew at each replay
         (if (and (every #'assertion-p supports)
                  (not (formula-find-if #'fast-reified-skolem? el-sentence t)))
             (cyc-add-argument el-sentence supports mt)
             (cyc-add-argument-unjournalled el-sentence supports mt nil nil)))))))

(defun clyc-proof-tree-has-rule? (proof)
  (or (generalized-transformation-proof-p proof)
      (some #'clyc-proof-tree-has-rule? (proof-direct-subproofs proof))))

(defun clyc-proof-tree-supports (proof)
  (remove-duplicates (append (copy-list (proof-supports proof))
                             (mapcan #'clyc-proof-tree-supports (proof-direct-subproofs proof)))
                     :test #'equal :from-end t))

(defun clyc-cache-transformation-proof (proof)
  "Stores what the rule of PROOF concluded, when what proved its antecedent used no rule."
  (let ((subproofs (proof-direct-subproofs proof))
        (literals (clyc-proof-proven-literals proof))
        (rule (first (proof-supports proof))))
    (when (and literals (assertion-p rule)
               (notany #'clyc-proof-tree-has-rule? subproofs))
      (let ((sub-literals (and (cdr literals) subproofs
                               (clyc-proof-proven-literals (first subproofs))))
            (supports (cons rule (mapcan #'clyc-proof-tree-supports subproofs))))
        (dolist (literal literals)
          (unless (member literal sub-literals :test #'equal)
            (clyc-cache-conclusion (second literal) (first literal) supports)))))))

(defun clyc-cacheable-question? (query)
  (and (consp query)
       (fort-p (first query))
       (not (member (first query)
                    (list #$and #$or #$not #$implies #$thereExists #$forAll #$ist)))))

;; [Clyc] 2026-12-30, two names the server has (forms test apizero3). NEW.
(unless (macro-function 'cpushnew)
  (defmacro cpushnew (item place &optional (test '#'eql) (key '#'identity))
    "[Clyc] SubL's PUSHNEW, with the test and the key as plain arguments."
    `(pushnew ,item ,place :test ,test :key ,key)))

(defun tl-var-to-el (object)
  "[Clyc] The EL variable for an HL variable (?var0 for the first); anything
else as it is. From the server."
  (if (variable-p object)
      (intern (format nil "?var~d" (variable-id object)) :clyc)
      object))

;;; [Clyc] 2026-12-30, NEW (forms test illq). An inference, a proof, a
;;; strategy and an answer had no print function, and the default one for a
;;; structure follows every slot: printing the inference object that a
;;; :continuable? question returns ran until the stack was gone and took the
;;; image down. Each is printed short now, as the server prints
;;; #<INFERENCE 0 in #<PROBLEM-STORE 7 ...>>.
(macrolet ((short (type &optional suid-function)
             `(defmethod print-object ((object ,type) stream)
                (print-unreadable-object (object stream :type t :identity ,(not suid-function))
                  ,@(when suid-function
                      `((format stream "~a" (ignore-errors (,suid-function object)))))))))
  (short inference inference-suid)
  (short inference-answer inference-answer-suid)
  (short proof proof-suid)
  (short strategy strategy-suid)
  (short inference-answer-justification)
  (short problem-store-janitor)
  (short problem-strategic-properties)
  (short tactic-strategic-properties)
  (short balanced-strategy-data)
  (short balancing-tactician-data)
  (short new-root-strategy-data)
  (short removal-strategy-data)
  (short transformation-strategy-data)
  (short join-ordered-link-data)
  (short removal-link-data)
  (short restriction-link-data)
  (short restriction-listening-link-data)
  (short rewrite-link-data)
  (short transformation-link-data))

;;; [Clyc] 2026-12-30, NEW. The containers likewise: a cache is circular
;;; (printing one ran out of stack) and the table of assertions by id printed
;;; as 66 MB.
(macrolet ((short (&rest types)
             `(progn
                ,@(loop for type in types
                        collect `(when (find-class ',type nil)
                                   (defmethod print-object ((object ,type) stream)
                                     (print-unreadable-object (object stream :type t :identity t))))))))
  (short cache cache-entry metered-cache id-index fort-id-index kb-object-manager
         trie avl-tree avl-tree-node btree bag backed-map file-backed-cache
         caching-state tva-cache value-table lazy-priority-queue
         task-process-pool secure-id-database))

;;; [Clyc] 2026-12-30, NEW (forms test apiill1). The server answers NIL when
;;; one of the hierarchy functions is given what is no term (a number, a
;;; string, a keyword, a list of numbers); here most signalled a type error
;;; and some gave the argument back in a list. The functions as the API calls
;;; them now answer NIL for such an argument; calls inside Clyc that the
;;; compiler bound directly are as they were.
;; [Clyc] 2026-12-30: a function wrapped below is a new function object and
;; would lose its documentation string (docs/api-reference.md lost 57 of
;; them); the strings are noted here and put back after the last wrapper.
(defvar *clyc-wrapped-function-documentation* (make-hash-table :test #'eq))

(do-symbols (name :clyc)
  (when (and (eq (symbol-package name) (find-package :clyc))
             (fboundp name)
             (not (macro-function name)))
    ;; [Clyc] 2026-12-31: and the argument counts (see CLYC-CHECK-API-ARITY)
    (when (or (gethash name *api-predefined-function-table*)
              (member name *api-symbols*))
      (clyc-note-api-arity name))
    (let ((string (documentation name 'function)))
      (when string
        (setf (gethash name *clyc-wrapped-function-documentation*) string)))))

(defun clyc-term-like? (object)
  (or (fort-p object)
      (and (consp object) (fort-p (car object)))))

(dolist (name '(all-fort-instances-in-all-mts all-genls all-genls-in-any-mt
                all-instances all-instances-in-all-mts all-quoted-instances
                all-spec-inverses all-spec-mts all-spec-predicates all-specs
                all-sufficient-defns collection-leaves))
  (when (fboundp name)
    (let ((original (symbol-function name)))
      (setf (symbol-function name)
            (lambda (&rest args)
              (and (clyc-term-like? (first args))
                   (apply original args)))))))

(dolist (name '(union-all-genls union-all-instances union-all-specs
                max-floor-cols max-floor-predicates min-ceiling-predicates))
  (when (fboundp name)
    (let ((original (symbol-function name)))
      (setf (symbol-function name)
            (lambda (&rest args)
              ;; (what is no list at all stays an error, as on the server)
              (if (and (consp (first args))
                       (ignore-errors (notevery #'clyc-term-like? (first args))))
                  nil
                  (apply original args)))))))

;; no name names nothing
(dolist (name '(find-constant find-constant-by-name kb-lookup-constant-by-name
                constant-complete-exact))
  (when (fboundp name)
    (let ((original (symbol-function name)))
      (setf (symbol-function name)
            (lambda (&rest args)
              ;; (NIL only: a number or a keyword stays an error, as on the server)
              (and (first args)
                   (apply original args)))))))

;; what is no stored function term is its own formula, as on the server
(when (fboundp 'nart-el-formula)
  (let ((original (symbol-function 'nart-el-formula)))
    (setf (symbol-function 'nart-el-formula)
          (lambda (&rest args)
            (if (nart-p (first args))
                (apply original args)
                (first args))))))

;; [Clyc] 2026-12-30 (forms test apiill2): the GT- functions answer NIL when
;; what is given as the predicate is no term, as on the server.
;; (gt-max-inferiors nil #$Dog) did not come back.
(eval-when (:compile-toplevel :load-toplevel :execute)
  (require :sb-introspect))

(do-symbols (name :clyc)
  (when (and (eq (symbol-package name) (find-package :clyc))
             (> (length (symbol-name name)) 3)
             (string= "GT-" (symbol-name name) :end2 3)
             (fboundp name)
             (not (macro-function name))
             (or (gethash name *api-predefined-function-table*)
                 (member name *api-symbols*))
             (member (first (ignore-errors (sb-introspect:function-lambda-list name)))
                     '(predicate pred)))
    (let ((original (symbol-function name)))
      (setf (symbol-function name)
            (lambda (&rest args)
              (and (fort-p (first args))
                   (apply original args)))))))

;; [Clyc] 2026-12-30 (apiill2): NIL likewise from the tests and explanations
;; over two collections or predicates when one is no term, and from the
;; instance tests when the collection is none. (GENL?, SPEC?, ISA?,
;; QUOTED-ISA?, GENL-PREDICATE? and ANY-SPEC?, which everything inside Clyc
;; calls, answer NIL by a test of their own and are not wrapped.)
(dolist (name '(spec-predicate? spec-inverse? collections-coextensional?
                tacit-coextensional? hierarchical-collections? why-genl?
                lighter-col shallower-col))
  (when (fboundp name)
    (let ((original (symbol-function name)))
      (setf (symbol-function name)
            (lambda (&rest args)
              (and (clyc-term-like? (first args))
                   (clyc-term-like? (second args))
                   (apply original args)))))))

(dolist (name '(isa-in-any-mt? quoted-isa-in-any-mt? why-isa?))
  (when (fboundp name)
    (let ((original (symbol-function name)))
      (setf (symbol-function name)
            (lambda (&rest args)
              (and (clyc-term-like? (second args))
                   (apply original args)))))))


;; the documentation strings of the wrapped functions, see above
(maphash (lambda (name string)
           (unless (equal string (documentation name 'function))
             (setf (documentation name 'function) string)))
         *clyc-wrapped-function-documentation*)
(clrhash *clyc-wrapped-function-documentation*)

;;; [Clyc] RECONSTRUCTED 2026-12-30: SDC and ALL-SDC (sdc.lisp has them
;;; without bodies). The server has SDC and not ALL-SDC by name; its
;;; (sdc #$Planet) is 27 collections and (sdc #$Dog) 177, which these give
;;; (forms test notspecs). SBHL-ALL-IMPLIED-DISJOINS calls ALL-SDC.
(defun sdc (col &optional mt)
  "[Cyc] The maximal collections that are sibling-disjoint with COL: the
instances of a sibling-disjoint collection type that a genl of COL is an
instance of, as far as SDC? holds of them."
  (when (and (fort-p col) (collection? col))
    (let* ((*sdc-all-isa-cache* (make-hash-table :test #'eq))
           (c1-genls (sdc-genls-including-self col mt nil))
           (seen (make-hash-table :test #'eq))
           (types-done (make-hash-table :test #'eq))
           (accepted nil))
      (dolist (genl c1-genls) (setf (gethash genl seen) t))
      ;; the most general genls first: their siblings are the widest, and
      ;; what lies under an accepted sibling is not maximal and need not be
      ;; tried (for #$Dog 983 pair tests where there are thousands of
      ;; instances)
      (dolist (g1 (mapcar #'cdr
                          (sort (mapcar (lambda (genl)
                                          (cons (length (all-genls genl mt)) genl))
                                        c1-genls)
                                #'< :key #'car)))
        (dolist (type (sdc-all-isa g1 mt nil))
          (unless (gethash type types-done)
            (setf (gethash type types-done) t)
            (when (isa? type #$SiblingDisjointCollectionType mt)
              (dolist (g2 (all-instances type mt))
                (unless (gethash g2 seen)
                  (setf (gethash g2 seen) t)
                  (when (and (fort-p g2) (sdc? col g2 mt))
                    (push g2 accepted)
                    (dolist (spec (all-specs g2 mt))
                      (setf (gethash spec seen) t)))))))))
      ;; the maximal ones. First drop each that has another accepted one
      ;; properly above it (one walk upward each); MAXIMAL-COLLECTIONS, which
      ;; compares every pair, then has little left (it took nine tenths of
      ;; the time when given all 866 for #$Dog).
      (let ((accepted? (make-hash-table :test #'eq))
            (kept nil))
        (dolist (sibling accepted) (setf (gethash sibling accepted?) t))
        (dolist (sibling accepted)
          (unless (some (lambda (genl)
                          (and (not (eq genl sibling))
                               (gethash genl accepted?)
                               (not (genl? genl sibling mt))))
                        (all-genls sibling mt))
            (push sibling kept)))
        (with-optional-mt-relevance (mt)
          (maximal-collections kept))))))

(defun all-sdc (col &optional mt)
  "[Cyc] Every collection that is sibling-disjoint with COL: the maximal ones
and all their specs."
  (let ((table (make-hash-table :test #'eq))
        (result nil))
    (dolist (sibling (sdc col mt))
      (dolist (spec (cons sibling (all-specs sibling mt)))
        (unless (gethash spec table)
          (setf (gethash spec table) t)
          (push spec result))))
    (nreverse result)))

;; [Clyc] ASSUMPTION: MAX-SDC (no body in sdc.lisp, not on the server by
;; name) is what SDC gives, the maximal ones; SBHL-MAX-SIBLING-DISJOINT-NODES
;; calls it.
(defun max-sdc (col &optional mt)
  "[Cyc] The maximal collections that are sibling-disjoint with COL."
  (sdc col mt))

;;; [Clyc] RECONSTRUCTED 2026-12-30 (forms test fiapi): SAFE-FI, which fi.lisp
;;; has without a body. On the server the FI functions called by name
;;; (FI-FIND, FI-ASK...) only queue their work for the agenda and answer
;;; :QUEUED; SAFE-FI with the operation as a keyword does it at once, and is
;;; the one way to see what an FI operation answers there. Here it calls the
;;; FI-...-INT function of the operation. The operations that evaluate a form
;;; are not offered.
(defun safe-fi (op &rest args)
  "[Cyc] Perform the FI operation OP (a keyword: :find, :ask, :assert...) on ARGS now."
  (let* ((offered? (and (keywordp op) (not (member op '(:eval :local-eval)))))
         (int-function (and offered? (find-symbol (format nil "FI-~a-INT" (symbol-name op)) :clyc)))
         ;; (an operation whose -INT function the release lacks is done by
         ;; the function of its name, which works at once here)
         (function (cond ((and int-function (fboundp int-function)) int-function)
                         (offered? (let ((plain (find-symbol (format nil "FI-~a" (symbol-name op)) :clyc)))
                                     (and plain (fboundp plain) plain))))))
    (unless function
      (error "~s is not an FI operation." op))
    (apply function args)))

;;; [Clyc] 2026-12-30 (forms test hlmod): the OpenCyc 4.0 server's
;;; KB-CREATE-ASSERTION takes seven arguments and its KB-CREATE-DEDUCTION four
;;; (asked of the server: with fewer it signals "Cannot make an arity 2
;;; function ... {req=7}"); the LarKC release of 2009 has two and three. The
;;; ported functions are kept for the port's own callers, and the further
;;; arguments are taken as optional ones with the meaning the server showed:
;;; variable names, direction, truth, strength, and an asserted argument to
;;; hang on the new assertion.
;; (SYMBOL-FUNCTION, not #': SBCL puts the name back in place of the variable,
;; and the new function would call itself)
(let ((port-function (symbol-function 'kb-create-assertion)))
  (defun kb-create-assertion (cnf mt &optional variable-names direction truth strength asserted-argument)
    "[Cyc] Create a new assertion with CNF in MT."
    (let ((assertion (funcall port-function cnf mt)))
      (when (assertion-p assertion)
        (when truth
          (reset-assertion-tv assertion (tv-from-truth-strength truth (or strength :default))))
        (when direction
          (kb-set-assertion-direction assertion direction))
        (when variable-names
          (kb-set-assertion-variable-names assertion variable-names))
        (when (asserted-argument-p asserted-argument)
          (add-new-assertion-argument assertion asserted-argument)))
      assertion)))

;; (SYMBOL-FUNCTION, not #': SBCL puts the name back in place of the variable,
;; and the new function would call itself)
(let ((port-function (symbol-function 'kb-create-deduction)))
  (defun kb-create-deduction (assertion supports truth &optional strength)
    "[Cyc] Create a new deduction consisting of SUPPORTS for ASSERTION.
TRUTH is the truth value of the deduction.
Hook up the indexing for the new deduction."
    (let ((deduction (funcall port-function assertion supports truth)))
      (when (and (deduction-p deduction) strength (not (eq strength :default)))
        (kb-set-deduction-strength deduction strength))
      deduction)))

;;; [Clyc] RECONSTRUCTED 2026-12-30 (forms test apinew1): three of the 56 API
;;; names that the OpenCyc 4.0 server has and Clyc did not define (found by
;;; asking the server FBOUNDP of every name the API reference marks "not
;;; defined"; their argument counts by calling each with five arguments, which
;;; makes the server name them).
(defun cyc-researchcyc-feature ()
  "[Cyc] Whether this is a ResearchCyc image: it is not."
  nil)

(defun fi-denotation-int (string)
  ;; On the server (safe-fi :denotation STRING) is what (denots-of-string
  ;; STRING) gives, for all 18 strings tried, and what is no string leaves
  ;; the error (:ARG-ERROR "Expected a string, got ~S" OBJECT).
  (reset-fi-error-state)
  (cond ((stringp string) (values (denots-of-string string)))
        (t (signal-fi-error (list :arg-error "Expected a string, got ~S" string))
           nil)))

(defun fi-denotation (string)
  "[Cyc] The terms STRING denotes."
  (fi-denotation-int string))

(defun inference-answer-minimal-abduction-count (inference-answer)
  "[Cyc] The fewest abduced supports among the justifications of INFERENCE-ANSWER."
  ;; ASSUMPTION: an abduced support is an HL support of the module
  ;; :ABDUCTION. The server gives 0 for an answer with none.
  (let ((best nil))
    (dolist (justification (inference-answer-justifications inference-answer))
      (let ((n (count-if (lambda (support)
                           (and (hl-support-p support)
                                (eq (hl-support-module support) :abduction)))
                         (inference-answer-justification-supports justification))))
        (when (or (null best) (< n best))
          (setf best n))))
    (or best 0)))

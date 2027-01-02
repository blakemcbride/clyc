;;; -*- Mode: LISP; Package: CLYC -*-
;;;
;;; [Clyc] NEW. More functions the OpenCyc 4.0 server defines whose bodies
;;; were not in the LarKC release, written from their names and the server's
;;; answers (tools/tests/gap15-forms.txt, gap16-forms.txt; 2026-12-31).

(in-package :clyc)

;;; How general a term is

;; [Clyc] Declared with no body in cardinality-estimates.lisp (one argument).
;; RECONSTRUCTED from the table the KB dump holds for it
;; (*GENERALITY-ESTIMATE-TABLE*, 132,814 terms): every stored figure is the
;; term's instances and specs together, times *GENERALITY-ESTIMATE-SCALE-FACTOR*,
;; divided by the number of its generalizations and cut to an integer. It is
;; worked out anew here, so that a term made or changed since the dump has
;; its figure too (the server ranks a new collection with one spec above a
;; new one with none).
(defun generality-estimate (term)
  "[Clyc] How general TERM is: 0 for anything that is no FORT."
  (if (fort-p term)
      (let ((uses (+ (instance-cardinality term) (spec-cardinality term))))
        (if (zerop uses)
            0
            (values (floor (* uses *generality-estimate-scale-factor*)
                           (max 1 (genl-cardinality term))))))
      0))

;;; The term filters of the graph browser ("Blue"): each takes a list of
;;; terms and a microtheory and gives back the terms it keeps.

(defun clyc-most-general-terms (terms n)
  "The N most general of TERMS, the most general first; terms that are equally general keep their order."
  (check-type terms list)
  (let ((sorted (stable-sort (copy-list terms) #'> :key #'generality-estimate)))
    (if (> (length sorted) n) (subseq sorted 0 n) sorted)))

(defun bff-most-general-5 (terms mt)
  "[Clyc] The five most general of TERMS, the most general first."
  (declare (ignore mt))
  (clyc-most-general-terms terms 5))

(defun bff-most-general-10 (terms mt)
  "[Clyc] The ten most general of TERMS, the most general first."
  (declare (ignore mt))
  (clyc-most-general-terms terms 10))

(defun bff-most-general-20 (terms mt)
  "[Clyc] The twenty most general of TERMS, the most general first."
  (declare (ignore mt))
  (clyc-most-general-terms terms 20))

(defun clyc-terms-not-instances-of (terms collection)
  "TERMS without the instances of COLLECTION (in any microtheory), in reverse order as the server gives them."
  (check-type terms list)
  (let ((kept nil))
    (dolist (term terms)
      (unless (and collection (fort-p term)
                   (ignore-errors (isa-in-any-mt? term collection)))
        (push term kept)))
    kept))

(defun bff-arbitrary-unions (terms mt)
  "[Clyc] TERMS without the collections that are an #$ArbitraryUnion (the
microtheory makes no difference on the server), last first."
  (declare (ignore mt))
  (clyc-terms-not-instances-of terms #$ArbitraryUnion))

(defun bff-cyc-kb-subset-collections (terms mt)
  "[Clyc] TERMS without the instances of CycKBSubsetCollection, last first.
The OpenCyc KB has no such constant, so there every term is kept."
  (declare (ignore mt))
  (clyc-terms-not-instances-of terms (find-constant "CycKBSubsetCollection")))

;;; Regular expressions

;; The server answers with "Native Java Regular Expressions". Each match is
;; looked for in what is left of the string after the one before, so an
;; anchor at the start matches again: "^a" in "aaa" gives three. A pattern
;; that matches the empty string ends the search here (the server gives NIL
;; for "" and does not come back for "a*").
(defun find-all-matches-for-regular-expression (pattern string)
  "[Clyc] The substrings of STRING that the regular expression PATTERN matches, in order."
  (check-type pattern string)
  (check-type string string)
  (unless (clyc-regex-parse pattern)
    (error "~a" (or (clyc-regex-syntax-error-text pattern)
                    (format nil "~s is not a regular expression that is understood here." pattern))))
  (let ((matches nil) (rest string))
    (loop
      (multiple-value-bind (start end) (clyc-regex-search pattern rest)
        (when (or (null start) (= start end))
          (return (nreverse matches)))
        (push (subseq rest start end) matches)
        (setf rest (subseq rest end))))))

;;; Functions the OpenCyc Java client library sends that the OpenCyc 4.0
;;; server does not define either (CycAccess.java, CycConnection.java,
;;; CycFormulaSentence.java, InferenceIdentifier.java of its source; the
;;; library was written for full Cyc). Each is written from the request the
;;; client makes and what its documentation says it expects back.
;;; TERMINATE-ACTIVE-TASK-PROCESS, the client's cancel and abort, is in
;;; task-processor.lisp.

;; CycAccess.getArg3Isas, getArg4Isas: beside ARG1-ISA and ARG2-ISA.
(defun arg3-isa (relation &optional mt)
  (argn-isa relation 3 mt))

(defun arg4-isa (relation &optional mt)
  (argn-isa relation 4 mt))

(defun arg5-isa (relation &optional mt)
  (argn-isa relation 5 mt))

(defun arg6-isa (relation &optional mt)
  (argn-isa relation 6 mt))

;; InferenceIdentifier.close. Declared with no body in
;; inference-datastructures-inference.lisp (one argument).
(defun destroy-inference-and-problem-store (inference)
  "[Clyc] Destroy INFERENCE and the problem store it was worked in."
  (when (valid-inference-p inference)
    (let ((store (inference-problem-store inference)))
      (destroy-inference inference)
      (when (valid-problem-store-p store)
        (destroy-problem-store store))))
  nil)

;; CycAccess.getBackchainRules and getForwardChainRules keep the rules whose
;; consequent "could unify" with a formula the client gives.
(defun unify-el-possible (formula1 formula2)
  "[Clyc] Whether the EL formulas FORMULA1 and FORMULA2 could be made equal by
giving their variables values: a variable goes with anything, lists go
together when they are as long as each other and their items go together."
  (cond ((or (el-var? formula1) (el-var? formula2)) t)
        ((and (consp formula1) (consp formula2))
         (and (unify-el-possible (car formula1) (car formula2))
              (unify-el-possible (cdr formula1) (cdr formula2))))
        ((or (consp formula1) (consp formula2)) nil)
        (t (and (equal formula1 formula2) t))))

;; CycFormulaSentence.hasWffConstraintViolations: "A false return value does
;; not mean that this meets all the constraints, but it means that it is not
;; inconsistent with them."
(defun el-lenient-wff-assertible? (sentence &optional mt)
  "[Clyc] Whether SENTENCE breaks no constraint on what may be asserted in MT, by the lenient check."
  (let ((*wff-mode* :lenient))
    (el-wff-assertible? sentence mt)))

;; CycFormulaSentence.getCanonicalElSentence: "If two different sentences
;; yield the same sentence after calling this method (with canonicalizeVars
;; set to True), then those two sentences are equal at the EL." Declared with
;; no body in czer-utilities.lisp (two arguments; the client sends a third).
(defun canonicalize-el-sentence (sentence mt &optional canonicalize-vars?)
  "[Clyc] SENTENCE as the canonicalizer makes it, written as an EL sentence
again: its clauses in canonical order, each as a formula, joined by #$and
when there are several. With CANONICALIZE-VARS? the variables have the
canonicalizer's names in place of their own."
  (let ((clauses (canonicalize-cycl sentence mt)))
    (if (null clauses)
        sentence
        (let ((formulas
                (mapcar (lambda (clause)
                          (destructuring-bind (cnf &optional blist) clause
                            (let ((formula (cnf-formula cnf)))
                              (sublis (mapcar (lambda (pair)
                                                (cons (cdr pair)
                                                      (if canonicalize-vars?
                                                          (default-el-var-for-hl-var (cdr pair))
                                                          (car pair))))
                                              blist)
                                      formula))))
                        clauses)))
          (if (rest formulas)
              (cons #$and formulas)
              (first formulas))))))

;; CycFormulaSentence.getEqualsFoldedSentence. ASSUMPTION: nothing but the
;; name and the result's type (a sentence) is known. Taken to mean what
;; "folding" an equality means: in a conjunction, a conjunct
;; (#$equals ?VAR TERM) or (#$equals TERM ?VAR), TERM without ?VAR, is taken
;; out and TERM is written for ?VAR in the others.
(defun fold-equals (sentence)
  "[Clyc] SENTENCE with the equalities of its conjunctions that give a variable a value folded in."
  (labels ((mentions? (variable tree)
             (or (eq variable tree)
                 (and (consp tree)
                      (or (mentions? variable (car tree)) (mentions? variable (cdr tree))))))
           (binding (conjunct)
             ;; (VARIABLE . TERM) when CONJUNCT is such an equality
             (and (consp conjunct) (eq (first conjunct) #$equals) (= 3 (length conjunct))
                  (let ((a (second conjunct)) (b (third conjunct)))
                    (cond ((and (el-var? a) (not (mentions? a b))) (cons a b))
                          ((and (el-var? b) (not (mentions? b a))) (cons b a))))))
           (fold (form)
             (cond ((not (consp form)) form)
                   ((eq (first form) #$and)
                    (let ((conjuncts (mapcar #'fold (rest form))))
                      (loop
                        (let* ((found (find-if #'binding conjuncts))
                               (pair (and found (binding found))))
                          ;; the last conjunct is not folded away
                          (when (or (null pair) (null (rest conjuncts)))
                            (return))
                          (setf conjuncts
                                (subst (cdr pair) (car pair) (remove found conjuncts :count 1)))))
                      (if (rest conjuncts)
                          (cons #$and conjuncts)
                          (first conjuncts))))
                   (t (cons (first form) (mapcar #'fold (rest form)))))))
    (fold sentence)))

;; CycAccess.assertSentence with a creation template binds
;; *FORWARD-INFERENCE-ALLOWED-RULES* to this. Declared with no body in
;; inference/harness/forward.lisp (one argument). The KB:
;; (#$creationTemplateAllowableRules TEMPLATE RULE) and
;; (#$creationTemplateAllowsAllRulesFromMt TEMPLATE MT).
(defun creation-template-allowable-rules (template)
  "[Clyc] The rules forward inference may use while a term is made from TEMPLATE."
  (let ((rules nil))
    (dolist (rule (ignore-errors
                   (with-all-mts (pred-values template #$creationTemplateAllowableRules 1 2))))
      (when (assertion-p rule) (pushnew rule rules)))
    (dolist (mt (ignore-errors
                 (with-all-mts (pred-values template #$creationTemplateAllowsAllRulesFromMt 1 2))))
      (dolist (assertion (ignore-errors (gather-mt-index mt)))
        (when (and (assertion-p assertion) (rule-assertion? assertion))
          (pushnew assertion rules))))
    (nreverse rules)))

(toplevel
  (dolist (name '(arg3-isa arg4-isa arg5-isa arg6-isa destroy-inference-and-problem-store
                  unify-el-possible el-lenient-wff-assertible? canonicalize-el-sentence
                  fold-equals creation-template-allowable-rules terminate-active-task-process
                  bff-most-general-5 bff-most-general-10 bff-most-general-20
                  bff-arbitrary-unions bff-cyc-kb-subset-collections
                  find-all-matches-for-regular-expression))
    (register-api-predefined-function name)))

;; CycAccess.getGafsForNaut:
;;   (do-gaf-arg-index-naut (assertion NAUT) ...)
;; The facts that mention a function term are filed under its stored term;
;; one that has no stored term is mentioned by none.
(defmacro do-gaf-arg-index-naut ((var naut &rest keys) &body body)
  "[Clyc] Do BODY with VAR each fact that has the function term NAUT as an argument."
  (let ((nart (gensym "NART")) (term (gensym "TERM")))
    `(let* ((,term ,naut)
            (,nart (cond ((nart-p ,term) ,term)
                         ((consp ,term) (ignore-errors (find-nart ,term))))))
       (when ,nart
         (do-gaf-arg-index (,var ,nart ,@keys)
           ,@body)))))

(toplevel
  (register-api-predefined-macro 'do-gaf-arg-index-naut))

;;; [Clyc] NEW 2026-12-31: two more functions of the server, written from
;;; its answers (forms test gap16).

;; Declared with no body in canon-tl.lisp. The server gives the second item
;; of a list or of a stored function term, whatever it is, and NIL for
;; anything else.
(defun tl-function-term-to-el (object)
  (cond ((nart-p object) (second (nart-hl-formula object)))
        ((consp object) (second object))
        (t nil)))

;; Declared with no body in at-utilities.lisp (one required argument, three
;; optional). From the server's answers: NIL for what is no closed,
;; well-formed function term; otherwise the most general microtheories, of
;; those MT sees, in which the arguments meet the function's #$argIsa and
;; #$argGenl constraints, and MT itself when it sees none (so a term whose
;; argument has its type only in a data microtheory gives
;; (#$UniversalVocabularyMt) with no MT given, as on the server).
(defun max-floor-mts-of-nat (nat &optional mt arg2 arg3)
  "[Clyc] The most general microtheories visible from MT (default #$UniversalVocabularyMt) in which the function term NAT is well formed."
  (declare (ignore arg2 arg3))
  (let* ((formula (if (nart-p nat) (nart-hl-formula nat) nat))
         (mt (or mt #$UniversalVocabularyMt))
         (functor (and (consp formula) (car formula)))
         (floors nil))
    (labels ((open? (tree)
               (or (el-var? tree)
                   (and (consp tree) (or (open? (car tree)) (open? (cdr tree))))))
             (note (mts)
               (dolist (floor mts)
                 (when (ignore-errors (genl-mt? mt floor))
                   (pushnew floor floors :test #'equal)))))
      (unless (and functor (fort-p functor) (not (open? formula))
                   (eq (clyc-el-operator-kind formula) :term)
                   (or (ignore-errors (el-wft? formula mt))
                       (ignore-errors (el-wft? formula #$EverythingPSC))))
        (return-from max-floor-mts-of-nat nil))
      (loop for arg in (cdr formula)
            for n from 1
            when (fort-p arg)
              do (dolist (collection (with-all-mts (argn-isa functor n)))
                   (unless (with-all-mts (isa? arg collection))
                     (return-from max-floor-mts-of-nat nil))
                   (note (max-floor-mts-of-isa-paths arg collection)))
                 (dolist (collection (with-all-mts (argn-genl functor n)))
                   (unless (with-all-mts (genl? arg collection))
                     (return-from max-floor-mts-of-nat nil))
                   (note (max-floor-mts-of-genls-paths arg collection))))
      ;; every constraint has to hold: a microtheory with a more special
      ;; one beside it is left out
      (setf floors
            (remove-if (lambda (floor)
                         (some (lambda (other)
                                 (and (not (equal other floor))
                                      (ignore-errors (genl-mt? other floor))
                                      (not (ignore-errors (genl-mt? floor other)))))
                               floors))
                       floors))
      (when (and (member #$BaseKB floors) (member #$UniversalVocabularyMt floors))
        (setf floors (remove #$BaseKB floors)))
      (or (nreverse floors) (list mt)))))

;;; [Clyc] NEW 2026-12-31: FI-HYPOTHESIZE and FI-PROVE, declared with no
;;; body in fi.lisp. At the server's own prompt they only queue the request
;;; (:QUEUED); what they do was learned through its API port
;;; (tools/tests/apiport-test.sh fiprove, notes/kb-editing.md).

(defun clyc-hypothesis-open? (tree)
  (or (el-var? tree)
      (and (consp tree)
           (or (clyc-hypothesis-open? (car tree)) (clyc-hypothesis-open? (cdr tree))))))

(defun clyc-hypothesis-type-name (collection)
  "The name of COLLECTION as part of a constant's name: a function term gives the names in it run together."
  (cond ((constant-p collection) (constant-name collection))
        ((nart-p collection) (clyc-hypothesis-type-name (nart-hl-formula collection)))
        ((consp collection)
         (apply #'concatenate 'string (mapcar #'clyc-hypothesis-type-name collection)))
        (t "")))

(defun clyc-hypothesis-variable-types (variable literals mt)
  "The collections the positive LITERALS lay on VARIABLE: the second argument
of an #$isa literal about it, and the #$argIsa of each place it fills."
  (let ((types nil))
    (dolist (literal literals)
      (when (and (consp literal) (fort-p (car literal)))
        (when (and (eq (car literal) #$isa) (= 3 (length literal))
                   (eq (second literal) variable)
                   (not (clyc-hypothesis-open? (third literal))))
          (pushnew (third literal) types :test #'equal))
        (loop for arg in (cdr literal)
              for n from 1
              when (eq arg variable)
                do (dolist (collection (ignore-errors (argn-isa (car literal) n mt)))
                     (pushnew collection types :test #'equal)))))
    (nreverse types)))

(defun clyc-hypothesis-new-constant (prefix type-name)
  "A new constant PREFIX-TYPE-NAME-N, N a number that makes the name new."
  (let ((n (constant-count)))
    (loop
      (let ((name (format nil "~a-~a-~d" prefix type-name n)))
        (unless (find-constant name)
          (return (cyc-create-new-ephemeral name))))
      (incf n))))

(defun fi-hypothesize (formula mt &optional (name-prefix "HYP") term-ids)
  "[Clyc] Suppose FORMULA in MT: for each variable of its facts (a literal
standing alone, not one of a rule) a new constant is made, named
NAME-PREFIX-TYPE-N after the narrowest collection the formula lays on the
variable (Term when it lays none), and the formula is asserted of those
constants. The bindings of variable to constant are returned, ((T . T))
when there was no variable to bind, NIL when the formula cannot be
supposed (ill formed, or the terms could not be of their types)."
  (declare (ignore term-ids))
  (unless (stringp name-prefix)
    (error "Expected a string, got ~s" name-prefix))
  (let* ((clauses (ignore-errors (canonicalize-cycl formula mt)))
         (variables nil)
         (literals nil)
         (bindings nil)
         (created nil))
    (when (null clauses)
      (return-from fi-hypothesize nil))
    ;; the variables of the facts, in the canonicalizer's order
    (dolist (clause clauses)
      (destructuring-bind (cnf &optional blist &rest more) clause
        (declare (ignore more))
        ;; (the canonicalizer writes a function term with a variable in it
        ;; as one more negative literal, #$termOfUnit: that makes no rule)
        (when (and (consp cnf)
                   (= 1 (+ (count-if-not (lambda (literal)
                                           (and (consp literal) (eq (car literal) #$termOfUnit)))
                                         (first cnf))
                           (length (second cnf)))))
          (let ((back (mapcar (lambda (pair) (cons (cdr pair) (car pair))) blist)))
            (dolist (literal (second cnf))
              (push (sublis back literal) literals))
            (dolist (pair blist)
              (when (el-var? (car pair))
                (pushnew (car pair) variables)))))))
    ;; (only the formula's own: the canonicalizer adds one for each
    ;; function term with a variable in it)
    (labels ((mentioned? (variable tree)
               (or (eq variable tree)
                   (and (consp tree)
                        (or (mentioned? variable (car tree))
                            (mentioned? variable (cdr tree)))))))
      (setf variables (remove-if-not (lambda (variable) (mentioned? variable formula))
                                     (nreverse variables))))
    (when (null variables)
      (return-from fi-hypothesize
        (and (ignore-errors (cyc-assert formula mt)) (list (cons t t)))))
    (flet ((give-up ()
             (dolist (term created)
               (ignore-errors (cyc-kill term)))
             (return-from fi-hypothesize nil)))
      (dolist (variable variables)
        (let* ((types (clyc-hypothesis-variable-types variable literals mt))
               (narrowest (or (ignore-errors
                               (let ((*mt* mt)) (min-cols (remove-if-not #'fort-p types) mt)))
                              types))
               (type (first narrowest))
               (term (clyc-hypothesis-new-constant
                      name-prefix
                      (if type (clyc-hypothesis-type-name type) "Term"))))
          (unless term (give-up))
          (push term created)
          (push (cons variable term) bindings)
          (ignore-errors (cyc-assert (list #$ephemeralTerm term) #$UniversalVocabularyMt))
          (ignore-errors (cyc-assert (list #$definingMt term mt) #$BaseKB))
          (dolist (fact (list (list #$hypotheticalTerm term)
                              (list #$highlyRelevantTerm term)
                              (list #$quotedIsa term #$IndeterminateTerm)))
            (ignore-errors (cyc-assert fact mt)))
          (dolist (collection narrowest)
            (unless (ignore-errors (cyc-assert (list #$isa term collection) mt))
              (give-up)))
          ;; the server's term is an #$Individual in #$UniversalVocabularyMt
          ;; as well. ASSUMPTION: so for every term that is made no
          ;; collection.
          (unless (ignore-errors (with-all-mts (isa? term #$Collection)))
            (ignore-errors
             (cyc-assert (list #$isa term #$Individual) #$UniversalVocabularyMt)))))
      (setf bindings (nreverse bindings))
      (unless (ignore-errors (cyc-assert (sublis bindings formula) mt))
        (give-up))
      bindings)))

(defun clyc-new-hypothetical-context (mt)
  "A new microtheory below MT to suppose things in."
  (let ((context (clyc-hypothesis-new-constant "Hypothesis" "HypotheticalContext")))
    (when context
      (and (ignore-errors (cyc-assert (list #$isa context #$HypotheticalContext)
                                      #$UniversalVocabularyMt))
           (ignore-errors (cyc-assert (list #$genlMt context mt) #$UniversalVocabularyMt))
           (progn (ignore-errors (cyc-assert (list #$highlyRelevantMt context) context))
                  context)))))

(defun fi-prove (formula mt &optional backchain number time depth)
  "[Clyc] Try to prove FORMULA in MT. For (#$implies A B) the antecedent A is
supposed in a new hypothetical context below MT (FI-HYPOTHESIZE) and B is
asked there of the supposed terms; the answer is that query's: (NIL) when
B follows and has no variable left, a list of bindings, or NIL. An
antecedent that cannot be supposed proves the implication: (NIL). Anything
else is asked as it stands. The context and its terms are left in the KB,
as on the server."
  (if (and (consp formula) (eq (car formula) #$implies) (= 3 (length formula)))
      (let* ((context (clyc-new-hypothetical-context mt))
             (bindings (and context (fi-hypothesize (second formula) context))))
        (cond ((null context) nil)
              ((null bindings) (list nil))
              (t (fi-ask (sublis (remove t bindings :key #'car) (third formula))
                         context backchain number time depth))))
      (fi-ask formula mt backchain number time depth)))

;; [Clyc] 2026-12-31 (apiport test misc1port). All the names the server
;; accepts and Clyc lacked were called there with no argument and, the 136
;; of one argument that are not page handlers, with a constant, a string, a
;; sentence and a number. Nearly all are hollow in OpenCyc (NIL, or an error
;; from inside). The few below answer; each is written from those answers.

(defun determine-denotation-preds (mode)
  "[Clyc] The predicates that relate a word to what it denotes: with
:RELATED also #$denotationRelatedTo."
  (if (eq mode :related)
      (list #$denotationRelatedTo #$denotation)
      (list #$denotation)))

(defun lexical-context-p (object)
  "[Clyc] T when OBJECT can be a microtheory of the lexicon: a FORT or a
microtheory expression."
  (and (or (fort-p object)
           (and (consp object)
                (member (car object) (list #$MtSpace #$MtTimeDimFn #$MtTimeWithGranularityDimFn
                                           #$MtUnionFn))))
       t))

(defun plural-noun-to-sg (string)
  "[Clyc] STRING without its plural ending, by the letters alone (the server
does the same: \"wolves\" gives \"wolve\", \"geese\" stays)."
  (unless (typep string 'sequence)
    (error "~s is not of type: SEQUENCE." string))
  (let* ((string (coerce string 'string))
         (n (length string)))
    (flet ((ends (suffix)
             (let ((m (length suffix)))
               (and (>= n m) (string-equal suffix string :start2 (- n m))))))
      (cond ((ends "ies") (concatenate 'string (subseq string 0 (- n 3)) "y"))
            ((ends "ss") string)
            ((or (ends "ses") (ends "xes") (ends "zes") (ends "ches") (ends "shes"))
             (subseq string 0 (- n 2)))
            ((ends "s") (subseq string 0 (- n 1)))
            (t string)))))

(defun el-contraction (object)
  "[Clyc] ASSUMPTION: the server gave back every sentence it was asked
(conjunctions of one, doubled negations, nested quantifiers) unchanged."
  object)

(defun resolve-new-constants (object)
  "[Clyc] ASSUMPTION: the server gave back everything it was given unchanged."
  object)

(defun expand-join-left (list)
  "[Clyc] From (OP A B C ...): (#$or A (#$and A B) (#$and A B C) ...)."
  (when (and (consp list) (consp (cdr list)))
    (let ((terms (cdr list)) (result nil) (sofar nil))
      (dolist (term terms)
        (setf sofar (append sofar (list term)))
        (push (if (cdr sofar) (cons #$and sofar) term) result))
      (cons #$or (nreverse result)))))

(toplevel
  (dolist (name '(fi-hypothesize fi-prove max-floor-mts-of-nat tl-function-term-to-el
                  determine-denotation-preds lexical-context-p plural-noun-to-sg
                  el-contraction resolve-new-constants expand-join-left))
    (register-api-predefined-function name)))

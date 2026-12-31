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
    (error "~s is not a regular expression that is understood here." pattern))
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

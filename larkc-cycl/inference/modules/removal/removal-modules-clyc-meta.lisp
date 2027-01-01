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

(in-package :clyc)

;;; [Clyc] Removal modules for predicates about terms, formulas and assertions
;;; themselves. NEW: the LarKC release left out the files that held them
;;; (removal-modules-formula-arg-n, -constant-name, -bookkeeping,
;;; -member-of-list, -admitted-formula, -consistent, -asserted-arg1-binary-preds,
;;; -term-external-id-string, -term-chosen, -asserted-more-specifically,
;;; -kb-sentence, -nearest-isa, -concatenate-strings, -negationinverse,
;;; -subset-of and others). What each predicate answers was found by asking the
;;; OpenCyc 4.0 server; tools/tests/answers-test.sh modules compares the two.

;; [Clyc] The support the server gives for an answer of a computed predicate:
;; its module, microtheory and strength, and a rule beside it for two of
;; them (forms tests sampsup and sampsup3, where each was read off). A
;; predicate not listed has an :opaque support in the microtheory asked in.
(defun clyc-tuple-support-shape (predicate)
  "A list (MODULE MT TV RULE MT TV) for PREDICATE, or NIL."
  (cond ((member predicate (list #$constantName #$constantGUID #$constantID))
         (list :opaque #$BaseKB :true-mon))
        ((eq predicate #$argN)
         (list :opaque #$BaseKB :true-mon
               '(#$argN (#$FormulaArgFn ?N ?FORMULA) ?N ?FORMULA) nil :true-def))
        ((eq predicate #$operatorFormulas)
         (list :opaque #$BaseKB :true-mon
               '(#$implies (#$equals ?FORMULA (?RELATION . ??ARGS))
                 (#$operatorFormulas ?RELATION ?FORMULA))
               #$BaseKB :true-mon))
        ((eq predicate #$termExternalIDString) (list :opaque #$UniversalVocabularyMt :true-mon))
        ((eq predicate #$subsetOf) (list :subsetof #$BaseKB :true-mon))
        ((eq predicate #$formulaArity) (list :code #$BaseKB :true-mon))
        ((eq predicate #$termChosen) (list :code #$UniversalVocabularyMt :true-mon))
        ((eq predicate #$admittedSentence) (list :admit nil :true-def))
        ((eq predicate #$consistent) (list :consistent nil :true-def))
        ((eq predicate #$quotedIsa) (list :isa nil :true-def))
        ((eq predicate #$duration) (list :time #$UniversalVocabularyMt :true-def))
        (t nil)))

(defun removal-add-tuples (asent tuples &optional (support-module :opaque))
  "Add one answer for each of TUPLES, lists of arguments, that unifies with the
arguments of ASENT."
  (let ((args (formula-args asent))
        (shape (cond ((eq support-module :opaque)
                      (clyc-tuple-support-shape (formula-arg0 asent)))
                     ;; a bookkeeping fact is in #$BookkeepingMt, monotonic
                     ((eq support-module :bookkeeping)
                      (list :bookkeeping #$BookkeepingMt :true-mon))))
        (seen nil))
    (dolist (tuple tuples)
      ;; [Clyc] A tuple written (CLYC-PROOF TUPLE SUPPORTS) is one proof with
      ;; those supports; two such with the same bindings are two proofs.
      (let* ((proof? (and (consp tuple) (eq (first tuple) 'clyc-proof)))
             (supports (and proof? (third tuple)))
             (tuple (if proof? (second tuple) tuple))
             (v-bindings (term-unify args tuple t t)))
        (when (and v-bindings proof?)
          (removal-add-node (first supports) v-bindings (rest supports)))
        (when (and v-bindings (not proof?) (not (member v-bindings seen :test #'equal)))
          (push v-bindings seen)
          (let ((sentence (subst-bindings v-bindings asent)))
            (if shape
                (destructuring-bind (module mt tv &optional rule rule-mt rule-tv) shape
                  (removal-add-node (make-hl-support module sentence (or mt *mt*) tv)
                                    v-bindings
                                    (and rule
                                         (list (make-hl-support :code rule (or rule-mt *mt*) rule-tv)))))
                (removal-add-node (make-hl-support support-module sentence)
                                  v-bindings)))))))
  nil)

(defvar *clyc-tuple-module-predicates* nil
  "The predicates that have a module made by DEFINE-TUPLE-REMOVAL-MODULE.")

(defmacro define-tuple-removal-module (name predicate pattern documentation example
                                       (asent-var) &body body)
  "A removal module for PREDICATE whose answers are the argument tuples that BODY
returns and that unify with the literal."
  (let ((expand (intern (format nil "~a-EXPAND" (symbol-name name)) :clyc)))
    `(progn
       (defun ,expand (,asent-var &optional sense)
         (declare (ignore sense))
         (removal-add-tuples ,asent-var (progn ,@body)))
       (toplevel
         (pushnew ,predicate *clyc-tuple-module-predicates*)
         (inference-removal-module ,name
           (list :sense :pos :predicate ,predicate
                 ;; [Clyc] (:or PATTERN PATTERN ...) gives alternatives, for
                 ;; a module that needs one argument or another bound: with
                 ;; none bound it must not apply, or it answers nothing,
                 ;; counts as complete and a conjunction is given up
                 ;; (answers test modjoin).
                 :required-pattern ,(if (eq (first pattern) :or)
                                        `(list :or ,@(mapcar (lambda (alt) `(list ,predicate ,@alt))
                                                             (rest pattern)))
                                        `(list ,predicate ,@pattern))
                 ;; [Clyc] #$assertedSentence reads an index: its cost
                 ;; is the size of that (see REMOVAL-SENTENCE-ARG1-COST)
                 ;; [Clyc] 2026-12-27: a module that lists terms costs as
                 ;; much as it lists. With the flat cost the open
                 ;; (#$quotedIsa ?X C) looked cheaper than any lookup, was
                 ;; tried first in (#$and (P ?X ?Y) (#$quotedIsa ?X C)), and
                 ;; its list (the asserted quoted instances only) had none
                 ;; of the terms wanted (steps test rkq2).
                 ,@(cond ((eq predicate #$assertedSentence)
                          `(:cost 'removal-sentence-arg1-cost))
                         ((eq name :removal-all-quoted-instances)
                          ;; (grossly incomplete on the server; tqq)
                          `(:cost 'removal-all-quoted-instances-cost
                            :completeness :grossly-incomplete))
                         (t
                          `(:cost-expression '*clyc-core-module-cost*)))
                 :expand ',expand
                 :documentation ,documentation
                 :example ,example))
         ;; [Clyc] A module that needs every argument bound must say so to
         ;; the planner, or in a conjunction its literal looks free, is
         ;; tried first and the conjunction is given up:
         ;; (#$and (N ?X ?S) (#$equalStrings-CaseInsensitive ?S "a")).
         ;; The same holds for a module that needs some argument bound, while
         ;; that argument is open: (#$and (P ?X ?L) (#$memberOfList ?Y ?L))
         ;; gave nothing (steps-test.sh listscen).
         ;; Only for #$memberOfList: done for every such pattern (#$isa,
         ;; #$argN and others) hierfam lost a point and the forward and
         ;; assert self-checks gave no result.
         ,@(when (and pattern
                      (not (eq (first pattern) :or))
                      (or (every (lambda (p) (eq p :fully-bound)) pattern)
                          (and (member :fully-bound pattern)
                               (member predicate
                                       (list #$memberOfList)))))
             `((inference-preference-module
                ,(intern (format nil "~a-DELAY-UNTIL-CLOSED" (symbol-name name)) :keyword)
                (list :sense :pos :predicate ,predicate
                      :required-pattern
                      (list :or ,@(loop for i from 0 below (length pattern)
                                        when (eq (nth i pattern) :fully-bound)
                                        collect `(list ,predicate
                                                       ,@(loop for j from 0 below (length pattern)
                                                               collect (if (= i j) :not-fully-bound :anything)))))
                      :preference-level :grossly-dispreferred))))))))

;;; Formulas as objects

;; [Clyc] 2026-12-29: the argument may be an assertion itself, bound by an
;; earlier literal: (#$and (#$assertionMt ?X M) (#$assertionDirection ?X ?D))
;; (answers test revfam). Its formula is given, and remembered with the
;; assertion so that GAF-ASSERTIONS-WITH-FORMULA answers with that one
;; assertion and not with every assertion of the same sentence.
(defvar *clyc-formula-arg-assertion* nil
  "(FORMULA . ASSERTION) for the last assertion REMOVAL-FORMULA-ARG was given.")

(defun removal-formula-arg (asent n)
  "Argument N of ASENT as a formula with its NARTs expanded, or NIL. An
assertion gives its formula."
  (let ((arg (formula-arg asent n)))
    (if (assertion-p arg)
        (let ((formula (ignore-errors (assertion-formula arg))))
          (when (consp formula)
            (setf *clyc-formula-arg-assertion* (cons formula arg))
            formula))
        (let ((formula (nart-expand arg)))
          (and (consp formula) (listp (cdr (last formula))) (null (cdr (last formula)))
               formula)))))

(define-tuple-removal-module :removal-arg-n #$argN (:anything :anything :fully-bound)
  "(#$argN <argument> <position> <formula>)"
  "(#$argN ?X 2 (#$isa #$Dog #$Collection))"
  (asent)
  (let ((formula (removal-formula-arg asent 3)))
    (loop for arg in formula
          for position from 0
          collect (list arg position formula))))

(define-tuple-removal-module :removal-operator-formulas #$operatorFormulas (:anything :fully-bound)
  "(#$operatorFormulas <operator> <formula>)"
  "(#$operatorFormulas ?X (#$isa #$Dog #$Collection))"
  (asent)
  (let ((formula (removal-formula-arg asent 2)))
    (when formula
      (list (list (first formula) formula)))))

(define-tuple-removal-module :removal-formula-arity #$formulaArity (:fully-bound :anything)
  "(#$formulaArity <formula> <number of arguments>)"
  "(#$formulaArity (#$isa #$Dog #$Collection) ?N)"
  (asent)
  (let ((formula (removal-formula-arg asent 1)))
    (when formula
      (list (list formula (length (rest formula)))))))

(define-tuple-removal-module :removal-nat-function #$natFunction (:fully-bound :anything)
  "(#$natFunction <function term> <function>)"
  "(#$natFunction (#$TerritoryFn #$France) ?F)"
  (asent)
  ;; only of a reified term, as on the server (steps-test.sh fnfam)
  (let ((formula (and (nart-p (formula-arg asent 1)) (removal-formula-arg asent 1))))
    (when formula
      (list (list (formula-arg asent 1) (first formula))))))

(define-tuple-removal-module :removal-nat-argument #$natArgument (:fully-bound :anything :anything)
  "(#$natArgument <function term> <position> <argument>)"
  "(#$natArgument (#$TerritoryFn #$France) ?N #$France)"
  (asent)
  (let ((formula (removal-formula-arg asent 1)))
    ;; position 0 is the function, as on the server
    (loop for arg in formula
          for position from 0
          collect (list (formula-arg asent 1) position arg))))

;; [Clyc] The two modules above, with the supports of the stored KB (see
;; REMOVAL-ADD-NAT-NODE) when the term is reified.
(defun removal-add-nat-tuples (asent tuples code-rule)
  (let ((args (formula-args asent))
        (nart (formula-arg asent 1))
        (seen nil))
    (dolist (tuple tuples)
      (let ((v-bindings (term-unify args tuple t t)))
        (when (and v-bindings (not (member v-bindings seen :test #'equal)))
          (push v-bindings seen)
          (removal-add-nat-node asent nart v-bindings code-rule)))))
  nil)

(defun removal-nat-function-expand (asent &optional sense)
  (declare (ignore sense))
  (let ((formula (and (nart-p (formula-arg asent 1)) (removal-formula-arg asent 1))))
    (when formula
      (removal-add-nat-tuples asent (list (list (formula-arg asent 1) (first formula)))
                              *nat-function-code-rule*))))

(defun removal-nat-argument-expand (asent &optional sense)
  (declare (ignore sense))
  (let ((formula (removal-formula-arg asent 1)))
    (removal-add-nat-tuples asent
                            (loop for arg in formula
                                  for position from 0
                                  collect (list (formula-arg asent 1) position arg))
                            *nat-argument-code-rule*)))

;;; Lists, sets and strings

(define-tuple-removal-module :removal-member-of-list #$memberOfList (:anything :fully-bound)
  "(#$memberOfList <item> (#$TheList ...))"
  "(#$memberOfList ?X (#$TheList 1 2 3))"
  (asent)
  (let ((list (removal-formula-arg asent 2)))
    (when (eq (first list) #$TheList)
      (mapcar (lambda (item) (list item list)) (rest list)))))

;; [Clyc] NEW. (#$not (#$memberOfList X (#$TheList ...))): X is none of the
;; listed things, as the server answers (steps-test.sh listscen).
(defun removal-not-member-of-list-expand (asent &optional sense)
  (declare (ignore sense))
  (let ((list (removal-formula-arg asent 2)))
    (when (and (eq (first list) #$TheList)
               (not (member (formula-arg asent 1) (rest list) :test #'equal)))
      (removal-add-node (make-hl-support :opaque (list #$not asent)))))
  nil)

(toplevel
  (inference-removal-module :removal-not-member-of-list
    (list :sense :neg :predicate #$memberOfList
          :required-pattern (list #$memberOfList :fully-bound :fully-bound)
          :cost-expression '*clyc-core-module-cost*
          :expand 'removal-not-member-of-list-expand
          :documentation "(#$not (#$memberOfList <item> (#$TheList ...)))"
          :example "(#$not (#$memberOfList 3 (#$TheList 1 2)))")))

;; [Clyc] NEW. (#$not (#$subsetOf (#$TheSet ...) (#$TheSet ...))) when some
;; member of the first is not in the second, as the server answers (answers
;; test sampnegnat).
(defun removal-not-subset-of-sets-expand (asent &optional sense)
  (declare (ignore sense))
  (let ((subset (removal-formula-arg asent 1))
        (set (removal-formula-arg asent 2)))
    (when (and (consp subset) (consp set)
               (eq (first subset) #$TheSet)
               (eq (first set) #$TheSet)
               (not (subsetp (rest subset) (rest set) :test #'equal)))
      (removal-add-node (make-hl-support :opaque (list #$not asent)))))
  nil)

(toplevel
  (inference-removal-module :removal-not-subset-of-sets
    (list :sense :neg :predicate #$subsetOf
          :required-pattern (list #$subsetOf :fully-bound :fully-bound)
          :cost-expression '*clyc-core-module-cost*
          :expand 'removal-not-subset-of-sets-expand
          :documentation "(#$not (#$subsetOf (#$TheSet ...) (#$TheSet ...)))"
          :example "(#$not (#$subsetOf (#$TheSet 1 4) (#$TheSet 1 2 3)))")))

;; [Clyc] The server answers #$subsetOf by its own modules alone: an asserted
;; (#$subsetOf A B), #$genls beneath it and (#$subsetOf A A) all get no answer
;; there, and the false (#$subsetOf (#$TheSet 1 2 3 4 5 6) (#$TheSet 1 2 3 4 5))
;; that a test microtheory of the KB asserts is not found (answers test sampnat).
(toplevel
  (register-solely-specific-removal-module-predicate #$subsetOf))

;; [Clyc] 2026-12-29 (forms test hlpred, countforms test fwdrule2 rules 53 and
;; 128): five more predicates that only their own modules answer. On the
;; server the open questions (#$genlInverse ?X ?Y), (#$negationPreds ?X ?Y),
;; (#$negationInverse ?X ?Y), (#$conceptuallyRelated ?X ?Y) and (#$equals ?X
;; ?Y) have no answer, though facts of each are stored; here the general
;; lookup gave them, and a forward rule on #$conceptuallyRelated drew 201
;; conclusions the server does not draw. Their module files were not in
;; LarKC, and the registrations went with them.
;; Only for the positive literal: registered as solely specific they also
;; lost the general modules for a negated one, and eleven tests of negated
;; questions lost a line or two each (negex, modex, inbase, sampandn ...).
(toplevel
  (clyc-note-own-modules-positive-predicate #$genlInverse)
  (clyc-note-own-modules-positive-predicate #$negationPreds)
  (clyc-note-own-modules-positive-predicate #$negationInverse)
  (clyc-note-own-modules-positive-predicate #$conceptuallyRelated)
  (clyc-note-own-modules-positive-predicate #$equals))

(define-tuple-removal-module :removal-subset-of-sets #$subsetOf (:fully-bound :fully-bound)
  "(#$subsetOf (#$TheSet ...) (#$TheSet ...))"
  "(#$subsetOf (#$TheSet 1 2) (#$TheSet 1 2 3))"
  (asent)
  (let ((subset (removal-formula-arg asent 1))
        (set (removal-formula-arg asent 2)))
    (cond ((and (consp subset) (consp set)
                (eq (first subset) #$TheSet)
                (eq (first set) #$TheSet))
           (when (subsetp (rest subset) (rest set) :test #'equal)
             (list (formula-args asent))))
          ;; [Clyc] a written-out set within a set given by a condition:
          ;; each member must meet the condition (steps-test.sh aggscen)
          ((and (consp subset) (consp set)
                (eq (first subset) #$TheSet)
                (eq (first set) #$TheSetOf)
                (= 3 (length set)))
           (when (subsetp (rest subset) (the-set-of-elements-by-query set *mt*)
                          :test #'equal)
             (list (formula-args asent))))
          ;; [Clyc] a set given by a condition is within a collection when
          ;; whatever meets the condition is an instance: asked by supposing,
          ;; as the server does
          ((and (consp subset)
                (eq (first subset) #$TheSetOf)
                (= 3 (length subset))
                (setf set (formula-arg asent 2))
                (fort-p set)
                (collection? set)
                (< *removal-recursive-ask-depth* 4))
           (let* ((*removal-recursive-ask-depth* (1+ *removal-recursive-ask-depth*))
                  (variable (second subset))
                  (el-variable (if (el-var? variable)
                                   variable
                                   (intern "?THE-SET-OF-ELEMENT" :clyc)))
                  (condition (if (el-var? variable)
                                 (third subset)
                                 (subst el-variable variable (third subset)))))
             (when (ignore-errors
                    (new-cyc-query (list #$forAll el-variable
                                         (list #$implies condition
                                               (list #$isa el-variable set)))
                                   *mt* nil))
               (list (formula-args asent))))))))

;; [Clyc] A collection given by a condition is a spec of a collection when
;; whatever meets the condition is an instance of it (asked by supposing, as
;; the server does).
;; [Clyc] NEW 2026-12-29 (steps test wffcons2). (#$thresholdSpecs COL ?S) on
;; the server gives what (#$genls ?S COL) gives, COL itself included (265
;; for #$Dog, 6704 for #$Mammal, and nothing for #$Animal, where the open
;; #$genls question gives nothing either), with an :opaque support; a closed
;; sentence is the #$genls check; with the collection open there is no
;; answer. So the module asks that #$genls question. #$nearNarrowSpecs, its
;; neighbour, gives a part of the same list by a reckoning not worked out
;; (144 of the 265 for #$Dog) and is not written.
(define-tuple-removal-module :removal-threshold-specs #$thresholdSpecs
  (:fort :anything)
  "(#$thresholdSpecs <collection> <anything>)"
  "(#$thresholdSpecs #$Planet ?SPEC)"
  (asent)
  (let ((collection (formula-arg asent 1))
        (spec (formula-arg asent 2)))
    (when (and (fort-p collection)
               (collection? collection)
               (< *removal-recursive-ask-depth* 4))
      (let ((*removal-recursive-ask-depth* (1+ *removal-recursive-ask-depth*)))
        (if (fully-bound-p spec)
            (when (ignore-errors (new-cyc-query (list #$genls spec collection) *mt* nil))
              (list (formula-args asent)))
            (let ((variable (intern "?THRESHOLD-SPEC" :clyc)))
              (mapcar (lambda (answer) (list collection (cdr (first answer))))
                      (ignore-errors
                       (new-cyc-query (list #$genls variable collection) *mt* nil)))))))))

(defun clyc-thecollectionof-term? (object)
  "[Clyc] Is OBJECT a (#$TheCollectionOf <variable> <sentence>) term?"
  (let ((formula (if (nart-p object) (nart-el-formula object) object)))
    (and (consp formula) (eq (first formula) #$TheCollectionOf) t)))

;; 2026-12-29: only for such a term. With (:fully-bound :fort) the module
;; made a tactic for every closed #$genls literal, which the server does not
;; have (tacs-sweep.sh tqx).
(define-tuple-removal-module :removal-genls-thecollectionof #$genls
  ((list :test 'clyc-thecollectionof-term?) :fort)
  "(#$genls (#$TheCollectionOf <variable> <sentence>) <collection>)"
  "(#$genls (#$TheCollectionOf ?X (#$isa ?X #$GasGiant)) #$Planet)"
  (asent)
  (let* ((arg1 (formula-arg asent 1))
         (spec (if (nart-p arg1) (nart-el-formula arg1) arg1))
         (genl (formula-arg asent 2)))
    (when (and (consp spec)
               (eq (first spec) #$TheCollectionOf)
               (= 3 (length spec))
               (fort-p genl)
               (collection? genl)
               (< *removal-recursive-ask-depth* 4))
      (let* ((*removal-recursive-ask-depth* (1+ *removal-recursive-ask-depth*))
             (variable (second spec))
             (el-variable (if (el-var? variable)
                              variable
                              (intern "?THE-SET-OF-ELEMENT" :clyc)))
             (condition (if (el-var? variable)
                            (third spec)
                            (subst el-variable variable (third spec)))))
        (when (ignore-errors
               (new-cyc-query (list #$forAll el-variable
                                    (list #$implies condition
                                          (list #$isa el-variable genl)))
                              *mt* nil))
          (list (formula-args asent)))))))

(define-tuple-removal-module :removal-concatenate-strings #$concatenateStrings
  (:anything :fully-bound :fully-bound)
  "(#$concatenateStrings <result> <string> <string>)"
  "(#$concatenateStrings ?X \"ab\" \"cd\")"
  (asent)
  (let ((strings (rest (formula-args asent))))
    (when (every #'stringp strings)
      (list (cons (apply #'concatenate 'string strings) strings)))))

;;; Constants

(define-tuple-removal-module :removal-constant-name #$constantName
  (:or (:fully-bound :anything) (:anything :fully-bound))
  "(#$constantName <constant> <name>), with either one given"
  "(#$constantName #$Dog ?X)"
  (asent)
  (let ((constant (formula-arg asent 1))
        (name (formula-arg asent 2)))
    (cond ((constant-p constant) (list (list constant (constant-name constant))))
          ((stringp name)
           (let ((found (find-constant name)))
             (and found (list (list found name))))))))

(define-tuple-removal-module :removal-constant-guid #$constantGUID (:fort :anything)
  "(#$constantGUID <constant> <GUID string>)"
  "(#$constantGUID #$Dog ?X)"
  (asent)
  (let ((constant (formula-arg asent 1)))
    (when (constant-p constant)
      (list (list constant (string-downcase (guid-to-string (constant-guid constant))))))))

(define-tuple-removal-module :removal-constant-id #$constantID (:fort :anything)
  "(#$constantID <constant> <internal id>)"
  "(#$constantID #$Dog ?X)"
  (asent)
  (let ((constant (formula-arg asent 1)))
    (when (constant-p constant)
      (list (list constant (constant-internal-id constant))))))

;; The external id of a constant is its externalized CFASL form in hex: the
;; three bytes 33 1E 2B (externalization, constant, GUID) and the 16 of the GUID.
(define-tuple-removal-module :removal-term-external-id-string #$termExternalIDString (:fort :anything)
  "(#$termExternalIDString <constant> <string>)"
  "(#$termExternalIDString #$Dog ?X)"
  (asent)
  (let ((constant (formula-arg asent 1)))
    (when (constant-p constant)
      (list (list constant
                  (concatenate 'string "331E2B"
                               (string-upcase (remove #\- (guid-to-string (constant-guid constant))))))))))

;; [Clyc] NEW 2026-12-29 (sweep valpreds): the other way round, and a function
;; term. The server answers (#$constantID ?X 5) with the constant of that id,
;; (#$assertionID ?X 5) with the assertion, and gives a stored function term
;; its external id too.
(define-tuple-removal-module :removal-constant-of-id #$constantID (:not-fully-bound :fully-bound)
  "(#$constantID <variable> <internal id>)"
  "(#$constantID ?X 5)"
  (asent)
  (let* ((id (formula-arg asent 2))
         (constant (and (integerp id) (>= id 0) (ignore-errors (find-constant-by-internal-id id)))))
    (when (and constant (valid-constant? constant))
      (list (list constant id)))))

(define-tuple-removal-module :removal-assertion-of-id #$assertionID (:not-fully-bound :fully-bound)
  "(#$assertionID <variable> <id>)"
  "(#$assertionID ?X 5)"
  (asent)
  (let* ((id (formula-arg asent 2))
         (assertion (and (integerp id) (>= id 0) (ignore-errors (find-assertion-by-id id)))))
    (when (and assertion (valid-assertion? assertion)
               (variable-p (formula-arg asent 1)))
      (list (list assertion id)))))

(define-tuple-removal-module :removal-any-term-external-id-string #$termExternalIDString
  (:fully-bound :anything)
  "(#$termExternalIDString <function term, number or string> <string>)"
  "(#$termExternalIDString (#$JuvenileFn #$Dog) ?X)"
  (asent)
  (let* ((term (formula-arg asent 1))
         (string (and (not (constant-p term))   ; a constant has the module above
                      (or (nart-p term) (consp term) (numberp term) (stringp term))
                      (ignore-errors (hl-external-id-string term)))))
    (when (stringp string)
      (list (list term string)))))

(define-tuple-removal-module :removal-term-of-external-id-string #$termExternalIDString
  (:not-fully-bound :string)
  "(#$termExternalIDString <variable> <string>)"
  "(#$termExternalIDString ?X \"331E2BBD58DAA09C2911B19DADC379636F7270\")"
  (asent)
  (let* ((string (formula-arg asent 2))
         (term (and (stringp string)
                    (variable-p (formula-arg asent 1))
                    (ignore-errors (find-object-by-hl-external-id-string string)))))
    (when term
      (list (list term string)))))

;; [Clyc] NEW 2026-12-29 (sweep nofacts, answers test revfam): more
;; predicates the server answers from the other side. The first place open
;; and the second given:
;;   (#$constantGUID ?X "bd58daa0-...")  the constant of that GUID
;;   (#$means ?X T)                      (#$Quote T), for any T
;;   (#$mtMonad ?X M)                    M itself, whatever M is
;;   (#$openCycURI ?X T), (#$canonicalURI ?X T)
;;       "http://sw.opencyc.org/concept/" and the compact external id of T
;;       (a constant, a function term, a number); also closed
;;   (#$assertionMt ?X M)                the assertions of microtheory M
(define-tuple-removal-module :removal-constant-of-guid #$constantGUID (:not-fully-bound :string)
  "(#$constantGUID <variable> <GUID string>)"
  "(#$constantGUID ?X \"bd58daa0-9c29-11b1-9dad-c379636f7270\")"
  (asent)
  (let* ((string (formula-arg asent 2))
         (constant (and (stringp string)
                        (ignore-errors (find-constant-by-guid (string-to-guid string))))))
    (when (and constant (valid-constant? constant) (variable-p (formula-arg asent 1)))
      (list (list constant string)))))

(define-tuple-removal-module :removal-means-of-term #$means (:not-fully-bound :fully-bound)
  "(#$means <variable> <term>)"
  "(#$means ?X #$Dog)"
  (asent)
  (let ((term (formula-arg asent 2)))
    (when (variable-p (formula-arg asent 1))
      (list (list (list #$Quote term) term)))))

(define-tuple-removal-module :removal-mt-monad-reverse #$mtMonad (:not-fully-bound :fully-bound)
  "(#$mtMonad <variable> <microtheory>)"
  "(#$mtMonad ?X #$BaseKB)"
  (asent)
  (let ((mt (formula-arg asent 2)))
    (when (and (variable-p (formula-arg asent 1)) (fort-p mt))
      (list (list mt mt)))))

(defun clyc-open-cyc-uri (term)
  (let ((id (ignore-errors (compact-hl-external-id-string term))))
    (and (stringp id)
         (concatenate 'string "http://sw.opencyc.org/concept/" id))))

(define-tuple-removal-module :removal-open-cyc-uri #$openCycURI (:anything :fully-bound)
  "(#$openCycURI <URI string> <term>)"
  "(#$openCycURI ?X #$Dog)"
  (asent)
  (let ((uri (clyc-open-cyc-uri (formula-arg asent 2))))
    (when uri (list (list uri (formula-arg asent 2))))))

(define-tuple-removal-module :removal-canonical-uri #$canonicalURI (:anything :fully-bound)
  "(#$canonicalURI <URI string> <term>)"
  "(#$canonicalURI ?X #$Dog)"
  (asent)
  (let ((uri (clyc-open-cyc-uri (formula-arg asent 2))))
    (when uri (list (list uri (formula-arg asent 2))))))

(define-tuple-removal-module :removal-assertions-of-mt #$assertionMt (:not-fully-bound :fort)
  "(#$assertionMt <variable> <microtheory>)"
  "(#$assertionMt ?X #$SimpleAstronomyDataMt)"
  (asent)
  (let ((mt (formula-arg asent 2)))
    (when (and (variable-p (formula-arg asent 1))
               (ignore-errors (isa-mt? mt)))
      (mapcar (lambda (assertion) (list assertion mt))
              (ignore-errors (gather-mt-index mt))))))

(define-tuple-removal-module :removal-term-chosen #$termChosen (:fully-bound)
  "(#$termChosen <term>): true of any term that is given"
  "(#$termChosen #$Dog)"
  (asent)
  (list (formula-args asent)))

;;; Bookkeeping: who made a constant and when. These are kept outside the
;;; assertion store (bookkeeping-store.lisp).

;; [Clyc] Answered only where #$BookkeepingMt is in view, as on the server:
;; (#$myCreationTime #$Dog ?T) has an answer in #$BookkeepingMt and with
;; every microtheory in view, and none in #$BaseKB or
;; #$UniversalVocabularyMt.
(defun bookkeeping-in-view? ()
  (or (ignore-errors (any-or-all-mts-are-relevant?))
      (ignore-errors (relevant-mt? #$BookkeepingMt))))

(defun removal-bookkeeping-expand (asent &optional sense)
  (declare (ignore sense))
  (let ((pred (formula-arg0 asent))
        (arg1 (formula-arg asent 1))
        (arg2 (formula-arg asent 2)))
    (removal-add-tuples
     asent
     (cond ((not (bookkeeping-in-view?)) nil)
           ((fort-p arg1)
            (let ((value (bookkeeping-fpred-value pred arg1)))
              (and value (list (list arg1 value)))))
           ((fully-bound-p arg2)
            (mapcar (lambda (term) (list term arg2))
                    (bookkeeping-arg1-pred-values pred arg2))))
     :bookkeeping)))

(toplevel
  (dolist (pred (list #$myCreator #$myCreationTime #$myCreationSecond #$myCreationPurpose))
    (inference-removal-module (intern (format nil "REMOVAL-BOOKKEEPING-~a" (string-upcase (constant-name pred)))
                                      :keyword)
      (list :sense :pos :predicate pred
            ;; 2026-12-28: not with both arguments open, where it finds
            ;; nothing and made the open literal look like a cheap one to
            ;; list (a join with it was chosen and gave no answers)
            :required-pattern (list :or
                                    (list pred :fort :anything)
                                    (list pred :anything :fully-bound))
            :cost-expression '*clyc-core-module-cost*
            :expand 'removal-bookkeeping-expand
            :documentation "(<bookkeeping predicate> <constant> <value>)"
            :example "(#$myCreationTime #$Dog ?X)"))
    ;; [Clyc] 2026-12-28. With neither argument given there is nothing to
    ;; list, so a join must not start with the literal:
    ;; (and (elementOf ?B (TheSet Dog)) (myCreationTime ?B ?X)) has its
    ;; answer on the server, and Clyc lost it once the other join orders
    ;; were no longer tried as well (the removal backtracking limit).
    (inference-preference-module (intern (format nil "BOOKKEEPING-~a-DELAY-UNTIL-BOUND"
                                                 (string-upcase (constant-name pred)))
                                         :keyword)
      (list :sense :pos
            :predicate pred
            :required-pattern (list pred :not-fully-bound :not-fully-bound)
            :preference-level :disallowed))))

;;; What is asserted about a term

(defun asserted-gafs-on-term (term)
  "The asserted GAFs, in any microtheory, that have TERM as an argument."
  (let ((in-view? (assertion-in-view-test))
        (*mt* #$EverythingPSC)
        (*relevant-mt-function* #'relevant-mt-is-everything))
    (remove-if-not (lambda (assertion)
                     (and (gaf-assertion? assertion)
                          (counts-as-asserted? assertion)
                          (funcall in-view? assertion)
                          (member term (rest (gaf-formula assertion)))))
                   (gather-index-in-any-mt term t))))

(defun stored-gafs-on-term (term)
  "The stored GAFs in view that have TERM as an argument, deduced ones and
false ones (steps-test.sh metafam) too: what #$assertedPredicateArg counts on the server (answers-test.sh modinc:
(#$decontextualizedCollection #$Predicate), which the dump gives only a
deduction)."
  (let ((in-view? (assertion-in-view-test))
        (*mt* #$EverythingPSC)
        (*relevant-mt-function* #'relevant-mt-is-everything))
    (remove-if-not (lambda (assertion)
                     (and (gaf-assertion? assertion)
                          (funcall in-view? assertion)
                          (member term (rest (gaf-formula assertion)))))
                   (gather-index-in-any-mt term t))))

(define-tuple-removal-module :removal-asserted-predicate-arg #$assertedPredicateArg
  (:fort :anything :anything)
  "(#$assertedPredicateArg <term> <position> <predicate>)"
  "(#$assertedPredicateArg #$PlanetTauBooB 1 ?P)"
  (asent)
  (let ((term (formula-arg asent 1)))
    (loop for assertion in (stored-gafs-on-term term)
          for formula = (gaf-formula assertion)
          append (loop for arg in (rest formula)
                       for position from 1
                       when (eq arg term)
                         collect (list term position (first formula))))))

;; [Clyc] (#$assertedPredicateArg ?TERM N P): the terms at place N of the
;; true asserted facts of P (steps-test.sh metafam). Not for a predicate with
;; a large extent: the server gives nothing for #$isa.
(defun clyc-small-extent-predicate? (pred)
  (and (fort-p pred)
       (<= (or (ignore-errors (num-predicate-extent-index pred)) 0) 2000)))

;; [Clyc] The size test is in the pattern too, so that for a large predicate
;; the module does not apply and the literal waits for its term to be bound
;; (answers test modjoin); answering nothing it counted as complete.
(define-tuple-removal-module :removal-asserted-predicate-arg-terms #$assertedPredicateArg
  (:not-fully-bound :fully-bound '(:and :fort (:test clyc-small-extent-predicate?)))
  "(#$assertedPredicateArg <variable> <position> <predicate>)"
  "(#$assertedPredicateArg ?T 2 #$definingTimeUnit)"
  (asent)
  (let ((position (formula-arg asent 2))
        (pred (formula-arg asent 3)))
    (when (and (integerp position) (plusp position)
               (<= (or (ignore-errors (num-predicate-extent-index pred)) 0) 2000))
      (remove-duplicates
       (loop with in-view? = (assertion-in-view-test)
             for assertion in (let ((*mt* #$EverythingPSC)
                                    (*relevant-mt-function* #'relevant-mt-is-everything))
                                (gather-predicate-extent-index pred))
             for formula = (gaf-formula assertion)
             when (and (gaf-assertion? assertion)
                       (funcall in-view? assertion)
                       (assertion-has-truth assertion :true)
                       (< position (length formula)))
               collect (list (nth position formula) position pred))
       :test #'equal))))

(defun open-predicate-sentence? (sentence)
  (and (el-formula-p sentence)
       (not (fully-bound-p (formula-arg0 sentence)))))

(define-tuple-removal-module :removal-asserted-term-sentences #$assertedTermSentences
  (:fort :anything)
  "(#$assertedTermSentences <term> <sentence>)"
  "(#$assertedTermSentences #$PlanetTauBooB ?S)"
  (asent)
  (let ((term (formula-arg asent 1))
        (sentence (formula-arg asent 2)))
    (if (or (open-predicate-sentence? sentence)
            (and (el-formula-p sentence) (fully-bound-p sentence)))
        ;; with a variable for the predicate, or the whole sentence given,
        ;; the server takes every stored fact, deduced ones too
        (loop for assertion in (stored-gafs-matching sentence)
              when (member term (rest (gaf-formula assertion)))
                collect (clyc-assertion-proof (list term (gaf-formula assertion)) assertion))
        (if (and (not (el-formula-p sentence)) (not (fully-bound-p sentence)))
            ;; [Clyc] a variable for the whole sentence: every true stored
            ;; fact indexed on the term, as predicate too and deduced ones
            ;; too (steps-test.sh metafam)
            (loop with in-view? = (assertion-in-view-test)
                  for assertion in (let ((*mt* #$EverythingPSC)
                                         (*relevant-mt-function* #'relevant-mt-is-everything))
                                     (gather-index-in-any-mt term t))
                  when (and (gaf-assertion? assertion)
                            (funcall in-view? assertion)
                            (assertion-has-truth assertion :true)
                            (or (eq term (first (gaf-formula assertion)))
                                (formula-mentions-term? (gaf-formula assertion) term)
                                ;; [Clyc] 2027-01-01 (random scenarios bz1,
                                ;; bz5, bz6): also inside a function term
                                ;; that is not reified, as the (#$TheSet a b)
                                ;; of (#$elementOf c (#$TheSet a b)): the
                                ;; fact is indexed on a and the server gives
                                ;; it. Not inside a reified one, which is a
                                ;; term of its own.
                                (labels ((walk (object)
                                           (cond ((eq object term) t)
                                                 ((consp object)
                                                  (loop for tail = object then (cdr tail)
                                                        while (consp tail)
                                                        thereis (walk (car tail)))))))
                                  (some #'walk (rest (gaf-formula assertion))))))
                    collect (clyc-assertion-proof (list term (gaf-formula assertion)) assertion))
            (mapcar (lambda (assertion)
                      (clyc-assertion-proof (list term (gaf-formula assertion)) assertion))
                    (asserted-gafs-on-term term))))))

(define-tuple-removal-module :removal-asserted-sentence #$assertedSentence (:anything)
  "(#$assertedSentence <atomic sentence>): asserted in some microtheory"
  "(#$assertedSentence (#$isa #$PlanetMars ?X))"
  (asent)
  (let ((sentence (formula-arg asent 1))
        (rewritten? nil))
    ;; The canonicalizer reifies the second argument of a closed #$termOfUnit
    ;; sentence too; the stored fact has the formula there.
    (when (and (consp sentence) (eq (first sentence) #$termOfUnit)
               (nart-p (third sentence)))
      (setf rewritten? t)
      (setf sentence (list (first sentence) (second sentence)
                           (nart-hl-formula (third sentence)))))
    (cond ((open-predicate-sentence? sentence)
           ;; as for #$assertedTermSentences above. [Clyc] One :opaque proof
           ;; for each stored fact, as on the server (supfam).
           (mapcar (lambda (assertion)
                     (let ((formula (gaf-formula assertion)))
                       (list 'clyc-proof (list formula)
                             (list (make-hl-support :opaque (list #$assertedSentence formula))))))
                   (stored-gafs-matching sentence)))
          ;; [Clyc] :removal-asserted-sentence-lookup-pos answers a sentence
          ;; with a predicate in the predicate place, and a second proof
          ;; from here would be the same one again (sampsup3)
          ((and (el-formula-p sentence) (not rewritten?)
                (inference-predicate-p (formula-arg0 sentence)))
           nil)
          ((el-formula-p sentence)
           ;; [Clyc] the support is the assertion (sampsup3)
           (mapcar (lambda (assertion)
                     (clyc-assertion-proof (list (gaf-formula assertion)) assertion))
                   (asserted-gafs-matching sentence))))))

;;; Sentences as arguments

(defun removal-sentence-true? (sentence)
  (and (removal-recursive-ask sentence *mt*) t))

;; [Clyc] The supports are those of the sentence itself, as on the server
;; (forms test sampsup3); #$knownSentence keeps its :opaque support first.
(defun removal-kb-sentence-expand (asent &optional sense)
  (declare (ignore sense))
  (removal-kb-sentence-expand-int asent (atomic-sentence-arg1 asent)))

(defun removal-kb-sentence-expand-int (asent sentence)
  ;; the KB alone: a source outside (the :sksi extension) is not asked
  (dolist (result (let ((*sksi-suppress?* t))
                    (removal-recursive-ask sentence *mt*)))
    (destructuring-bind (v-bindings supports) result
      (if supports
          (removal-add-node (first supports) v-bindings (rest supports))
          (removal-add-node (make-hl-support :opaque (subst-bindings v-bindings asent))
                            v-bindings))))
  nil)

;; [Clyc] 2026-12-31. (#$sourceSentence #$TheCurrentCycKB S) is #$kbSentence
;; with the source named: the KB's comment says so, and the server answers
;; it so (42 answers for (#$isa #$Dog ?X), a conjunction, a join, a sentence
;; that needs #$genls; nothing for another source or a variable as the
;; source). Clyc had no module for it.
(defun removal-source-sentence-kb-expand (asent &optional sense)
  (declare (ignore sense))
  (removal-kb-sentence-expand-int asent (atomic-sentence-arg2 asent)))

(toplevel
  ;; #$kbSentence answers as #$knownSentence does.
  (inference-removal-module :removal-kb-sentence
    (list :sense :pos :predicate #$kbSentence
          :required-pattern (list #$kbSentence :anything)
          :cost 'removal-sentence-arg1-cost
          :expand 'removal-kb-sentence-expand
          :documentation "(#$kbSentence <atomic sentence>)"
          :example "(#$kbSentence (#$isa #$PlanetMars #$Planet))"))
  (inference-removal-module :removal-source-sentence-kb
    (list :sense :pos :predicate #$sourceSentence
          :required-pattern (list #$sourceSentence #$TheCurrentCycKB :anything)
          :cost 'removal-sentence-arg2-cost
          :expand 'removal-source-sentence-kb-expand
          :documentation "(#$sourceSentence #$TheCurrentCycKB <sentence>): the sentence from the KB itself"
          :example "(#$sourceSentence #$TheCurrentCycKB (#$isa #$PlanetMars #$Planet))")))

(define-tuple-removal-module :removal-admitted-sentence #$admittedSentence (:fully-bound)
  "(#$admittedSentence <sentence>): the sentence is well formed"
  "(#$admittedSentence (#$isa #$PlanetMars #$Planet))"
  (asent)
  (let ((sentence (formula-arg asent 1)))
    (when (and (el-formula-p sentence)
               ;; [Clyc] strict, as #$admittedArgument is
               ;; [Clyc] 2026-12-29 (answers tests binadm1, binadm2,
               ;; admgenl): but a sentence with a sentence or a function
               ;; term that is not reified (a quantity, a date, a list)
               ;; among its arguments is judged on the server as an assert
               ;; judges it: (#$admittedSentence (#$actualDurationOfTask
               ;; #$Individual (#$DaysDuration 3))) is true though
               ;; #$Individual is no known kind of #$PurposefulAction, which
               ;; the place wants, and so with #$Event and #$Product, not
               ;; with #$Dog, which is disjoint with it; with two constants
               ;; the same place refuses #$Individual. A term of a
               ;; reifiable function leaves the check strict (steps tests
               ;; typefam2, typefam3). And the strict check alone let pass
               ;; what an assert refuses (an instance with a disjoint second
               ;; type), which the server does not admit either.
               (if (some (lambda (arg)
                           (and (consp arg)
                                (not (and (fort-p (car arg))
                                          (ignore-errors (reifiable-functor? (car arg)))))))
                         (formula-args (nart-expand sentence)))
                   (ignore-errors (el-wff? sentence *mt*))
                   (and (ignore-errors (let ((*wff-mode* :strict))
                                         (el-wff? sentence *mt*)))
                        (ignore-errors (el-wff? sentence *mt*)))))
      (list (list sentence)))))

;; ASSUMPTION: a sentence is consistent when it is well formed and its negation
;; cannot be shown. The server's two answers fit that.
(define-tuple-removal-module :removal-consistent #$consistent (:fully-bound)
  "(#$consistent <atomic sentence>)"
  "(#$consistent (#$isa #$PlanetMars #$Planet))"
  (asent)
  (let ((sentence (formula-arg asent 1)))
    (when (and (el-formula-p sentence)
               (fort-p (formula-arg0 sentence))
               (or (and (ignore-errors (el-wff? sentence *mt*))
                        ;; [Clyc] a compound sentence is denied by asking its negation
                        (not (if (removal-recursive-ask-compound? sentence)
                                 (removal-recursive-ask-compound (list #$not sentence) *mt*)
                                 (ignore-errors (removal-ask sentence *mt* :false)))))
                   ;; [Clyc] 2026-12-29 (sweep unary): or it is simply
                   ;; true. With every microtheory in view (#$isa #$Dog
                   ;; #$Collection) is not admitted on either system (a
                   ;; constraint in a biology microtheory), and the server
                   ;; still calls it consistent.
                   (and (not (removal-recursive-ask-compound? sentence))
                        (ignore-errors (removal-ask sentence *mt* :true)))))
      (list (list sentence)))))

;; [Clyc] NEW 2026-12-29 (steps test consfam: 37 sentences on new terms agree
;; for #$consistent itself). (#$not (#$consistent S)) for a closed S is true
;; on the server exactly where (#$consistent S) is not: a sentence known
;; false, one against a #$disjointWith or an argument type. There was no
;; module for it.
(defun removal-not-consistent-expand (asent &optional sense)
  (declare (ignore sense))
  (let ((sentence (formula-arg asent 1)))
    (when (and (el-formula-p sentence)
               (fort-p (formula-arg0 sentence))
               (not (and (ignore-errors (el-wff? sentence *mt*))
                         (not (if (removal-recursive-ask-compound? sentence)
                                  (removal-recursive-ask-compound (list #$not sentence) *mt*)
                                  (ignore-errors (removal-ask sentence *mt* :false)))))))
      (removal-add-node (make-hl-support :opaque (list #$not asent)))))
  nil)

(toplevel
  (inference-removal-module :removal-not-consistent
    (list :sense :neg :predicate #$consistent
          :required-pattern (list #$consistent :fully-bound)
          :cost-expression '*clyc-core-module-cost*
          :expand 'removal-not-consistent-expand
          :documentation "(#$not (#$consistent <sentence>))"
          :example "(#$not (#$consistent (#$isa #$Dog #$Planet)))")))

;; ASSUMPTION: true of a sentence that holds without being asserted itself.
(define-tuple-removal-module :removal-asserted-more-specifically #$assertedMoreSpecifically
  (:fully-bound)
  "(#$assertedMoreSpecifically <atomic sentence>)"
  "(#$assertedMoreSpecifically (#$isa #$PlanetMars #$Thing))"
  (asent)
  (let ((sentence (formula-arg asent 1)))
    (when (el-formula-p sentence)
      (if (and (member (formula-arg0 sentence) (list #$isa #$genls))
               (= (length sentence) 3))
          (clyc-asserted-more-specifically-proofs sentence)
          (when (clyc-asserted-as-or-more-specifically? sentence)
            (list (list sentence)))))))

;; [Clyc] 2026-12-29 (answers test amsfam, assertcount-test.sh isasweep1). For
;; a predicate other than #$isa and #$genls the assumption had been "holds
;; without being asserted itself". The server's answers say otherwise, as
;; does the predicate's comment: there must be an asserted fact that is the
;; sentence or a more specific one. (#$arg1Isa #$isa #$Thing), asserted as it
;; stands, is true; (#$resultIsa #$JuvenileFn #$Thing) is true by the
;; asserted (#$resultIsa #$JuvenileFn #$ExistingObjectType); and
;; (#$resultIsa F #$Collection) for a new #$CollectionDenotingFunction F,
;; which holds only through a #$relationAllInstance fact, is not. That last
;; one matters: it is the pragmatic requirement of the forward rule that
;; gives such a function its (#$resultIsa F #$Collection), which Clyc did
;; not derive.
(defun clyc-asserted-as-or-more-specifically? (sentence)
  (let* ((pred (formula-arg0 sentence))
         (args (formula-args sentence))
         (arg1 (first args)))
    (and (fort-p pred)
         (or (fort-p arg1) (nart-p arg1))
         (some (lambda (assertion)
                 (and (valid-assertion assertion)
                      (eq :true (assertion-truth assertion))
                      (asserted-assertion? assertion)
                      (let ((have (formula-args (gaf-formula assertion))))
                        (and (= (length have) (length args))
                             (every (lambda (mine theirs)
                                      (or (equal mine theirs)
                                          (and (fort-p mine) (fort-p theirs)
                                               (ignore-errors (collection? mine))
                                               (ignore-errors (collection? theirs))
                                               (ignore-errors (genls? mine theirs *mt*)))))
                                    (rest have) (rest args))))))
               (ignore-errors (gather-gaf-arg-index arg1 1 pred))))))

;; [Clyc] For #$isa and #$genls the server gives one proof for each asserted
;; fact with a more specific second argument: the assertion and the #$genls
;; link from its collection to the one asked about. The sentence itself,
;; asserted in a proper #$genlMt of the microtheory of the question, counts
;; too, with that #$genlMt link (forms test supfam).
(defun clyc-in-forward-rule? ()
  "Whether a forward rule is being propagated (its requirement is checked
with *WITHIN-FORWARD-INFERENCE?* off)."
  (declare (special *forward-inference-rule*))
  (and (boundp '*forward-inference-rule*) *forward-inference-rule* t))

(defun clyc-asserted-more-specifically-proofs (sentence)
  (destructuring-bind (pred term general) sentence
    (let ((query-mt *mt*)
          (proofs nil))
      (when (and (fort-p term) (fort-p general))
        (dolist (assertion (asserted-gafs-matching (list pred term (get-variable 0))))
          (let ((specific (gaf-arg assertion 2))
                (mt (assertion-mt assertion)))
            (cond ((equal specific general)
                   ;; strictly above: the core microtheories see each
                   ;; other, and between them the fact itself must not
                   ;; count. The forward rule that gives a function term
                   ;; the type of its argument (#$resultIsaArg) has the
                   ;; requirement "unless #$assertedMoreSpecifically", and
                   ;; it stopped firing for a term whose type was already
                   ;; asserted in #$UniversalVocabularyMt (steps test
                   ;; fwdnat 18 of 19, 2026-12-26).
                   ;; Not in forward inference either: there the
                   ;; requirement is asked in #$InferencePSC, where the
                   ;; server's query does count the fact (probe), yet its
                   ;; rule fires; in which microtheory it asks is not known.
                   (when (and (fort-p mt) (fort-p query-mt) (not (eq mt query-mt))
                              (or (not (clyc-in-forward-rule?))
                                  ;; 2026-12-29: it is asked in the
                                  ;; microtheory of the conclusion
                                  ;; (*CLYC-REQUIREMENT-CONCRETE-MT?*)
                                  (and (boundp '*clyc-requirement-concrete-mt?*)
                                       (symbol-value '*clyc-requirement-concrete-mt?*)))
                              (ignore-errors (genl-mt? query-mt mt))
                              (not (ignore-errors (genl-mt? mt query-mt))))
                     (push (list 'clyc-proof (list sentence)
                                 (list assertion
                                       (make-hl-support :genlmt (list #$genlMt query-mt mt))))
                           proofs)))
                  ((and (fort-p specific) (ignore-errors (genl? specific general)))
                   (push (list 'clyc-proof (list sentence)
                               (list assertion
                                     (make-hl-support :genls (list #$genls specific general))))
                         proofs))))))
      (nreverse proofs))))

;;; Nearest terms in the taxonomy

(defun maximal-collections (cols)
  "The members of COLS that have no proper genl in COLS."
  (remove-if (lambda (col)
               (some (lambda (other)
                       (and (not (eq other col))
                            (genl? col other)
                            (not (genl? other col))))
                     cols))
             cols))

(define-tuple-removal-module :removal-nearest-common-isa #$nearestCommonIsa
  (:fort :fort :anything)
  "(#$nearestCommonIsa <term> <term> <collection>)"
  "(#$nearestCommonIsa #$PlanetMars #$PlanetVenus ?X)"
  (asent)
  (destructuring-bind (a b &rest ignore) (formula-args asent)
    (declare (ignore ignore))
    (mapcar (lambda (col) (list a b col))
            (minimal-collections (intersection (all-isa a) (all-isa b))))))

(define-tuple-removal-module :removal-nearest-different-isa #$nearestDifferentIsa
  (:fort :fort :anything)
  "(#$nearestDifferentIsa <term> <term> <collection>): of the first and not of the second"
  "(#$nearestDifferentIsa #$PlanetMars #$PlanetJupiter ?X)"
  (asent)
  (destructuring-bind (a b &rest ignore) (formula-args asent)
    (declare (ignore ignore))
    (mapcar (lambda (col) (list a b col))
            (minimal-collections (set-difference (all-isa a) (all-isa b))))))

(define-tuple-removal-module :removal-nearest-common-genls #$nearestCommonGenls
  (:fort :fort :anything)
  "(#$nearestCommonGenls <collection> <collection> <collection>)"
  "(#$nearestCommonGenls #$GasGiant #$TerrestrialPlanet ?X)"
  (asent)
  (destructuring-bind (a b &rest ignore) (formula-args asent)
    (declare (ignore ignore))
    ;; [Clyc] supports as on the server (sampsup3, supfam): that no
    ;; collection lies between, and the two #$genls links
    (mapcar (lambda (col)
              (list 'clyc-proof (list a b col)
                    (list (make-hl-support
                           :code
                           (list #$unknownSentence
                                 (list #$thereExists '?col
                                       (list #$and
                                             (list #$different '?col col)
                                             (list #$genls '?col col)
                                             (list #$genls a '?col)
                                             (list #$genls b '?col)))))
                          (make-hl-support :genls (list #$genls a col))
                          (make-hl-support :genls (list #$genls b col)))))
            (minimal-collections (intersection (adjoin a (all-genls a)) (adjoin b (all-genls b)))))))

(define-tuple-removal-module :removal-nearest-different-genls #$nearestDifferentGenls
  (:fort :fort :anything)
  "(#$nearestDifferentGenls <collection> <collection> <collection>)"
  "(#$nearestDifferentGenls #$GasGiant #$TerrestrialPlanet ?X)"
  (asent)
  (destructuring-bind (a b &rest ignore) (formula-args asent)
    (declare (ignore ignore))
    (mapcar (lambda (col) (list a b col))
            (minimal-collections (set-difference (remove a (all-genls a))
                                                 (adjoin b (all-genls b)))))))

(define-tuple-removal-module :removal-nearest-common-specs #$nearestCommonSpecs
  (:fort :fort :anything)
  "(#$nearestCommonSpecs <collection> <collection> <collection>)"
  "(#$nearestCommonSpecs #$Planet #$RoundObject ?X)"
  (asent)
  (destructuring-bind (a b &rest ignore) (formula-args asent)
    (declare (ignore ignore))
    (mapcar (lambda (col) (list a b col))
            (maximal-collections (intersection (adjoin a (all-specs a)) (adjoin b (all-specs b)))))))

(defun nearest-by (values more-general?)
  "The members of VALUES with none of the others below them."
  (remove-if (lambda (value)
               (some (lambda (other)
                       (and (not (eq other value))
                            (funcall more-general? other value)
                            (not (funcall more-general? value other))))
                     values))
             values))

(define-tuple-removal-module :removal-nearest-genl-mt #$nearestGenlMt (:fort :anything)
  "(#$nearestGenlMt <microtheory> <microtheory>)"
  "(#$nearestGenlMt #$UniverseDataMt ?X)"
  (asent)
  (let ((mt (formula-arg asent 1))
        (*mt* #$EverythingPSC)
        (*relevant-mt-function* #'relevant-mt-is-everything))
    (mapcar (lambda (genl) (list mt genl))
            (nearest-by (remove mt (pred-values mt #$genlMt 1 2)) #'genl-mt?))))

(define-tuple-removal-module :removal-nearest-genl-preds #$nearestGenlPreds (:fort :anything)
  "(#$nearestGenlPreds <predicate> <predicate>)"
  "(#$nearestGenlPreds #$wife ?X)"
  (asent)
  ;; [Clyc] in the microtheory of the question, not in all (metamt)
  (let ((pred (formula-arg asent 1)))
    (mapcar (lambda (genl) (list pred genl))
            (nearest-by (remove pred (pred-values pred #$genlPreds 1 2)) #'genl-predicate?))))

;; [Clyc] The four #$nearest... predicates asked from the other end,
;; (#$nearestGenls ?X #$Dog): the terms with a stored link to the given one
;; that have it among their nearest (answers-test.sh nearrev).
(defun nearest-children (parent link-pred nearest-fn)
  (let ((candidates (remove-duplicates
                     (remove parent (ignore-errors (pred-values parent link-pred 2 1))))))
    (when (<= (length candidates) 30000)
      (remove-if-not (lambda (child)
                       (and (fort-p child)
                            (member parent (ignore-errors (funcall nearest-fn child)))))
                     candidates))))

(define-tuple-removal-module :removal-nearest-isa-instances #$nearestIsa (:not-fully-bound :fort)
  "(#$nearestIsa <variable> <collection>)"
  "(#$nearestIsa ?X #$GasGiant)"
  (asent)
  (let ((col (formula-arg asent 2)))
    (mapcar (lambda (child) (list child col))
            ;; every term with a stored #$isa link: the server does not
            ;; leave out one that is also in a spec of the collection
            (nearest-children col #$isa (lambda (term) (declare (ignore term)) (list col))))))

(define-tuple-removal-module :removal-nearest-genls-specs #$nearestGenls (:not-fully-bound :fort)
  "(#$nearestGenls <variable> <collection>)"
  "(#$nearestGenls ?X #$CanisGenus)"
  (asent)
  (let ((col (formula-arg asent 2)))
    (mapcar (lambda (child) (list child col))
            (nearest-children col #$genls
                              (lambda (spec)
                                (minimal-collections (remove spec (asserted-genls spec))))))))

(define-tuple-removal-module :removal-nearest-genl-mt-specs #$nearestGenlMt (:not-fully-bound :fort)
  "(#$nearestGenlMt <variable> <microtheory>)"
  "(#$nearestGenlMt ?X #$HumanActivitiesMt)"
  (asent)
  (let ((mt (formula-arg asent 2))
        (*mt* #$EverythingPSC)
        (*relevant-mt-function* #'relevant-mt-is-everything))
    (mapcar (lambda (child) (list child mt))
            ;; none with another microtheory in between; everything is
            ;; below #$BaseKB, so there any other genlMt of the child is
            (nearest-children mt #$genlMt
                              (lambda (spec)
                                (unless (some (lambda (between)
                                                (and (not (eq between spec))
                                                     (not (eq between mt))
                                                     (or (eq mt #$BaseKB) (genl-mt? between mt))
                                                     (not (genl-mt? mt between))))
                                              (pred-values spec #$genlMt 1 2))
                                  (list mt)))))))

(define-tuple-removal-module :removal-nearest-genl-preds-specs #$nearestGenlPreds (:not-fully-bound :fort)
  "(#$nearestGenlPreds <variable> <predicate>)"
  "(#$nearestGenlPreds ?X #$spouse)"
  (asent)
  (let ((pred (formula-arg asent 2)))
    (mapcar (lambda (child) (list child pred))
            ;; none with a predicate in between, however that one is linked
            (nearest-children pred #$genlPreds
                              (lambda (spec)
                                (unless (some (lambda (between)
                                                (and (not (eq between spec))
                                                     (not (eq between pred))
                                                     (genl-predicate? between pred)
                                                     (not (genl-predicate? pred between))
                                                     (not (genl-predicate? between spec))))
                                              (ignore-errors (all-genl-predicates spec)))
                                  (list pred)))))))

;; ASSUMPTION: the count is of every instance, asserted or inherited.
(define-tuple-removal-module :removal-extent-cardinality #$extentCardinality (:fort :anything)
  "(#$extentCardinality <collection> <number of instances>)"
  "(#$extentCardinality #$GasGiant ?N)"
  (asent)
  (let ((col (formula-arg asent 1)))
    (when (and (collection? col)
               ;; [Clyc] a collection given by a condition has its own module
               (not (and (nart-p col)
                         (eq (first (nart-el-formula col)) #$TheCollectionOf))))
      (list (list col (length (all-instances col)))))))

;; [Clyc] NEW 2026-12-29 (steps test cardfam, where the counts themselves
;; agreed in three microtheories and after changes): the server answers
;; (#$not (#$extentCardinality COL 99)) for a collection that has another
;; number of instances.
(defun removal-not-extent-cardinality-expand (asent &optional sense)
  (declare (ignore sense))
  (let ((col (formula-arg asent 1))
        (number (formula-arg asent 2)))
    (when (and (fort-p col)
               (collection? col)
               (integerp number)
               (not (and (nart-p col)
                         (eq (first (nart-el-formula col)) #$TheCollectionOf)))
               (/= number (length (all-instances col))))
      (removal-add-node (make-hl-support :opaque (list #$not asent)))))
  nil)

(toplevel
  (inference-removal-module :removal-not-extent-cardinality
    (list :sense :neg :predicate #$extentCardinality
          :required-pattern (list #$extentCardinality :fort :fully-bound)
          :cost-expression '*clyc-core-module-cost*
          :expand 'removal-not-extent-cardinality-expand
          :documentation "(#$not (#$extentCardinality <collection> <number>))"
          :example "(#$not (#$extentCardinality #$GasGiant 99))")))

;; [Clyc] 2026-12-29 (answers test emptyset): the empty set, as the server
;; has it: no elements, a subset of every written-out set.
(define-tuple-removal-module :removal-extent-cardinality-of-the-empty-set #$extentCardinality
  (#$TheEmptySet :anything)
  "(#$extentCardinality #$TheEmptySet <number>)"
  "(#$extentCardinality #$TheEmptySet ?N)"
  (asent)
  (list (list (formula-arg asent 1) 0)))

(define-tuple-removal-module :removal-the-empty-set-subset-of #$subsetOf
  (#$TheEmptySet (cons #$TheSet :fully-bound))
  "(#$subsetOf #$TheEmptySet (#$TheSet ...))"
  "(#$subsetOf #$TheEmptySet (#$TheSet #$Dog))"
  (asent)
  (list (formula-args asent)))

;; [Clyc] With its collection open the literal can do nothing, and a join
;; must bind the collection first: (#$and (#$genls ?C COL)
;; (#$extentCardinality ?C ?N)) gave nothing (steps-test.sh aggscen).
(inference-preference-module
 :extent-cardinality-delay-until-bound
 (list :sense :pos :predicate #$extentCardinality
       :required-pattern (list #$extentCardinality :not-fully-bound :anything)
       :preference-level :grossly-dispreferred))

(define-tuple-removal-module :removal-extent-cardinality-of-set #$extentCardinality
  ((cons #$TheSetOf :fully-bound) :anything)
  "(#$extentCardinality (#$TheSetOf <variable> <sentence>) <number of elements>)"
  "(#$extentCardinality (#$TheSetOf ?X (#$isa ?X #$GasGiant)) ?N)"
  (asent)
  (let ((set (formula-arg asent 1)))
    (list (list set (length (the-set-of-elements-by-query set *mt*))))))

;; [Clyc] a written-out set has as many as it has different elements (setfam)
(define-tuple-removal-module :removal-extent-cardinality-of-the-set #$extentCardinality
  ((cons #$TheSet :fully-bound) :anything)
  "(#$extentCardinality (#$TheSet <term> ...) <number of elements>)"
  "(#$extentCardinality (#$TheSet #$PlanetMars #$PlanetVenus) ?N)"
  (asent)
  (let ((set (formula-arg asent 1)))
    (list (list set (length (remove-duplicates (rest set) :test #'equal))))))

(define-tuple-removal-module :removal-extent-cardinality-of-collection-of #$extentCardinality
  (:fully-bound :anything)
  "(#$extentCardinality (#$TheCollectionOf <variable> <sentence>) <number of instances>)"
  "(#$extentCardinality (#$TheCollectionOf ?X (#$isa ?X #$GasGiant)) ?N)"
  (asent)
  (let* ((set (formula-arg asent 1))
         (formula (if (nart-p set) (nart-el-formula set) set)))
    (when (and (consp formula) (eq (first formula) #$TheCollectionOf))
      (list (list set (length (the-set-of-elements-by-query formula *mt*)))))))

;;; [Clyc] NEW 2026-12-29. The length of a stretch of the calendar. The
;;; server answers (#$duration <date> ?D) with a :TIME support in
;;; #$UniversalVocabularyMt (its module is not in LarKC); Clyc answered
;;; nothing. Written from 49 of its answers (answers test durfam):
;;;   - a calendar term is one of its own unit: (#$YearFn 2001) is
;;;     (#$YearsDuration 1), a month (#$MonthsDuration 1), and so for days,
;;;     hours, minutes, seconds, quarters, decades and centuries;
;;;   - (#$TimeIntervalInclusiveFn A B) of two terms of one unit counts from
;;;     A to B with both, #$TimeIntervalBetweenFn what lies between them;
;;;   - with the length given in another unit the sentence is true when it
;;;     is the same exactly: 2001 is 365 days, 12 months and 8760 hours and
;;;     not 52 weeks; February 2000 is 29 days; the number or the unit may be
;;;     open;
;;;   - an interval open at an end, #$Always-TimeInterval and #$Now have none.
(defun clyc-duration-units ()
  "((UNIT KIND SIZE) ...): KIND :seconds or :months, SIZE in that."
  (list (list #$SecondsDuration :seconds 1) (list #$MinutesDuration :seconds 60)
        (list #$HoursDuration :seconds 3600) (list #$DaysDuration :seconds 86400)
        (list #$WeeksDuration :seconds 604800)
        (list #$MonthsDuration :months 1) (list #$QuartersDuration :months 3)
        (list #$YearsDuration :months 12) (list #$DecadesDuration :months 120)
        (list #$CenturiesDuration :months 1200)))

(defun clyc-duration-unit-of-function (functor)
  (cond ((eq functor #$YearFn) #$YearsDuration) ((eq functor #$MonthFn) #$MonthsDuration)
        ((eq functor #$DayFn) #$DaysDuration) ((eq functor #$HourFn) #$HoursDuration)
        ((eq functor #$MinuteFn) #$MinutesDuration) ((eq functor #$SecondFn) #$SecondsDuration)
        ((eq functor #$QuarterFn) #$QuartersDuration) ((eq functor #$DecadeFn) #$DecadesDuration)
        ((eq functor #$CenturyFn) #$CenturiesDuration)))

(defun clyc-duration-whole-months (start end)
  "The number of calendar months from START to END, both in seconds, when both
are the first second of a month; else NIL."
  (flet ((month-index (seconds)
           (destructuring-bind (year month day hour minute second) (date-from-seconds seconds 6)
             (and (= day 1) (= hour 0) (= minute 0) (= second 0)
                  (+ (* 12 year) month)))))
    (let ((a (month-index start)) (b (month-index end)))
      (and a b (- b a)))))

(defun clyc-duration-in-unit (start end unit)
  "The whole number of UNITs from START to END, or NIL when it is not whole."
  (let ((entry (assoc unit (clyc-duration-units))))
    (when entry
      (destructuring-bind (kind size) (rest entry)
        (let ((amount (if (eq kind :seconds)
                          (- end start)
                          (clyc-duration-whole-months start end))))
          (when (and amount (plusp amount))
            (multiple-value-bind (count rest) (floor amount size)
              (and (zerop rest) (plusp count) count))))))))

(defun clyc-duration-own-unit (term)
  "The unit a calendar term is counted in: that of its function, or of both
ends of an interval made from two terms of one function."
  (let ((term (nart-expand term)))
    (when (and (consp term) (proper-list-p term))
      (if (and (member (first term) (list #$TimeIntervalInclusiveFn #$TimeIntervalBetweenFn))
               (= 3 (length term)))
          (let ((a (nart-expand (second term))) (b (nart-expand (third term))))
            (and (consp a) (consp b) (eq (first a) (first b))
                 (clyc-duration-unit-of-function (first a))))
          (clyc-duration-unit-of-function (first term))))))

(define-tuple-removal-module :removal-duration-of-calendar-interval #$duration
  (:fully-bound :anything)
  "(#$duration <date or interval of dates> <length>)"
  "(#$duration (#$YearFn 2001) ?D)"
  (asent)
  (let ((date (formula-arg asent 1))
        (length (nart-expand (formula-arg asent 2))))
    (multiple-value-bind (start end) (ignore-errors (time-interval-bounds date))
      (when (and (integerp start) (integerp end)
                 (< (abs start) *time-interval-infinity*)
                 (< (abs end) *time-interval-infinity*)
                 (< start end))
        (flet ((tuple (unit)
                 (let ((count (and unit (clyc-duration-in-unit start end unit))))
                   (and count (list (list date (list unit count)))))))
          (cond ((not (consp length))
                 ;; open: in the term's own unit
                 (and (not (fully-bound-p length))
                      (tuple (clyc-duration-own-unit date))))
                ((and (proper-list-p length) (= 2 (length length)))
                 (cond ((fort-p (first length)) (tuple (first length)))
                       ((fully-bound-p (first length)) nil)
                       ((fully-bound-p (second length))
                        ;; the unit open, the number given
                        (loop for entry in (clyc-duration-units)
                              append (tuple (first entry))))
                       (t (tuple (clyc-duration-own-unit date)))))))))))

;;; #$isa of a term that is not a constant or NART. A number or string is
;;; tested with the collection's defn function; a function term has the result
;;; types of its function.

;; [Clyc] 2026-12-28: the pattern leaves a FORT out. It applied to
;; (#$isa #$KevinKilner ?X) too, answered nothing there and cost 2 (the
;; server has no such tactic, tacs-sweep.sh tqt).
(define-tuple-removal-module :removal-isa-non-fort #$isa ('(:and :fully-bound (:not :fort)) :anything)
  "(#$isa <number, string or unreified function term> <collection>)"
  "(#$isa 5 #$PositiveInteger)"
  (asent)
  (let ((term (formula-arg asent 1))
        (col (formula-arg asent 2)))
    (cond ((fort-p term) nil)
          ((fort-p col)
           (when (or (and (consp term) (member col (naut-all-isa term)))
                     (ignore-errors (quiet-has-type? term col)))
             (list (list term col))))
          ((consp term)
           (mapcar (lambda (genl) (list term genl)) (naut-all-isa term))))))

;;; Facts stated about every instance of a collection:
;;;   (#$relationAllInstance P COL V)   (P x V) for every x in COL
;;;   (#$relationInstanceAll P V COL)   (P V x) for every x in COL
;;;   (#$relationAllExists P COL1 COL2) for every x in COL1 some y in COL2 has
;;;                                     (P x y); the answer for y is the term
;;;                                     (#$RelationAllExistsFn x P COL1 COL2)
;;;   (#$relationExistsAll P COL1 COL2) the same the other way round, with
;;;                                     (#$RelationExistsAllFn y P COL1 COL2)
;;; The server answers a literal (P a ?X) from these; (#$arityMax
;;; #$Kroon-Estonia ?X) is 2 because every #$UnitOfMeasure has that.

;; *RELATION-ALL-EXISTS-RULE* is the ported one
;; (removal-modules-relation-all-exists.lisp), the same sentence the server names.
(defun relation-type-gafs (pred meta-pred)
  (ignore-errors (gather-gaf-arg-index pred 1 meta-pred)))

(defun removal-relation-type-required (asent &optional sense)
  (declare (ignore sense))
  (let ((pred (atomic-sentence-predicate asent)))
    (and (fort-p pred)
         ;; a predicate answered by its own code alone gets no unnamed
         ;; value, and neither does #$constantID on the server, though
         ;; #$arity does
         (not (solely-specific-removal-module-predicate? pred))
         (not (eq pred #$constantID))
         (= 2 (length (atomic-sentence-args asent)))
         ;; [Clyc] with neither argument given the server uses the asserted
         ;; facts only: (#$collectionConventionMt ?X ?Y) gives the 184
         ;; assertions there, and 1,376 once the microtheory is given.
         (or (fully-bound-p (atomic-sentence-arg1 asent))
             (fully-bound-p (atomic-sentence-arg2 asent)))
         (or (relation-type-gafs pred #$relationAllInstance)
             (relation-type-gafs pred #$relationInstanceAll)
             (relation-type-gafs pred #$relationAllExists)
             (relation-type-gafs pred #$relationExistsAll))
         ;; [Clyc] 2026-12-28: and one of those facts has to fit the argument
         ;; that is given. (#$arg1Isa ?X #$Animal) has no such tactic on the
         ;; server (no (#$relationAllInstance #$arg1Isa COL #$Animal));
         ;; (#$collectionConventionMt ?X #$UniversalVocabularyMt) has one
         ;; (tacs-sweep.sh tqp).
         (removal-relation-type-some-fact-fits? pred (atomic-sentence-arg1 asent)
                                                (atomic-sentence-arg2 asent))
         t)))

(defun removal-relation-type-some-fact-fits? (pred arg1 arg2)
  (let ((bound-1? (fully-bound-p arg1))
        (bound-2? (fully-bound-p arg2)))
    (flet ((unnamed? (term function)
             (let ((formula (cond ((nart-p term) (nart-el-formula term))
                                  ((consp term) term))))
               (and formula (eq (first formula) function)))))
      (or (and bound-1? bound-2?)
          ;; (pred <instance> VALUE) from (relationAllInstance pred COL VALUE)
          (some (lambda (assertion)
                  (or bound-1?
                      (term-unify arg2 (fourth (gaf-formula assertion)) t t)))
                (relation-type-gafs pred #$relationAllInstance))
          ;; (pred VALUE <instance>) from (relationInstanceAll pred VALUE COL)
          (some (lambda (assertion)
                  (or bound-2?
                      (term-unify arg1 (third (gaf-formula assertion)) t t)))
                (relation-type-gafs pred #$relationInstanceAll))
          ;; (pred <instance> <unnamed thing>) from #$relationAllExists
          (and (relation-type-gafs pred #$relationAllExists)
               (or bound-1? (unnamed? arg2 #$RelationAllExistsFn)))
          ;; (pred <unnamed thing> <instance>) from #$relationExistsAll
          (and (relation-type-gafs pred #$relationExistsAll)
               (or bound-2? (unnamed? arg1 #$RelationExistsAllFn)))))))

(defun clyc-unnamed-things-allowed? ()
  "May a rule macro module answer with a function term for an unnamed thing?"
  (and (not (within-forward-inference?))
       (current-query-allows-new-terms?)))

(defun removal-relation-type-expand (asent &optional sense)
  (declare (ignore sense))
  (let* ((pred (atomic-sentence-predicate asent))
         (arg1 (atomic-sentence-arg1 asent))
         (arg2 (atomic-sentence-arg2 asent))
         (bound-1? (fully-bound-p arg1))
         (bound-2? (fully-bound-p arg2))
         (tuples nil))
    (flet ((instance? (term col)
             (and (fort-p col)
                  (if (fort-p term)
                      (isa? term col)
                      (ignore-errors (quiet-has-type? term col)))))
           (instances (col)
             (and (fort-p col) (all-instances col))))
      ;; every instance has the value
      (dolist (assertion (relation-type-gafs pred #$relationAllInstance))
        (destructuring-bind (col value) (cddr (gaf-formula assertion))
          (cond ((and bound-1? (fort-p arg1) (fort-p col) (instance? arg1 col))
                 ;; [Clyc] 2026-12-26: supported as on the server: the
                 ;; #$relationAllInstance fact, an :isa support and the
                 ;; :code rule ((#$resultIsa F #$Collection) for a
                 ;; #$CollectionDenotingFunction, steps test sampnart).
                 (let ((v-bindings (term-unify (list arg1 arg2) (list arg1 value) t t)))
                   (when v-bindings
                     ;; the rule before the :isa support, as the server
                     ;; lists them (forms test sampsup)
                     (removal-add-node
                      assertion v-bindings
                      (list (make-hl-support :code *relation-all-instance-rule*
                                             #$BaseKB :true-mon)
                            (make-hl-support :isa (list #$isa arg1 col)))))))
                (bound-1? (when (instance? arg1 col) (push (list arg1 value) tuples)))
                ((term-unify arg2 value t t)
                 ;; [Clyc] the first argument open: every instance, with the
                 ;; same three supports (they were one :opaque support)
                 (dolist (instance (instances col))
                   (let ((v-bindings (term-unify (list arg1 arg2) (list instance value) t t)))
                     (if (and v-bindings (fort-p instance) (fort-p col))
                         (removal-add-node
                          assertion v-bindings
                          (list (make-hl-support :code *relation-all-instance-rule*
                                                 #$BaseKB :true-mon)
                                (make-hl-support :isa (list #$isa instance col))))
                         (push (list instance value) tuples))))))))
      (dolist (assertion (relation-type-gafs pred #$relationInstanceAll))
        (destructuring-bind (value col) (cddr (gaf-formula assertion))
          (cond (bound-2? (when (instance? arg2 col) (push (list value arg2) tuples)))
                ((term-unify arg1 value t t)
                 (dolist (instance (instances col)) (push (list value instance) tuples))))))
      ;; some unnamed thing has the value
      ;; [Clyc] 2026-12-28: only where the question allows new terms, as the
      ;; original's unify modules require (REMOVAL-RELATION-ALL-EXISTS-REQUIRED
      ;; with REQUIRE-NEW-TERMS-ALLOWED?). Forward inference does not: with
      ;; (relationAllExists r0 c0 c0) and a forward rule from (r0 ?X ?Y) the
      ;; server concludes nothing about the unnamed thing, Clyc did (steps
      ;; test tna2).
      ;; (The forward problem store is made without the property, so the
      ;; store says yes; forward inference is asked about directly.)
      (when (and bound-1? (not bound-2?) (clyc-unnamed-things-allowed?))
        (dolist (assertion (relation-type-gafs pred #$relationAllExists))
          (destructuring-bind (col-1 col-2) (cddr (gaf-formula assertion))
            (when (instance? arg1 col-1)
              (let* ((value (list #$RelationAllExistsFn arg1 pred col-1 col-2))
                     (v-bindings (and (fort-p arg1) (fort-p col-1)
                                      (term-unify (list arg1 arg2) (list arg1 value) t t))))
                ;; [Clyc] 2026-12-26: supported as on the server (forms
                ;; test andsup): the fact, the :code rule and the :isa link
                (if v-bindings
                    (removal-add-node
                     assertion v-bindings
                     (list (make-hl-support :code *relation-all-exists-rule* #$BaseKB :true-mon)
                           (make-hl-support :isa (list #$isa arg1 col-1))))
                    (push (list arg1 value) tuples)))))))
      (when (and bound-2? (not bound-1?) (clyc-unnamed-things-allowed?))
        (dolist (assertion (relation-type-gafs pred #$relationExistsAll))
          (destructuring-bind (col-1 col-2) (cddr (gaf-formula assertion))
            (when (instance? arg2 col-2)
              (push (list (list #$RelationExistsAllFn arg2 pred col-1 col-2) arg2) tuples))))))
    (removal-add-tuples asent (nreverse tuples))))

;; A term is always given (see the required function), so the cost is small
;; when the term is the instance. [Clyc] 2026-12-26: with the instance place
;; open every instance of the collection is an answer, and the cost is their
;; number: the server keeps the proof by a stored fact where an answer has
;; that and this one (forms test rulesup2, #$collectionConventionMt), so its
;; lookup runs first; at a constant small cost this module ran first.
(defun clyc-relation-type-completeness (asent)
  (if (tree-find-if (lambda (x)
                      (member x (list #$RelationAllExistsFn #$RelationExistsAllFn
                                      #$RelationInstanceExistsFn #$RelationExistsInstanceFn)))
                    asent)
      :grossly-incomplete
      :incomplete))

(defun removal-relation-type-cost (asent &optional sense)
  (declare (ignore sense))
  (let* ((pred (atomic-sentence-predicate asent))
         (arg1 (atomic-sentence-arg1 asent))
         (arg2 (atomic-sentence-arg2 asent))
         (cost 0))
    (flet ((instances-of (col)
             (if (fort-p col)
                 (or (ignore-errors (instance-cardinality col)) 0)
                 0)))
      (unless (fully-bound-p arg1)
        (dolist (assertion (relation-type-gafs pred #$relationAllInstance))
          (destructuring-bind (col value) (cddr (gaf-formula assertion))
            (when (term-unify arg2 value t t)
              (incf cost (instances-of col))))))
      (unless (fully-bound-p arg2)
        (dolist (assertion (relation-type-gafs pred #$relationInstanceAll))
          (destructuring-bind (value col) (cddr (gaf-formula assertion))
            (when (term-unify arg1 value t t)
              (incf cost (instances-of col))))))
      ;; [Clyc] 2026-12-28: with the instance given, one for each fact to
      ;; try: (#$arg2Isa <predicate> ?X) costs 3 on the server, and
      ;; #$arg2Isa has three #$relationAllInstance facts (tacs-sweep.sh tqt).
      (let ((checks (+ (if (and (fully-bound-p arg1) (not (fully-bound-p arg2)))
                           (length (relation-type-gafs pred #$relationAllInstance))
                           0)
                       (if (and (fully-bound-p arg2) (not (fully-bound-p arg1)))
                           (length (relation-type-gafs pred #$relationInstanceAll))
                           0))))
        (cond
          ;; a closed sentence costs an expensive check, as the server's
          ;; REMOVAL-RELATION-ALL-INSTANCE-CHECK (productivity 150)
          ((fully-bound-p asent) *expensive-hl-module-check-cost*)
          ;; (2 at least: one such fact costs 2 there, #$arityMin,
          ;; #$definingMt, #$collectionConventionMt; three cost 3)
          ((and (zerop cost) (plusp checks)) (max 2 checks))
          (t (max cost *clyc-core-module-cost*)))))))

(toplevel
  (inference-removal-module :removal-relation-type
    (list :sense :pos
          :required-pattern '(:fort :anything :anything)
          :required 'removal-relation-type-required
          :cost 'removal-relation-type-cost
          ;; [Clyc] 2026-12-28: grossly incomplete for a literal about an
          ;; unnamed thing, as the server's tactics for it are
          :completeness-pattern '(:call clyc-relation-type-completeness :input)
          :expand 'removal-relation-type-expand
          :documentation "(<predicate> <term> <variable>), either way round, from what is
stated of every instance of a collection the term belongs to"
          :example "(#$arityMax #$Kroon-Estonia ?X)")))

;; [Clyc] NEW 2026-12-28. A predicate that has #$relationInstanceAll or
;; #$relationAllInstance facts is not listed in full with both arguments
;; open (neither system gives the pairs those facts imply then: with
;; (relationInstanceAll r1 d c0), (r1 ?X ?Y) has the stored pairs only and
;; (r1 d ?Y) the instances of c0 as well). So an order that starts from the
;; open literal loses answers, and the server starts elsewhere: in
;; (and (isa ?X c0) (p3 ?Y) (r1 ?X ?Y)) its store has the instances of c0
;; listed and (r1 d ?Y) asked for each (probe tn5s). The original has the
;; same preference for #$relationAllExists (RELATION-ALL-EXISTS-POS-PREFERENCE:
;; both open, :dispreferred).
;; [Clyc] 2026-12-28, later: only where the argument the fact speaks of in
;; general can still get bound. The server's tactics (probes tn5A, tn5B, with
;; (relationInstanceAll r1 d c0)): beside (p3 ?Y), (r1 ?X ?Y) is DISPREFERRED;
;; beside (p3 ?X) it is PREFERRED.
(defun clyc-relation-type-pos-preference (asent bindable-vars strategic-context)
  (declare (ignore strategic-context))
  (let ((pred (atomic-sentence-predicate asent)))
    (when (and (fort-p pred)
               (formula-matches-pattern asent '(:fully-bound :not-fully-bound :not-fully-bound))
               (or (and (member (atomic-sentence-arg2 asent) bindable-vars)
                        (relation-type-gafs pred #$relationInstanceAll))
                   (and (member (atomic-sentence-arg1 asent) bindable-vars)
                        (relation-type-gafs pred #$relationAllInstance))))
      :dispreferred)))

(toplevel
  (inference-preference-module :relation-type-pos
    (list :sense :pos
          :required-pattern '(:fully-bound :anything :anything)
          :preference 'clyc-relation-type-pos-preference)))

;;; #$definingTimeUnit. Its eleven assertions have direction :CODE, which
;;; lookups pass over, yet the server answers from them; so does this.

(define-tuple-removal-module :removal-defining-time-unit #$definingTimeUnit (:anything :anything)
  "(#$definingTimeUnit <calendar unit> <duration unit>)"
  "(#$definingTimeUnit #$CalendarMillennium ?X)"
  (asent)
  ;; with both arguments open the server gives nothing
  (when (or (fully-bound-p (formula-arg asent 1))
            (fully-bound-p (formula-arg asent 2)))
    ;; [Clyc] the support is the assertion, as on the server (rulesup)
    (mapcar (lambda (assertion)
              (clyc-assertion-proof (rest (gaf-formula assertion)) assertion))
            (gather-predicate-extent-index (atomic-sentence-predicate asent)))))

;; The server also denies a closed one that is not among them (the other
;; strictly functional predicates asked, #$rewriteOf and #$definingMt, it
;; does not deny: answers-test.sh negs).
(defun removal-defining-time-unit-neg-expand (asent &optional sense)
  (declare (ignore sense))
  (unless (member (formula-args asent)
                  (mapcar (lambda (assertion) (rest (gaf-formula assertion)))
                          (gather-predicate-extent-index #$definingTimeUnit))
                  :test #'equal)
    (removal-add-node (make-hl-support :opaque (list #$not asent))))
  nil)

(toplevel
  (inference-removal-module :removal-defining-time-unit-neg
    (list :sense :neg :predicate #$definingTimeUnit
          :required-pattern (list #$definingTimeUnit :fully-bound :fully-bound)
          :cost-expression '*clyc-core-module-cost*
          :expand 'removal-defining-time-unit-neg-expand
          :documentation "(#$not (#$definingTimeUnit <calendar unit> <duration unit>))"
          :example "(#$not (#$definingTimeUnit #$CalendarDay #$YearsDuration))")))

;;; #$elementOf with a collection: its instances.

(defun removal-element-of-collection-expand (asent &optional sense)
  (declare (ignore sense))
  (let ((col (formula-arg asent 2)))
    (when (and (fort-p col) (collection? col))
      (dolist (result (removal-recursive-ask (list #$isa (formula-arg asent 1) col) *mt*))
        (destructuring-bind (v-bindings supports) result
          ;; [Clyc] one :isa support with the sentence as asked, as the
          ;; server gives it (forms test sampsup3); it was an :opaque
          ;; support with the supports of the #$isa beside it
          (progn supports
                 (removal-add-node (make-hl-support :isa (subst-bindings v-bindings asent))
                                   v-bindings))))))
  nil)

(toplevel
  (inference-removal-module :removal-element-of-collection
    (list :sense :pos :predicate #$elementOf
          :required-pattern (list #$elementOf :anything :fort)
          :cost-expression '*clyc-core-module-cost*
          :expand 'removal-element-of-collection-expand
          :documentation "(#$elementOf <term> <collection>)"
          :example "(#$elementOf #$PlanetMars #$Planet)"))
  ;; [Clyc] 2026-12-28: the elements of a collection are not listed (the
  ;; server gives none for (elementOf ?X Collection)), so the literal waits
  ;; for its first argument: (and (elementOf ?B (TheSet Dog)) (elementOf ?B
  ;; Collection)) is true of Dog on the server.
  (inference-preference-module :element-of-collection-delay-until-bound
    (list :sense :pos
          :predicate #$elementOf
          ;; (a set that is no collection has its stored elements listed:
          ;; (elementOf ?X S) with S a #$Set-Mathematical, probe hk)
          :required-pattern (list #$elementOf :not-fully-bound '(:and :fort (:test collection?)))
          :preference-level :disallowed)))

(toplevel
  ;; [Clyc] 2026-12-28: #$negationPreds and #$negationInverse with an open
  ;; argument are listed last. The lists are not all the closed question
  ;; proves ((#$negationInverse #$nodeInSystem ?X) gives #$pointInSystem and
  ;; (#$negationInverse #$nodeInSystem #$nodeInSystem) is true), and the
  ;; server starts (and (elInverse ?W ?X) (negationPreds ?X greaterThan))
  ;; from #$elInverse and (and (negationInverse nodeInSystem ?X) (equals ?X
  ;; nodeInSystem)) from #$equals, checking the other literal closed (its
  ;; stores, probes kb1 and kb2), where Clyc joined the two lists.
  (dolist (pred (list #$negationPreds #$negationInverse))
    (dolist (pattern (list (list pred :fully-bound :not-fully-bound)
                           (list pred :not-fully-bound :fully-bound)))
      (inference-preference-module
       (intern (format nil "~a-~a-LISTED-LAST" (string-upcase (constant-name pred))
                       (if (eq (second pattern) :fully-bound) "ARG2" "ARG1"))
               :keyword)
       (list :sense :pos
             :predicate pred
             :required-pattern pattern
             :preference-level :grossly-dispreferred)))))

;; [Clyc] NEW 2026-12-28. With both arguments open these predicates have no
;; removal tactic at all on the server (tacs-sweep.sh tqs: the single literal
;; (#$disjointWith ?A ?B) has none there, and beside another literal its
;; join-ordered tactic and the join are DISALLOWED), so a conjunction always
;; starts from the other literal. Clyc keeps its lookup for the literal asked
;; alone, where it answers with what is stored, and puts the literal off in
;; a conjunction the same way.
(toplevel
  (dolist (pred (list #$conceptuallyRelated #$cotemporal #$disjointWith #$equals #$expresses
                      #$genlInverse #$means #$negationInverse #$negationPreds
                      #$sentenceEquiv #$sentenceImplies #$temporalBoundsIdentical
                      #$temporalBoundsIntersect #$temporallyCooriginating
                      #$temporallyCoterminal #$temporallyDisjoint #$temporallyIntersects))
    (inference-preference-module
     (intern (format nil "~a-BOTH-OPEN-DISALLOWED" (string-upcase (constant-name pred))) :keyword)
     (append (list :sense :pos
                   :predicate pred
                   :required-pattern (list pred :not-fully-bound :not-fully-bound))
             ;; only #$genlInverse was seen GROSSLY-DISPREFERRED at rule depth
             ;; 1; #$negationPreds, #$negationInverse and #$conceptuallyRelated
             ;; are DISALLOWED there too
             (if (eq pred #$genlInverse)
                 (list :preference 'clyc-both-open-preference)
                 (list :preference-level :disallowed)))))
  ;; #$genlPreds is DISALLOWED there with both arguments open at rule depth 1
  ;; as well (tacs-sweep.sh tqr); here it was preferred, having no module to
  ;; say otherwise.
  (inference-preference-module :genlpreds-both-open-disallowed
    (list :sense :pos
          :predicate #$genlPreds
          :required-pattern (list #$genlPreds :not-fully-bound :not-fully-bound)
          :preference-level :disallowed)))

;; [Clyc] 2026-12-28: where rules may be used the server has the literal
;; GROSSLY-DISPREFERRED, not DISALLOWED ((#$genlInverse ?W ?X) beside another
;; literal at depth 1, tacs-sweep.sh tqr): it then has a tactic, the one that
;; looks for rules.
(defun clyc-both-open-preference (asent bindable-vars strategic-context)
  (declare (ignore asent bindable-vars))
  (let ((store (or (ignore-errors (currently-active-problem-store))
                   (and (strategy-p strategic-context)
                        (ignore-errors (strategy-problem-store strategic-context)))
                   (let ((inference (ignore-errors (current-controlling-inference))))
                     (and inference (ignore-errors (inference-problem-store inference)))))))
    (if (and store (ignore-errors (problem-store-transformation-allowed? store)))
        :grossly-dispreferred
        :disallowed)))

;;; (#$negationInverse P ?X), either way round: as for #$negationPreds, what is
;;; asserted for P or a more general predicate, and the negation predicates of
;;; the general inverses of P, less what is subsumed.

(defun inherited-negation-inverses (pred)
  (let ((values nil))
    (dolist (genl (adjoin pred (all-genl-predicates pred)))
      (dolist (value (append (pred-values genl #$negationInverse 1 2)
                             (pred-values genl #$negationInverse 2 1)))
        (pushnew value values)))
    ;; P(a,b) gives G(b,a) for a general inverse G of P, so a negation
    ;; predicate of G is a negation inverse of P. A symmetric P is among its
    ;; own general inverses.
    (dolist (genl (all-genl-inverses pred))
      (dolist (value (append (pred-values genl #$negationPreds 1 2)
                             (pred-values genl #$negationPreds 2 1)))
        (pushnew value values)))
    (remove-if (lambda (value)
                 (some (lambda (other)
                         (and (not (eq other value))
                              (fort-p value)
                              (genl-predicate? value other)))
                       values))
               values)))

(defun removal-negation-inverse-inherited-expand (asent &optional sense)
  (declare (ignore sense))
  (let* ((arg1 (atomic-sentence-arg1 asent))
         (arg2 (atomic-sentence-arg2 asent)))
    (cond ((and (fort-p arg1) (fort-p arg2))
           (when (some (lambda (value) (genl-predicate? arg2 value))
                       (inherited-negation-inverses arg1))
             (removal-add-node (make-hl-support :negationpreds (clyc-support-sentence-in-order :negationpreds asent)))))
          ((fort-p arg1)
           (removal-unify-and-add asent (inherited-negation-inverses arg1) 2 :negationpreds))
          ((fort-p arg2)
           (removal-unify-and-add asent (inherited-negation-inverses arg2) 1 :negationpreds))))
  nil)

;; [Clyc] NEW 2026-12-28. The costs of the modules that answer from the
;; predicate hierarchy, read from the server's tactics for some 50 literals
;; (tacs-sweep.sh tqm, tqt, tqp; notes/planner.md). They were a flat 2.
;; #$negationInverse and #$negationPreds with one predicate given: the
;; cardinality of its more general predicates (REMOVAL-MAX-NEGATIONINVERSE
;; and -NEGATIONPREDS: 0 for a predicate with none, 11 for
;; #$startsAfterEndingOf, 20 for #$hasMembers), and the tactic is grossly
;; incomplete; closed, a cheap check. #$genlInverse: the same cardinality
;; with the first given (REMOVAL-ALL-GENL-INVERSES), that of the more
;; specific ones with the second (REMOVAL-ALL-SPEC-INVERSES: 719 for
;; #$isLicensedBy). #$conceptuallyRelated: 40 and complete with the first
;; given, 20 and grossly incomplete with the second, 1 and complete closed.
(defun clyc-negation-pred-cost (asent &optional sense)
  (declare (ignore sense))
  (let ((arg1 (atomic-sentence-arg1 asent))
        (arg2 (atomic-sentence-arg2 asent)))
    (cond ((fully-bound-p asent) *hl-module-check-cost*)
          ((fort-p arg1) (or (ignore-errors (genl-cardinality arg1)) 0))
          ((fort-p arg2) (or (ignore-errors (genl-cardinality arg2)) 0))
          (t *clyc-core-module-cost*))))

(defun clyc-genl-inverse-cost (asent &optional sense)
  (declare (ignore sense))
  (let ((arg1 (atomic-sentence-arg1 asent))
        (arg2 (atomic-sentence-arg2 asent)))
    (cond ((fully-bound-p asent) *hl-module-check-cost*)
          ((fort-p arg1) (or (ignore-errors (genl-cardinality arg1)) 0))
          ((fort-p arg2) (or (ignore-errors (spec-cardinality arg2)) 0))
          (t *clyc-core-module-cost*))))

(defun clyc-open-grossly-incomplete (asent)
  (if (fully-bound-p asent) :incomplete :grossly-incomplete))

(defun clyc-conceptually-related-cost (asent &optional sense)
  (declare (ignore sense))
  (cond ((fully-bound-p asent) 1)
        ((fully-bound-p (atomic-sentence-arg1 asent)) 40)
        (t 20)))

;; (#$conceptuallyRelated ?X <term>) beside another literal: the server has
;; it GROSSLY-DISPREFERRED (tacs-sweep.sh tqp, tqr); here it was dispreferred.
(toplevel
  (inference-preference-module :conceptually-related-arg1-open
    (list :sense :pos
          :predicate #$conceptuallyRelated
          :required-pattern (list #$conceptuallyRelated :not-fully-bound :fully-bound)
          :preference-level :grossly-dispreferred)))

(defun clyc-conceptually-related-completeness (asent)
  (if (fully-bound-p (atomic-sentence-arg1 asent)) :complete :grossly-incomplete))

(toplevel
  (inference-removal-module :removal-negation-inverse-inherited
    (list :sense :pos :predicate #$negationInverse
          :required-pattern (list :or
                                  (list #$negationInverse :fort :anything)
                                  (list #$negationInverse :anything :fort))
          :exclusive 'removal-always-exclusive
          :supplants :all
          :cost 'clyc-negation-pred-cost
          :completeness-pattern '(:call clyc-open-grossly-incomplete :input)
          :expand 'removal-negation-inverse-inherited-expand
          :documentation "(#$negationInverse <predicate> <variable>), either way round"
          :example "(#$negationInverse #$spouse ?X)")))

;;; (#$negationPreds P ?X), either way round, the same way: what is asserted
;;; for P or a more general predicate, and the negation inverses of the
;;; general inverses of P, less what is subsumed. The ported hierarchy walk
;;; left out the second part (answers-test.sh pairs2).

(defun inherited-negation-preds (pred)
  (let ((values nil))
    (dolist (genl (adjoin pred (all-genl-predicates pred)))
      (dolist (value (append (pred-values genl #$negationPreds 1 2)
                             (pred-values genl #$negationPreds 2 1)))
        (pushnew value values)))
    (dolist (genl (all-genl-inverses pred))
      (dolist (value (append (pred-values genl #$negationInverse 1 2)
                             (pred-values genl #$negationInverse 2 1)))
        (pushnew value values)))
    (remove-if (lambda (value)
                 (some (lambda (other)
                         (and (not (eq other value))
                              (fort-p value)
                              (genl-predicate? value other)))
                       values))
               values)))

(defun removal-negation-preds-inherited-expand (asent &optional sense)
  (declare (ignore sense))
  (let* ((arg1 (atomic-sentence-arg1 asent))
         (arg2 (atomic-sentence-arg2 asent)))
    (cond ((and (fort-p arg1) (fort-p arg2))
           (when (some (lambda (value) (and (fort-p value) (genl-predicate? arg2 value)))
                       (inherited-negation-preds arg1))
             (removal-add-node (make-hl-support :negationpreds (clyc-support-sentence-in-order :negationpreds asent)))))
          ((fort-p arg1)
           (removal-unify-and-add asent (inherited-negation-preds arg1) 2 :negationpreds))
          ((fort-p arg2)
           (removal-unify-and-add asent (inherited-negation-preds arg2) 1 :negationpreds))))
  nil)

(toplevel
  (inference-removal-module :removal-negation-preds-inherited
    (list :sense :pos :predicate #$negationPreds
          :required-pattern (list :or
                                  (list #$negationPreds :fort :anything)
                                  (list #$negationPreds :anything :fort))
          :exclusive 'removal-always-exclusive
          :supplants :all
          :cost 'clyc-negation-pred-cost
          :completeness-pattern '(:call clyc-open-grossly-incomplete :input)
          :expand 'removal-negation-preds-inherited-expand
          :documentation "(#$negationPreds <predicate> <variable>), either way round"
          :example "(#$negationPreds #$postSeasonGames ?X)")))

;;; #$quotedIsa with the term open: the terms asserted to be quoted instances
;;; of the collection or of one of its specs. LarKC's own module for this
;;; pattern was stripped, and the question had no answers at all.

(define-tuple-removal-module :removal-all-quoted-instances #$quotedIsa (:not-fully-bound :fort)
  "(#$quotedIsa <not fully bound> <fort>)"
  "(#$quotedIsa ?X #$OpenCycDefinitionalPredicate)"
  (asent)
  (let ((collection (formula-arg asent 2)))
    (mapcar (lambda (term) (list term collection))
            (removal-quoted-instances collection))))

(defun removal-all-quoted-instances-cost (asent &optional sense)
  (declare (ignore sense))
  ;; [Clyc] 2026-12-28: the quoted instances of the collection and of each
  ;; spec, one counted again for each collection it is under, as the server's
  ;; costs have it (1,500 for #$StubTerm where 1,160 different terms are
  ;; listed; tacs-sweep.sh tqq). It was the number of different terms.
  (let ((collection (formula-arg asent 2)))
    (max *clyc-core-module-cost*
         (or (ignore-errors
              (loop for spec in (adjoin collection (all-specs collection))
                    when (fort-p spec)
                      sum (length (pred-values spec #$quotedIsa 2 1))))
             0))))

(defun removal-quoted-instances (collection)
  "The terms asserted, in a relevant microtheory, to be quoted instances of COLLECTION or of a spec of it."
  (remove-duplicates
   (loop for spec in (adjoin collection (all-specs collection))
         when (fort-p spec)
           append (pred-values spec #$quotedIsa 2 1))
   :test #'equal))

;;; #$quotedIsa with both arguments given. The original check modules are
;;; registered, and their expand functions were stripped.

(define-tuple-removal-module :removal-quoted-isa-check #$quotedIsa (:fully-bound :fort)
  "(#$quotedIsa <fully bound> <fort>)"
  "(#$quotedIsa #$isa #$OpenCycDefinitionalPredicate)"
  (asent)
  (let ((term (formula-arg asent 1))
        (collection (formula-arg asent 2)))
    ;; by assertion, or by the collection's test of the expression itself:
    ;; #$Dog is a #$CycLConstant though nothing says so
    (when (or (and (fort-p term) (quoted-isa? term collection))
              (ignore-errors (quoted-defns-admit? collection term)))
      (list (list term collection)))))

;;; A closed question with an unordered term among its arguments, such as
;;; (#$collectionUnion X (#$TheSet A B)). The lookup module compares the
;;; arguments as written, and the stored fact may have the set's elements in
;;; another order.

(defun removal-unordered-args-check-required (asent &optional sense)
  (declare (ignore sense))
  (and (consp asent)
       (fort-p (first asent))
       (some #'consp (rest asent))
       (tree-find-if #'unordered-term-p (rest asent))
       t))

(defun removal-unordered-args-check-expand (asent &optional sense)
  (declare (ignore sense))
  (let ((assertion (find-if (lambda (assertion) (relevant-mt? (assertion-mt assertion)))
                            (find-gaf-assertions-robustly asent nil))))
    (when (and assertion
               ;; the lookup module answers when the order is the same
               (not (equal (gaf-formula assertion) asent)))
      (removal-add-node assertion nil nil)))
  nil)

(toplevel
  (inference-removal-module :removal-unordered-args-check
    (list :sense :pos
          :arity nil
          :required-pattern '(:fort . :fully-bound)
          :required 'removal-unordered-args-check-required
          :cost-expression '*clyc-core-module-cost*
          :expand 'removal-unordered-args-check-expand
          :documentation "(<fort> . <fully-bound>) where an argument is a #$TheSet or a term of a commutative function"
          :example "(#$collectionUnion #$Thing (#$TheSet #$Individual #$SetOrCollection))")))

;;; [Clyc] Assertions named by their sentence. The server's modules for these
;;; (removal-modules-assertion-mt, -assertion-arguments, -assertion-deductions,
;;; -assertion-hl-asserted-argument-keyword, -deduction-supports, -denotes) are
;;; not in LarKC; these are NEW, written from what the server answers. The
;;; sentence must be closed: every stored assertion with that formula, in any
;;; microtheory, deduced or asserted, is one answer.

;; [Clyc] Which assertion a closed sentence names depends on where it is
;; asked, as on the server: with every microtheory in view, each stored
;; assertion with that formula; in a particular microtheory, only the one in
;; the microtheory where the sentence would be stored if asserted there. So
;; a fact in M is not named from a microtheory below M, though it is seen
;; there, and (#$isa P #$UnaryPredicate), which goes to
;; #$UniversalVocabularyMt wherever it is asserted, is named from anywhere
;; (metamt and a probe).
(defun gaf-assertion-naming-test ()
  (if (ignore-errors (any-or-all-mts-are-relevant?))
      (constantly t)
      (let ((mt *mt*))
        (lambda (assertion)
          (let ((home (or (ignore-errors
                           (let ((formula (gaf-formula assertion)))
                             (and (decontextualized-literal? formula)
                                  (decontextualized-literal-convention-mt formula))))
                          mt)))
            (ignore-errors (hlmt-equal? (assertion-mt assertion) home)))))))

(defun gaf-assertions-with-formula (sentence)
  (when (and *clyc-formula-arg-assertion*
             (eq sentence (car *clyc-formula-arg-assertion*)))
    (return-from gaf-assertions-with-formula
      (let ((assertion (cdr *clyc-formula-arg-assertion*)))
        (and (valid-assertion? assertion) (list assertion)))))
  ;; [Clyc] a false assertion is named by its sentence with or without the
  ;; #$not (strenfam)
  (when (and (consp sentence) (eq (first sentence) #$not) (consp (second sentence)))
    (setf sentence (second sentence)))
  (when (and (el-formula-p sentence) (fully-bound-p sentence))
    (let* ((in-view? (gaf-assertion-naming-test))
           (pred (formula-arg0 sentence))
           (argnum (position-if #'fort-p (formula-args sentence)))
           (*mt* #$EverythingPSC)
           (*relevant-mt-function* #'relevant-mt-is-everything)
           (candidates (cond (argnum
                              (ignore-errors
                               (gather-gaf-arg-index (formula-arg sentence (1+ argnum)) (1+ argnum)
                                                     (and (fort-p pred) pred) nil nil)))
                             ((fort-p pred) (ignore-errors (gather-predicate-extent-index pred nil nil))))))
      (remove-if-not (lambda (assertion)
                       (and (gaf-assertion? assertion)
                            (funcall in-view? assertion)
                            (let ((formula (gaf-formula assertion)))
                              (equal sentence
                                     (if (and (consp formula) (eq (first formula) #$not))
                                         (second formula)
                                         formula)))))
                     candidates))))

(defun asserted-argument-keyword-term (argument)
  (list #$SubLSymbolEntityFn #$HLAssertedArgumentKeywordDatastructure
        (list #$SubLQuoteFn
              (intern (format nil "ASSERTED-~a" (symbol-name (asserted-argument-tv argument)))
                      :keyword))))

(defun assertion-argument-term (argument)
  (cond ((asserted-argument-p argument) (asserted-argument-keyword-term argument))
        ((deduction-p argument) (list #$CycDeductionDatastructureFn (deduction-id argument)))))

(define-tuple-removal-module :removal-assertion-mt #$assertionMt (:fully-bound :anything)
  "(#$assertionMt <sentence> <microtheory>)"
  "(#$assertionMt (#$isa #$Dog #$BiologicalSpecies) ?MT)"
  (asent)
  (let ((sentence (removal-formula-arg asent 1)))
    (mapcar (lambda (assertion) (list (formula-arg asent 1) (assertion-mt assertion)))
            (gaf-assertions-with-formula sentence))))

(define-tuple-removal-module :removal-assertion-direction #$assertionDirection (:fully-bound :anything)
  "(#$assertionDirection <sentence> <direction>)"
  "(#$assertionDirection (#$isa #$Dog #$BiologicalSpecies) ?D)"
  (asent)
  (let ((sentence (removal-formula-arg asent 1)))
    (loop for assertion in (gaf-assertions-with-formula sentence)
          for direction = (case (assertion-direction assertion)
                            (:forward #$Forward-AssertionDirection)
                            (:backward #$Backward-AssertionDirection)
                            (:code #$Code-AssertionDirection))
          when direction collect (list (formula-arg asent 1) direction))))

(define-tuple-removal-module :removal-assertion-truth #$assertionTruth (:fully-bound :anything)
  "(#$assertionTruth <sentence> <truth>)"
  "(#$assertionTruth (#$isa #$Dog #$BiologicalSpecies) ?T)"
  (asent)
  (let ((sentence (removal-formula-arg asent 1)))
    (loop for assertion in (gaf-assertions-with-formula sentence)
          collect (list (formula-arg asent 1)
                        (if (eq (assertion-truth assertion) :false)
                            #$False-JustificationTruth
                            #$True-JustificationTruth)))))

(define-tuple-removal-module :removal-assertion-arguments #$assertionArguments (:fully-bound :anything)
  "(#$assertionArguments <sentence> <argument>): what the assertion rests on, its
being asserted or a deduction"
  "(#$assertionArguments (#$isa #$Dog #$BiologicalSpecies) ?A)"
  (asent)
  (let ((sentence (removal-formula-arg asent 1)))
    ;; [Clyc] only with every microtheory in view: the server gives nothing
    ;; for this in a particular microtheory, the assertion's own included
    ;; (strenfam, inbase)
    (loop for assertion in (and (any-or-all-mts-are-relevant?)
                                (gaf-assertions-with-formula sentence))
          append (loop for argument in (assertion-arguments assertion)
                       for term = (assertion-argument-term argument)
                       when term collect (list (formula-arg asent 1) term)))))

;; The server answers this one with a deduction too when the assertion has no
;; asserted argument; that is not copied.
(define-tuple-removal-module :removal-assertion-hl-asserted-argument-keyword
    #$assertionHLAssertedArgumentKeyword (:fully-bound :anything)
  "(#$assertionHLAssertedArgumentKeyword <sentence> <keyword term>)"
  "(#$assertionHLAssertedArgumentKeyword (#$isa #$Dog #$BiologicalSpecies) ?K)"
  (asent)
  (let ((sentence (removal-formula-arg asent 1)))
    ;; [Clyc] only with every microtheory in view: the server gives nothing
    ;; for this in a particular microtheory, the assertion's own included
    ;; (strenfam, inbase)
    (loop for assertion in (and (any-or-all-mts-are-relevant?)
                                (gaf-assertions-with-formula sentence))
          append (loop for argument in (assertion-arguments assertion)
                       when (asserted-argument-p argument)
                         collect (list (formula-arg asent 1)
                                       (asserted-argument-keyword-term argument))))))

(define-tuple-removal-module :removal-assertion-deductions #$assertionDeductions (:fully-bound :anything)
  "(#$assertionDeductions <sentence> <deduction>)"
  "(#$assertionDeductions (#$genls #$Dog #$CanisGenus) ?D)"
  (asent)
  (let ((sentence (removal-formula-arg asent 1)))
    (loop for assertion in (gaf-assertions-with-formula sentence)
          append (loop for argument in (assertion-arguments assertion)
                       when (deduction-p argument)
                         collect (list (formula-arg asent 1)
                                       (assertion-argument-term argument))))))

(define-tuple-removal-module :removal-deduction-supports #$deductionSupports
    ((cons #$CycDeductionDatastructureFn :fully-bound) :anything)
  "(#$deductionSupports (#$CycDeductionDatastructureFn <id>) <support>): the
sentences a deduction rests on"
  "(#$deductionSupports (#$CycDeductionDatastructureFn 91908) ?S)"
  (asent)
  (let* ((term (nart-expand (formula-arg asent 1)))
         (id (and (consp term) (second term)))
         (deduction (and (integerp id) (ignore-errors (find-deduction-by-id id)))))
    (when deduction
      (loop for support in (deduction-supports deduction)
            ;; a support that is not an assertion (a #$genlPreds link the
            ;; conclusion went through) is given by its sentence; the
            ;; server prints the support object itself
            for sentence = (cond ((assertion-p support) (ignore-errors (assertion-el-formula support)))
                                 ((kb-hl-support-p support)
                                  (ignore-errors (support-sentence (kb-hl-support-hl-support support))))
                                 (t (ignore-errors (support-sentence support))))
            when sentence collect (list (formula-arg asent 1) sentence)))))

;; (#$denotes (#$Quote X) X): a quoted term denotes the term.
(define-tuple-removal-module :removal-denotes #$denotes
  (:or (:fully-bound :anything) (:anything :fully-bound))
  "(#$denotes (#$Quote <term>) <term>), either way round"
  "(#$denotes ?X #$PlanetMars)"
  (asent)
  (let ((name (nart-expand (formula-arg asent 1)))
        (thing (formula-arg asent 2)))
    (cond ((and (consp name) (eq (first name) #$Quote) (= 2 (length name))
                (fully-bound-p name))
           (list (list (formula-arg asent 1) (second name))))
          ((and (variable-p name) (fully-bound-p thing))
           (list (list (list #$Quote thing) thing))))))

;;; [Clyc] NEW: (#$mtVisible MT) is true when MT is relevant where the
;;; question is asked, and its negation when it is not; fitted to the server
;;; (true of #$BaseKB asked in #$BiologyMt, false the other way round, true
;;; of anything in #$EverythingPSC).
(defun removal-mt-visible-expand (asent &optional sense)
  (declare (ignore sense))
  (when (ignore-errors (relevant-mt? (atomic-sentence-arg1 asent)))
    (removal-add-node (make-hl-support :opaque asent)))
  nil)

;; exclusive, because the predicate is an #$EvaluatablePredicate with no
;; #$evaluationDefn and the evaluation module would take the literal
(toplevel
  (inference-removal-module :removal-mt-visible
    (list :sense :pos :predicate #$mtVisible
          :required-pattern (list #$mtVisible :fully-bound)
          :exclusive 'removal-always-exclusive
          :supplants :all
          :cost-expression '*clyc-core-module-cost*
          :expand 'removal-mt-visible-expand
          :documentation "(#$mtVisible <microtheory>)"
          :example "(#$mtVisible #$BaseKB)")))

(defun removal-not-mt-visible-expand (asent &optional sense)
  (declare (ignore sense))
  (unless (ignore-errors (relevant-mt? (atomic-sentence-arg1 asent)))
    (removal-add-node (make-hl-support :opaque (list #$not asent))))
  nil)

(toplevel
  (inference-removal-module :removal-not-mt-visible
    (list :sense :neg :predicate #$mtVisible
          :required-pattern (list #$mtVisible :fully-bound)
          :cost-expression '*clyc-core-module-cost*
          :expand 'removal-not-mt-visible-expand
          :documentation "(#$not (#$mtVisible <microtheory>))"
          :example "(#$not (#$mtVisible #$BiologyMt)), asked in #$BaseKB")))

;;; [Clyc] NEW, from the server's answers: four more predicates that have no
;;; stored facts and whose modules LarKC did not ship.

;; [Clyc] NEW. (#$not (#$equalStrings-CaseInsensitive "abc" "abd")): two
;; strings that differ by more than case (answers test negeval). Needed since
;; the predicate takes only its own modules.
(defun removal-not-equal-strings-case-insensitive-expand (asent &optional sense)
  (declare (ignore sense))
  (let ((a (formula-arg asent 1))
        (b (formula-arg asent 2)))
    (when (and (stringp a) (stringp b) (not (string-equal a b)))
      (removal-add-node (make-hl-support :opaque (list #$not asent)))))
  nil)

(toplevel
  (inference-removal-module :removal-not-equal-strings-case-insensitive
    (list :sense :neg :predicate #$equalStrings-CaseInsensitive
          :required-pattern (list #$equalStrings-CaseInsensitive :fully-bound :fully-bound)
          :cost-expression '*clyc-core-module-cost*
          :expand 'removal-not-equal-strings-case-insensitive-expand
          :documentation "(#$not (#$equalStrings-CaseInsensitive <string> <string>))"
          :example "(#$not (#$equalStrings-CaseInsensitive \"abc\" \"abd\"))")))

;; [Clyc] Only its own module answers it: the server gives nothing for
;; (#$equalStrings-CaseInsensitive #$Dog #$Dog) or with 5 and 5, though the
;; predicate is a #$ReflexiveBinaryPredicate (steps test refltype).
(toplevel
  (register-solely-specific-removal-module-predicate #$equalStrings-CaseInsensitive))

(define-tuple-removal-module :removal-equal-strings-case-insensitive
    #$equalStrings-CaseInsensitive (:fully-bound :fully-bound)
  "(#$equalStrings-CaseInsensitive <string> <string>)"
  "(#$equalStrings-CaseInsensitive \"Dog\" \"dog\")"
  (asent)
  (let ((a (formula-arg asent 1)) (b (formula-arg asent 2)))
    (when (and (stringp a) (stringp b) (string-equal a b))
      (list (list a b)))))

;; [Clyc] 2026-12-28: not with both sides open. The server has no tactic for
;; (#$equalSymbols ?A ?B) (tacs-sweep.sh tqs); here the module applied and
;; answered nothing, and with it came a meta-removal tactic calling that
;; complete (steps tests rkq2, rkqf2, rkqt2, one line each).
(define-tuple-removal-module :removal-equal-symbols #$equalSymbols
  (:or (:fully-bound :anything) (:anything :fully-bound))
  "(#$equalSymbols <term> <term>): the same term; one side may be open"
  "(#$equalSymbols #$Dog ?X)"
  (asent)
  (let ((a (formula-arg asent 1)) (b (formula-arg asent 2)))
    (cond ((fully-bound-p a) (list (list a a)))
          ((fully-bound-p b) (list (list b b))))))

;; [Clyc] 2026-12-27: with both sides open the module has nothing to say,
;; and the literal must wait for another to bind one: (#$and (P ?X ?Y)
;; (#$equalSymbols ?X ?Y)) was given up, because this literal looked cheap,
;; was tried first and found nothing (steps test rkq2).
(toplevel
  (inference-preference-module :equal-symbols-delay-until-one-side-closed
    (list :sense :pos :predicate #$equalSymbols
          :required-pattern (list #$equalSymbols :not-fully-bound :not-fully-bound)
          :preference-level :disallowed)))

;; The same for a #$trueSentence literal with a variable in its sentence: it
;; is decided when the sentence is closed, and (#$and (U ?X) (#$trueSentence
;; (#$thereExistAtLeast 1 ?K (P ?X ?K)))) was given up for the same reason.
(toplevel
  (inference-preference-module :true-sentence-delay-until-closed
    (list :sense :pos :predicate #$trueSentence
          :required-pattern (list #$trueSentence :not-fully-bound)
          ;; 2026-12-29: :disallowed (it was :grossly-dispreferred). An open
          ;; (#$isa ?X COL) is grossly dispreferred as well, and of the two
          ;; the planner took this literal first, found nothing and gave up
          ;; (#$and (#$isa ?M COL) (#$isa ?A COL2) (#$trueSentence
          ;; (#$thereExistAtLeast 2 ?B ...))), the antecedent of a rule in
          ;; the steps test libscen; the server answers it.
          :preference-level :disallowed)))

(defun stored-gaf-formulas-matching (sentence)
  "The formulas of the stored GAFs in view that unify with the
atomic SENTENCE, which needs a fort among its arguments or as its predicate."
  (remove-duplicates (mapcar #'gaf-formula (stored-gafs-matching sentence))
                     :test #'equal))

(defun clyc-assertion-proof (tuple assertion)
  "A tuple for REMOVAL-ADD-TUPLES whose one support is ASSERTION."
  (list 'clyc-proof tuple (list assertion)))

(defun stored-gafs-matching (sentence)
  "The stored GAFs in view that unify with the atomic SENTENCE, which needs a
fort among its arguments or as its predicate."
  (when (el-formula-p sentence)
    (let* ((in-view? (assertion-in-view-test))
           (pred (formula-arg0 sentence))
           (argnum (position-if #'fort-p (formula-args sentence)))
           (*mt* #$EverythingPSC)
           (*relevant-mt-function* #'relevant-mt-is-everything)
           (candidates (cond (argnum
                              (ignore-errors
                               (gather-gaf-arg-index (formula-arg sentence (1+ argnum)) (1+ argnum)
                                                     (and (fort-p pred) pred))))
                             ((fort-p pred) (ignore-errors (gather-predicate-extent-index pred))))))
      (loop for assertion in candidates
            when (and (gaf-assertion? assertion)
                      (funcall in-view? assertion)
                      (term-unify sentence (gaf-formula assertion) t t))
              collect assertion))))

;; Both hold of a sentence that is stored as it stands, asserted or deduced
;; ((#$strongestAssertedSentence (#$genls #$Dog ?X)) includes #$CanisGenus,
;; which rests on a deduction), and not of one that merely follows
;; ((#$genls #$Dog #$Animal)).
(define-tuple-removal-module :removal-exactly-asserted-sentence #$exactlyAssertedSentence (:anything)
  "(#$exactlyAssertedSentence <atomic sentence>): stored as it stands"
  "(#$exactlyAssertedSentence (#$isa #$Dog ?X))"
  (asent)
  (mapcar #'list (stored-gaf-formulas-matching (removal-formula-arg asent 1))))

(define-tuple-removal-module :removal-strongest-asserted-sentence #$strongestAssertedSentence (:anything)
  "(#$strongestAssertedSentence <atomic sentence>): stored as it stands"
  "(#$strongestAssertedSentence (#$genls #$Dog ?X))"
  (asent)
  (mapcar #'list (stored-gaf-formulas-matching (removal-formula-arg asent 1))))

;;; [Clyc] NEW, from the server's answers: when an assertion was made, the
;;; date a constant was created, the terms of a formula, and what a quoted
;;; expression means.

(defparameter *month-constants*
  (list #$January #$February #$March #$April #$May #$June #$July #$August
        #$September #$October #$November #$December))

(defun universal-date-term (date &optional second)
  "DATE is yyyymmdd; SECOND, when given, is hhmmss."
  (when (and (integerp date) (> date 10000))
    (let* ((year (floor date 10000))
           (month (mod (floor date 100) 100))
           (day (mod date 100))
           (term (and (<= 1 month 12)
                      (list #$DayFn day (list #$MonthFn (nth (1- month) *month-constants*)
                                              (list #$YearFn year))))))
      (if (and term (integerp second))
          (list #$SecondFn (mod second 100)
                (list #$MinuteFn (mod (floor second 100) 100)
                      (list #$HourFn (floor second 10000) term)))
          term))))

(define-tuple-removal-module :removal-assertion-assert-time #$assertionAssertTime (:fully-bound :anything)
  "(#$assertionAssertTime <sentence> <yyyymmdd>)"
  "(#$assertionAssertTime (#$isa #$Dog #$BiologicalSpecies) ?T)"
  (asent)
  (loop for assertion in (gaf-assertions-with-formula (removal-formula-arg asent 1))
        for date = (ignore-errors (asserted-when-internal assertion))
        when (integerp date) collect (list (formula-arg asent 1) date)))

(define-tuple-removal-module :removal-assertion-assert-date #$assertionAssertDate (:fully-bound :anything)
  "(#$assertionAssertDate <sentence> <date>)"
  "(#$assertionAssertDate (#$isa #$Dog #$BiologicalSpecies) ?T)"
  (asent)
  (loop for assertion in (gaf-assertions-with-formula (removal-formula-arg asent 1))
        for term = (universal-date-term (ignore-errors (asserted-when-internal assertion))
                                        (ignore-errors (asserted-second-internal assertion)))
        when term collect (list (formula-arg asent 1) term)))

;; [Clyc] NEW 2026-12-29 (sweep timepreds3, answers test assertdate). On the
;; server the date may be any stretch of a day or longer (a day, a month, a
;; year, a decade), and then the sentence may be open: (#$assertionAssertDate
;; ?X (#$YearFn 2001)) lists the 30,581 assertions asserted in 2001, with
;; (#$MonthFn #$March (#$YearFn 2001)) the 1,266 of that month, and a closed
;; sentence is true of a year or month its assertion was asserted in. With
;; both places open it answers nothing, here as there.
(defun clyc-assert-date-prefix (date)
  "(START END) in seconds for a stretch of the calendar that is a day or
longer (a day, month, year, decade, an interval of such), else NIL."
  (multiple-value-bind (start end) (ignore-errors (time-interval-bounds date))
    (and (integerp start) (integerp end)
         (< (abs start) *time-interval-infinity*) (< (abs end) *time-interval-infinity*)
         (>= (- end start) 86400)
         (list start end))))

(defun clyc-asserted-in-prefix? (assertion prefix)
  (let ((when (ignore-errors (asserted-when-internal assertion))))
    (and (integerp when)
         (let ((day (date-seconds (list (floor when 10000) (mod (floor when 100) 100) (mod when 100)))))
           (and (>= day (first prefix))
                (<= (+ day 86400) (second prefix)))))))

;; Reading the assert date of every assertion takes six seconds, so the
;; assertions are sorted by month once (a table from yyyymm to a list) and
;; the ones made since, which have higher ids, are read each time.
(defglobal *clyc-assert-month-table* nil)
(defglobal *clyc-assert-month-table-next-id* 0)

(defun clyc-assertions-asserted-in-month (prefix)
  "The assertions asserted in the stretch PREFIX, (START END) in seconds."
  (unless *clyc-assert-month-table*
    (let ((table (make-hash-table)))
      (setf *clyc-assert-month-table-next-id* (id-index-next-id *assertion-from-id*))
      (do-assertions (assertion)
        (let ((when (ignore-errors (asserted-when-internal assertion))))
          (when (integerp when)
            (push assertion (gethash (floor when 100) table)))))
      (setf *clyc-assert-month-table* table)))
  (let ((result nil))
    (flet ((take (assertions)
             (dolist (assertion assertions)
               (when (and (valid-assertion? assertion)
                          (clyc-asserted-in-prefix? assertion prefix))
                 (push assertion result)))))
      (destructuring-bind (year-1 month-1 &rest ignore-1) (date-from-seconds (first prefix) 6)
        (declare (ignore ignore-1))
        (destructuring-bind (year-2 month-2 &rest ignore-2) (date-from-seconds (1- (second prefix)) 6)
          (declare (ignore ignore-2))
          ;; only the months that have assertions are in the table
          (let ((low (+ (* 100 year-1) month-1)) (high (+ (* 100 year-2) month-2)))
            (maphash (lambda (month assertions)
                       (when (<= low month high) (take assertions)))
                     *clyc-assert-month-table*))))
      (loop for id from *clyc-assert-month-table-next-id*
              below (id-index-next-id *assertion-from-id*)
            do (let ((assertion (ignore-errors (find-assertion-by-id id))))
                 (when (and assertion (not (member assertion result)))
                   (take (list assertion))))))
    result))

(define-tuple-removal-module :removal-assertion-assert-date-within #$assertionAssertDate
  (:fully-bound :fully-bound)
  "(#$assertionAssertDate <sentence> <year or month>)"
  "(#$assertionAssertDate (#$isa #$Dog #$BiologicalSpecies) (#$YearFn 1996))"
  (asent)
  (let ((prefix (clyc-assert-date-prefix (formula-arg asent 2))))
    (when (and prefix
               (some (lambda (assertion) (clyc-asserted-in-prefix? assertion prefix))
                     (gaf-assertions-with-formula (removal-formula-arg asent 1))))
      (list (list (formula-arg asent 1) (formula-arg asent 2))))))

(define-tuple-removal-module :removal-assertions-asserted-within #$assertionAssertDate
  (:not-fully-bound :fully-bound)
  "(#$assertionAssertDate <variable> <year or month>)"
  "(#$assertionAssertDate ?A (#$MonthFn #$March (#$YearFn 2001)))"
  (asent)
  (let ((prefix (clyc-assert-date-prefix (formula-arg asent 2)))
        (date (formula-arg asent 2))
        (result nil))
    (when (and prefix (variable-p (formula-arg asent 1)))
      (dolist (assertion (clyc-assertions-asserted-in-month prefix))
        (push (list assertion date) result)))
    (nreverse result)))

(define-tuple-removal-module :removal-my-creation-date #$myCreationDate (:fort :anything)
  "(#$myCreationDate <constant> <date>)"
  "(#$myCreationDate #$Dog ?T)"
  (asent)
  (let* ((term (formula-arg asent 1))
         (date (and (bookkeeping-in-view?)
                    (universal-date-term (ignore-errors (bookkeeping-fpred-value #$myCreationTime term))
                                         (ignore-errors (bookkeeping-fpred-value #$myCreationSecond term))))))
    (when date (list (list term date)))))

(defun formula-subterms (formula)
  "FORMULA itself and everything in it, at any depth, without duplicates."
  (let ((result nil))
    (labels ((walk (object)
               (pushnew object result :test #'equal)
               (when (and (consp object) (listp (cdr (last object))))
                 (mapc #'walk object))))
      (walk formula))
    (nreverse result)))

(define-tuple-removal-module :removal-term-formulas #$termFormulas (:anything :fully-bound)
  "(#$termFormulas <term> <formula>): the term occurs in the formula"
  "(#$termFormulas ?X (#$isa #$Dog #$Collection))"
  (asent)
  (let ((formula (removal-formula-arg asent 2)))
    (when formula
      (mapcar (lambda (subterm) (list subterm (formula-arg asent 2)))
              (formula-subterms formula)))))

(toplevel
  (dolist (predicate (list #$means #$expresses))
    (inference-removal-module
        (intern (format nil "REMOVAL-~a-QUOTE" (string-upcase (constant-name predicate))) :keyword)
      (list :sense :pos :predicate predicate
            :required-pattern (list predicate (cons #$Quote :fully-bound) :anything)
            :cost-expression '*clyc-core-module-cost*
            :expand 'removal-quote-means-expand
            :documentation "(#$means (#$Quote <expression>) <expression>), and #$expresses for a sentence"
            :example "(#$means (#$Quote #$Dog) ?X)"))))

(defun removal-quote-means-expand (asent &optional sense)
  (declare (ignore sense))
  (let ((name (nart-expand (formula-arg asent 1))))
    (when (and (consp name) (= 2 (length name)))
      (removal-add-tuples asent (list (list (formula-arg asent 1) (second name))))))
  nil)

(defun gafs-mentioning-term (term)
  (let ((in-view? (assertion-in-view-test))
        (*mt* #$EverythingPSC)
        (*relevant-mt-function* #'relevant-mt-is-everything))
    (remove-if-not (lambda (assertion)
                     (and (gaf-assertion? assertion) (funcall in-view? assertion)))
                   (gather-index-in-any-mt term t))))

(defun formula-mentions-term? (formula term)
  "Whether TERM is an argument of FORMULA at any depth, function terms
included: the server counts (#$termOfUnit (#$FemaleFn #$Dog) ...) for #$Dog."
  (labels ((walk (object)
             (cond ((equal object term) t)
                   ((nart-p object) (walk (nart-el-formula object)))
                   ((consp object) (some #'walk (if (listp (cdr (last object))) object nil))))))
    ;; [Clyc] inside a function term only for the #$termOfUnit sentence of
    ;; that term: with (Q (F b) a) stored, the server does not count it for
    ;; the set of a and b (steps-test.sh metafam)
    (if (eq (first formula) #$termOfUnit)
        (some #'walk (rest formula))
        (member term (rest formula) :test #'equal))))

(define-tuple-removal-module :removal-asserted-term-set-sentences #$assertedTermSetSentences
    ((cons #$TheSet :fully-bound) :anything)
  "(#$assertedTermSetSentences (#$TheSet <term> ...) <sentence>): the stored
sentences that have every one of the terms as an argument"
  "(#$assertedTermSetSentences (#$TheSet #$Dog #$CanisGenus) ?S)"
  (asent)
  (let* ((set (nart-expand (formula-arg asent 1)))
         (terms (and (consp set) (rest set))))
    (when (and terms (every #'fort-p terms))
      (remove-duplicates
       (loop for assertion in (gafs-mentioning-term (first terms))
             for formula = (gaf-formula assertion)
             ;; [Clyc] the first term may be anywhere, inside a function
             ;; term too; the others must be arguments themselves
             ;; (answers-test.sh metapreds, steps-test.sh metafam)
             when (every (lambda (term) (formula-mentions-term? formula term)) (rest terms))
               collect (list (formula-arg asent 1) formula))
       :test #'equal))))

;;; [Clyc] NEW: a predicate whose last argument is the value of an evaluatable
;;; function of the others, as declared by
;;; (#$functionCorrespondingPredicate-Canonical #$TimeElapsedFn #$timeElapsed 3).
;;; The server answers such a literal by evaluating the function when the
;;; other arguments are given, and only when the value place is the last one:
;;; (#$mathematicalDifference 7 3 ?X) gives 4, (#$commonResidue 7 ?X 3), whose
;;; value place is the second of three, gives nothing.

(defun function-for-value-predicate (asent)
  (let ((pred (atomic-sentence-predicate asent))
        (arity (length (atomic-sentence-args asent))))
    ;; [Clyc] not for a predicate the engine answers itself: #$equals is
    ;; paired with an evaluatable function too, and this module, exclusive
    ;; since 2026-12-26, took (#$equals ?X #$GasGiant) from the equality
    ;; module (sampsup3)
    (when (and (fort-p pred) (not (hl-predicate-p pred)))
      (let ((*mt* #$EverythingPSC)
            (*relevant-mt-function* #'relevant-mt-is-everything))
        (dolist (assertion (ignore-errors
                            (gather-gaf-arg-index pred 2 #$functionCorrespondingPredicate-Canonical)))
          (let ((formula (gaf-formula assertion)))
            (when (and (= 4 (length formula))
                       (eql (fourth formula) arity)
                       (fort-p (second formula))
                       ;; the server gives nothing for #$monthOfDate,
                       ;; #$hourNumberOfDate (which the KB pairs with the
                       ;; month function too), #$dayNumberOfDate and
                       ;; #$quotedFormulaArity
                       (not (member (second formula)
                                    (list #$MonthTypeNamedInDateFn #$DayNumberInDateFn
                                          #$QuotedFormulaArityFn)))
                       (ignore-errors (evaluatable-function-p (second formula))))
              (return (second formula)))))))))

(defun removal-function-value-required (asent &optional sense)
  (declare (ignore sense))
  (and (fully-bound-p (butlast (atomic-sentence-args asent)))
       (function-for-value-predicate asent)
       t))

(defun removal-function-value (asent)
  "The value of the function for the arguments of ASENT, and whether there is one."
  (let ((function (function-for-value-predicate asent))
        (inputs (butlast (formula-args asent))))
    (if function
        (multiple-value-bind (value valid?) (ignore-errors (cyc-evaluate (cons function inputs)))
          (values value valid?))
        (values nil nil))))

;; [Clyc] The server's support is :opaque in #$BaseKB, monotonic, and it
;; gives no proof from a stored fact beside it: (#$lengthOfList
;; #$TheEmptyList 0) is asserted and has this one proof (sampsup2, supfam).
;; So the module is exclusive where the function has a value.
(defun removal-function-value-expand (asent &optional sense)
  (declare (ignore sense))
  (multiple-value-bind (value valid?) (removal-function-value asent)
    (when valid?
      (let* ((given (first (last (formula-args asent))))
             ;; [Clyc] 2026-12-29: an empty set given as (#$TheSet) is the
             ;; value #$TheEmptySet (the server says yes to both spellings)
             (value (if (and (eq value #$TheEmptySet) (equal given (list #$TheSet)))
                        given
                        value))
             (tuple (append (butlast (formula-args asent)) (list value)))
             (v-bindings (term-unify (formula-args asent) tuple t t)))
        (when v-bindings
          (removal-add-node (make-hl-support :opaque (subst-bindings v-bindings asent)
                                             #$BaseKB :true-mon)
                            v-bindings)))))
  nil)

(defun removal-function-value-exclusive (asent &optional sense)
  (declare (ignore sense))
  (and (removal-function-value-required asent)
       (nth-value 1 (removal-function-value asent))))

(toplevel
  (inference-removal-module :removal-function-value
    (list :sense :pos
          :required-pattern '(:fort . :anything)
          :required 'removal-function-value-required
          :exclusive 'removal-function-value-exclusive
          :supplants :all
          :cost-expression '*clyc-core-module-cost*
          :expand 'removal-function-value-expand
          :documentation "(<predicate> <argument> ... <value>), for a predicate declared to
correspond to an evaluatable function"
          :example "(#$timeElapsed (#$YearFn 2002) (#$YearFn 2005) ?X)")))

;;; [Clyc] NEW (compscen): two more "nearest" predicates the server answers
;;; and Clyc did not.

;; The server gives the most specific of the collections an argument place is
;; constrained to: with (#$arg1Isa P B) and (#$arg1Isa P C), B a spec of C,
;; (#$nearestArgIsa P 1 ?X) is B.
(define-tuple-removal-module :removal-nearest-arg-isa #$nearestArgIsa
  (:fort :fully-bound :anything)
  "(#$nearestArgIsa <relation> <integer> <collection>)"
  "(#$nearestArgIsa #$wife 1 ?X)"
  (asent)
  (destructuring-bind (reln argnum &rest ignore) (formula-args asent)
    (declare (ignore ignore))
    (when (and (integerp argnum) (plusp argnum))
      (mapcar (lambda (col) (list reln argnum col))
              (minimal-collections (remove-if-not #'fort-p (argn-isa reln argnum)))))))

;; (#$nearestCommonGenlMt M BaseKB ?X) is #$BaseKB on the server: the most
;; specific of the microtheories both see, each counted as seeing itself.
(define-tuple-removal-module :removal-nearest-common-genl-mt #$nearestCommonGenlMt
  (:fort :fort :anything)
  "(#$nearestCommonGenlMt <microtheory> <microtheory> <microtheory>)"
  "(#$nearestCommonGenlMt #$UniverseDataMt #$BaseKB ?X)"
  (asent)
  (destructuring-bind (a b &rest ignore) (formula-args asent)
    (declare (ignore ignore))
    (let ((common (cond
                    ;; one of the two sees the other: that one is the answer
                    ;; (#$BaseKB and its equals see one another, and the
                    ;; server names #$BaseKB alone)
                    ((genl-mt? a b) (list b))
                    ((genl-mt? b a) (list a))
                    (t (intersection (adjoin a (all-genl-mts a))
                                     (adjoin b (all-genl-mts b)))))))
      (mapcar (lambda (mt) (list a b mt))
              ;; NEAREST-BY keeps what has nothing nearer: here an mt that no
              ;; other common mt is a spec of
              (remove-if (lambda (mt)
                           (some (lambda (other)
                                   (and (not (eq other mt))
                                        (genl-mt? other mt)
                                        (not (genl-mt? mt other))))
                                 common))
                         common)))))

;;; ---------------------------------------------------------------------
;;; [Clyc] NEW (answers-test.sh rmsp). The KB lists the predicates the
;;; server has a removal module of its own for (the quoted instances of
;;; #$RemovalModuleSupportedPredicate-Specific). These are fifteen of them
;;; that LarKC has nothing for, each written from the server's answers.

(defun clyc-el-set-items (object)
  (and (consp object) (eq (car object) #$TheSet) (cdr object)))

;; (#$nthLargestElement X N SET FN): the element of SET whose value under FN
;; is the Nth largest.
(defun clyc-nth-elements (n set function largest?)
  (let ((items (clyc-el-set-items set)))
    (when (and items (integerp n) (<= 1 n (length items)))
      (let ((valued (mapcar (lambda (item)
                              (cons (if (eq function #$IdentityFn)
                                        item
                                        (ignore-errors (cyc-evaluate (list function item))))
                                    item))
                            items)))
        (when (every (lambda (pair) (realp (car pair))) valued)
          (let* ((sorted (sort valued (if largest? #'> #'<) :key #'car))
                 (value (car (nth (1- n) sorted))))
            (mapcar #'cdr (remove value sorted :key #'car :test-not #'=))))))))

(define-tuple-removal-module :removal-nth-largest-element #$nthLargestElement
  (:anything :fully-bound :fully-bound :fully-bound)
  "(#$nthLargestElement <thing> <integer> <set> <function>)"
  "(#$nthLargestElement ?X 2 (#$TheSet 5 3 9) #$IdentityFn)"
  (asent)
  (destructuring-bind (item n set function) (formula-args asent)
    (declare (ignore item))
    (mapcar (lambda (found) (list found n set function))
            (clyc-nth-elements n set function t))))

(define-tuple-removal-module :removal-nth-smallest-element #$nthSmallestElement
  (:anything :fully-bound :fully-bound :fully-bound)
  "(#$nthSmallestElement <thing> <integer> <set> <function>)"
  "(#$nthSmallestElement ?X 1 (#$TheSet 5 3 9) #$IdentityFn)"
  (asent)
  (destructuring-bind (item n set function) (formula-args asent)
    (declare (ignore item))
    (mapcar (lambda (found) (list found n set function))
            (clyc-nth-elements n set function nil))))

;; The parts of a date written with the calendar functions.
(defun clyc-date-part (date functor)
  "The first argument of the FUNCTOR term in the nested date term DATE. For
#$Now the year or the hour of the clock (the server gives the current year
for (#$yearOfDate ?Y #$Now))."
  (when (eq date #$Now)
    (multiple-value-bind (second minute hour day month year) (get-decoded-time)
      (declare (ignore second minute month))
      (return-from clyc-date-part
        (cond ((eq functor #$YearFn) year)
              ((eq functor #$DayFn) day)
              ((eq functor #$HourFn) hour)
              (t nil)))))
  (let ((date (if (nart-p date) (nart-el-formula date) date)))
    (loop while (consp date)
          do (when (eq (car date) functor)
               (return (second date)))
             (setf date (car (last date))))))

(macrolet ((date-part-module (name predicate functor example)
             `(define-tuple-removal-module ,name ,predicate
                (:anything :fully-bound)
                ,(format nil "(~a <part> <date>)" predicate)
                ,example
                (asent)
                (let* ((date (formula-arg asent 2))
                       (part (clyc-date-part date ,functor)))
                  (and part (list (list part date)))))))
  (date-part-module :removal-year-of-date #$yearOfDate #$YearFn
                    "(#$yearOfDate ?Y (#$MonthFn #$March (#$YearFn 2012)))")
  (date-part-module :removal-month-of-date #$monthOfDate #$MonthFn
                    "(#$monthOfDate ?M (#$MonthFn #$March (#$YearFn 2012)))")
  (date-part-module :removal-day-number-of-date #$dayNumberOfDate #$DayFn
                    "(#$dayNumberOfDate ?D (#$DayFn 4 (#$MonthFn #$March (#$YearFn 2012))))")
  (date-part-module :removal-hour-number-of-date #$hourNumberOfDate #$HourFn
                    "(#$hourNumberOfDate ?H (#$HourFn 7 (#$DayFn 4 (#$MonthFn #$March (#$YearFn 2012)))))"))

;; (#$regexStringMatch REGEX STRING): REGEX matches somewhere in STRING. A
;; small backtracking matcher: literal characters, the dot, classes in
;; brackets, \d \w \s, the two anchors, groups, alternatives, and the
;; repeats * + ? after a character, class or group.
(defun clyc-regex-parse (pattern)
  "The syntax tree of PATTERN: (:alt SEQ ...), a SEQ being a list of
(ATOM REPEAT) with ATOM one of (:char C), (:any), (:class NEGATED? . RANGES),
(:start), (:end), (:group ALT). NIL when PATTERN is not understood."
  (let ((i 0) (n (length pattern)))
    (labels ((peek () (and (< i n) (char pattern i)))
             (fail () (return-from clyc-regex-parse nil))
             (parse-alt ()
               (let ((seqs (list (parse-seq))))
                 (loop while (eql (peek) #\|)
                       do (incf i) (push (parse-seq) seqs))
                 (cons :alt (nreverse seqs))))
             (parse-seq ()
               (let ((items nil))
                 (loop for ch = (peek)
                       while (and ch (not (member ch '(#\| #\)))))
                       do (let ((atom (parse-atom)) (repeat nil))
                            (when (and (member (peek) '(#\* #\+ #\?))
                                       (not (member (first atom) '(:start :end))))
                              (setf repeat (peek))
                              (incf i))
                            (push (list atom repeat) items)))
                 (nreverse items)))
             (parse-atom ()
               (let ((ch (peek)))
                 (incf i)
                 (case ch
                   (#\( (let ((inner (parse-alt)))
                          (unless (eql (peek) #\)) (fail))
                          (incf i)
                          (list :group inner)))
                   (#\^ (list :start))
                   (#\$ (list :end))
                   (#\. (list :any))
                   ((#\{ #\}) (fail))
                   (#\\ (let ((next (peek)))
                          (unless next (fail))
                          (incf i)
                          (case next
                            (#\d (list :class nil (cons #\0 #\9)))
                            (#\w (list :class nil (cons #\a #\z) (cons #\A #\Z)
                                       (cons #\0 #\9) (cons #\_ #\_)))
                            (#\s (list :class nil (cons #\Space #\Space) (cons #\Tab #\Tab)))
                            (t (list :char next)))))
                   (#\[ (let* ((close (position #\] pattern :start (min n (1+ i))))
                               (body (and close (subseq pattern i close)))
                               (negated? (and body (plusp (length body)) (char= (char body 0) #\^)))
                               (ranges nil))
                          (unless close (fail))
                          (when negated? (setf body (subseq body 1)))
                          (loop with j = 0
                                while (< j (length body))
                                do (if (and (< (+ j 2) (length body)) (char= (char body (1+ j)) #\-))
                                       (progn (push (cons (char body j) (char body (+ j 2))) ranges)
                                              (incf j 3))
                                       (progn (push (cons (char body j) (char body j)) ranges)
                                              (incf j))))
                          (setf i (1+ close))
                          (list* :class negated? ranges)))
                   (t (list :char ch))))))
      (let ((tree (parse-alt)))
        (if (< i n) nil tree)))))

(defun clyc-regex-match (tree string pos k)
  "Call K with the position after each way TREE matches STRING from POS,
until K returns true."
  (labels ((match-alt (alt pos k)
             (some (lambda (seq) (match-seq seq pos k)) (rest alt)))
           (match-seq (items pos k)
             (if (null items)
                 (funcall k pos)
                 (destructuring-bind (atom repeat) (first items)
                   (let ((rest-k (lambda (p) (match-seq (rest items) p k))))
                     (case repeat
                       ((nil) (match-atom atom pos rest-k))
                       (#\? (or (match-atom atom pos rest-k) (funcall rest-k pos)))
                       (#\* (match-star atom pos rest-k))
                       (#\+ (match-atom atom pos (lambda (p) (match-star atom p rest-k)))))))))
           (match-star (atom pos k)
             (or (match-atom atom pos (lambda (p) (and (> p pos) (match-star atom p k))))
                 (funcall k pos)))
           (match-atom (atom pos k)
             (ecase (first atom)
               (:start (and (= pos 0) (funcall k pos)))
               (:end (and (= pos (length string)) (funcall k pos)))
               (:group (match-alt (second atom) pos k))
               ((:char :any :class)
                (and (< pos (length string))
                     (let ((ch (char string pos)))
                       (ecase (first atom)
                         (:any t)
                         (:char (char= ch (second atom)))
                         (:class (let ((in? (some (lambda (range) (char<= (car range) ch (cdr range)))
                                                  (cddr atom))))
                                   (if (second atom) (not in?) in?)))))
                     (funcall k (1+ pos)))))))
    (match-alt tree pos k)))

(defun clyc-regex-search (pattern string)
  "The start and end of the first place PATTERN matches in STRING, or NIL."
  (let ((tree (clyc-regex-parse pattern)))
    (when tree
      (loop for start from 0 to (length string)
            do (let ((end nil))
                 (when (clyc-regex-match tree string start
                                         (lambda (p) (setf end p) t))
                   (return (values start end))))))))

(define-tuple-removal-module :removal-regex-string-match #$regexStringMatch
  (:fully-bound :fully-bound)
  "(#$regexStringMatch <regular expression> <string>)"
  "(#$regexStringMatch \"a.c\" \"abc\")"
  (asent)
  (destructuring-bind (regex string) (formula-args asent)
    (and (stringp regex) (stringp string)
         (clyc-regex-search regex string)
         (list (list regex string)))))

;; (#$regexSubstringMatch REGEX STRING START END): the first match, END being
;; the place of its last character.
(define-tuple-removal-module :removal-regex-substring-match #$regexSubstringMatch
  (:fully-bound :fully-bound :anything :anything)
  "(#$regexSubstringMatch <regular expression> <string> <integer> <integer>)"
  "(#$regexSubstringMatch \"b.\" \"abcd\" ?START ?END)"
  (asent)
  (destructuring-bind (regex string &rest ignore) (formula-args asent)
    (declare (ignore ignore))
    (when (and (stringp regex) (stringp string))
      (multiple-value-bind (start end) (clyc-regex-search regex string)
        (and start (> end start)
             (list (list regex string start (1- end))))))))

;; (#$assertionSentence ASSERTION SENTENCE)
(define-tuple-removal-module :removal-assertion-sentence #$assertionSentence
  (:anything '(:fort . :anything))
  "(#$assertionSentence <assertion> <sentence>)"
  "(#$assertionSentence ?A (#$isa #$Dog #$BiologicalSpecies))"
  (asent)
  (let ((sentence (formula-arg asent 2)))
    (when (el-formula-p sentence)
      (mapcar (lambda (assertion) (list assertion (gaf-formula assertion)))
              (asserted-gafs-matching sentence)))))

;; The other predicates of an assertion, written as its sentence:
;; (#$assertionStrength S STRENGTH), (#$assertionID S ID),
;; (#$assertionJustificationAttribute S ATTRIBUTE). From the server: a fact
;; with an asserted argument has #$AssertedBelief, one that rests on a
;; deduction only #$SupportedByMaterialImplication.
(defun clyc-assertions-of-sentence-arg (arg)
  (cond ((assertion-p arg) (list arg))
        ((el-formula-p arg)
         (remove-if-not (assertion-in-view-test)
                        (let ((*mt* #$EverythingPSC)
                              (*relevant-mt-function* #'relevant-mt-is-everything))
                          (ignore-errors (find-visible-assertions-cycl arg)))))))

;; [Clyc] 2026-12-29 (answers test asrtpos): with the assertion given, as its
;; sentence or as an assertion an earlier literal bound, the sentence is its
;; formula: (#$assertionSentence (#$isa #$Dog #$BiologicalSpecies) ?X),
;; (#$and (#$assertionMt ?A M) (#$assertionSentence ?A ?S)). Only the form
;; with the sentence given was answered.
(define-tuple-removal-module :removal-assertion-sentence-of #$assertionSentence
  (:fully-bound :anything)
  "(#$assertionSentence <assertion or its sentence> <sentence>)"
  "(#$assertionSentence (#$isa #$Dog #$BiologicalSpecies) ?X)"
  (asent)
  (let ((arg (formula-arg asent 1)))
    (remove-duplicates
     (mapcar (lambda (assertion)
               (list arg (ignore-errors (assertion-formula assertion))))
             (ignore-errors (clyc-assertions-of-sentence-arg
                             (if (assertion-p arg) arg (removal-formula-arg asent 1)))))
     :test #'equal)))

(macrolet ((assertion-attribute-module (name predicate example value-form)
             `(define-tuple-removal-module ,name ,predicate (:fully-bound :anything)
                ,(format nil "(~a <assertion> <value>)" predicate)
                ,example
                (asent)
                (let ((arg (formula-arg asent 1)))
                  (remove-duplicates
                   (loop for assertion in (clyc-assertions-of-sentence-arg arg)
                         for value = ,value-form
                         when value collect (list arg value))
                   :test #'equal)))))
  (assertion-attribute-module :removal-assertion-strength #$assertionStrength
    "(#$assertionStrength (#$isa #$Dog #$BiologicalSpecies) ?S)"
    (if (eq (assertion-strength assertion) :monotonic)
        #$Monotonic-JustificationStrength
        #$Default-JustificationStrength))
  (assertion-attribute-module :removal-assertion-id #$assertionID
    "(#$assertionID (#$isa #$Dog #$BiologicalSpecies) ?N)"
    (assertion-id assertion))
  (assertion-attribute-module :removal-assertion-justification-attribute #$assertionJustificationAttribute
    "(#$assertionJustificationAttribute (#$isa #$Dog #$BiologicalSpecies) ?X)"
    (if (asserted-assertion? assertion)
        #$AssertedBelief
        #$SupportedByMaterialImplication)))

;; (#$instancesOfDisjointCollections A B): some collection A is an instance
;; of is disjoint with one B is an instance of.
(define-tuple-removal-module :removal-instances-of-disjoint-collections #$instancesOfDisjointCollections
  (:fort :fort)
  "(#$instancesOfDisjointCollections <term> <term>)"
  "(#$instancesOfDisjointCollections #$PlanetMars #$Dog)"
  (asent)
  (destructuring-bind (a b) (formula-args asent)
    (let ((isas-a (minimal-collections (asserted-isa a)))
          (isas-b (minimal-collections (asserted-isa b))))
      ;; a term with itself: no answer on the server, whatever it is an
      ;; instance of
      (and (not (equal a b))
           (some (lambda (col-a)
                   (some (lambda (col-b) (ignore-errors (disjoint-with? col-a col-b))) isas-b))
                 isas-a)
           (list (list a b))))))

;; (#$conceptuallyRelated A B): the server's module for it
;; (removal-modules-conceptually-related) is not in LarKC. From 26 probes:
;; besides the stored facts, a term has what is stored for a collection it
;; is an instance of or a spec of ((#$conceptuallyRelated #$MonotonicallyFalse
;; ?X) gives #$TruthValue, stored for #$CycHLTruthValue;
;; #$AsymmetricBinaryPredicate has #$interArgDifferent from
;; #$IrreflexiveBinaryPredicate). Nothing is inherited at the second
;; argument, the facts are not read backwards, and with the first argument
;; open only the stored facts answer.
(defun clyc-conceptually-related-facts (term term-argnum)
  "[Clyc] What the facts say TERM is conceptually related to (TERM-ARGNUM 1) or
what they say is conceptually related to TERM (2). 2026-12-28, steps test
cachefam: a fact counts when its predicate is #$conceptuallyRelated or a spec
predicate of it, and, with its arguments exchanged, when its predicate is a
spec inverse. (That is what the server caches the spec predicates and spec
inverses of #$conceptuallyRelated for.) Microtheory relevance is the
caller's."
  (let ((values nil)
        (spec? (make-hash-table :test #'eq)))
    (flet ((spec-pred? (pred)
             (multiple-value-bind (value known?) (gethash pred spec?)
               (if known?
                   value
                   (setf (gethash pred spec?)
                         (or (eq pred #$conceptuallyRelated)
                             (and (fort-p pred)
                                  (ignore-errors (genl-predicate? pred #$conceptuallyRelated))
                                  t)))))))
      ;; facts with TERM in the same place; a term with a very large index
      ;; (a collection as second argument has its #$isa facts there) is asked
      ;; for the predicate itself only
      (if (> (or (ignore-errors (num-gaf-arg-index term term-argnum)) 0) 20000)
          (dolist (value (ignore-errors (pred-values term #$conceptuallyRelated term-argnum (if (= term-argnum 1) 2 1))))
            (pushnew value values :test #'equal))
          (dolist (assertion (ignore-errors (gather-gaf-arg-index term term-argnum)))
            (when (and (gaf-assertion? assertion)
                       (relevant-mt? (assertion-mt assertion))
                       (= (length (gaf-formula assertion)) 3)
                       (spec-pred? (gaf-predicate assertion)))
              (pushnew (gaf-arg assertion (if (= term-argnum 1) 2 1)) values :test #'equal))))
      ;; facts of a spec inverse, with TERM in the other place
      (dolist (inverse (ignore-errors (all-spec-inverses #$conceptuallyRelated)))
        (dolist (value (ignore-errors (pred-values term inverse (if (= term-argnum 1) 2 1) term-argnum)))
          (pushnew value values :test #'equal))))
    (nreverse values)))

(defun clyc-conceptually-related-values (a)
  "What A is conceptually related to: stated for it, or for a collection it is
an instance or a spec of."
  (let ((values nil))
    (dolist (upper (cons a (remove a (union (ignore-errors (all-isa a))
                                            (and (ignore-errors (collection? a))
                                                 (ignore-errors (all-genls a)))))))
      (when (fort-p upper)
        (dolist (value (clyc-conceptually-related-facts upper 1))
          (pushnew value values :test #'equal))))
    (nreverse values)))

;; [Clyc] 2026-12-26: every answer of the server, stored or inherited, with
;; either argument open or none, has the one support :conceptually-related
;; and no proof from the stored fact (sampsup, sampsup2, supfam). So this
;; module answers the stored facts too and is exclusive.
(defun removal-conceptually-related-expand (asent &optional sense)
  (declare (ignore sense))
  (let ((a (atomic-sentence-arg1 asent))
        (b (atomic-sentence-arg2 asent)))
    (dolist (tuple (cond ((fort-p a)
                          (mapcar (lambda (value) (list a value))
                                  (clyc-conceptually-related-values a)))
                         ((fort-p b)
                          (mapcar (lambda (value) (list value b))
                                  (clyc-conceptually-related-facts b 2)))))
      (let ((v-bindings (term-unify (formula-args asent) tuple t t)))
        (when v-bindings
          (removal-add-node (make-hl-support :conceptually-related
                                             (subst-bindings v-bindings asent))
                            v-bindings)))))
  nil)

(toplevel
  (inference-removal-module :removal-conceptually-related-inherited
    (list :sense :pos :predicate #$conceptuallyRelated
          :required-pattern (list :or
                                  (list #$conceptuallyRelated :fort :anything)
                                  (list #$conceptuallyRelated :not-fully-bound :fort))
          :exclusive 'removal-always-exclusive
          :supplants :all
          :cost 'clyc-conceptually-related-cost
          :completeness-pattern '(:call clyc-conceptually-related-completeness :input)
          :expand 'removal-conceptually-related-expand
          :documentation "(#$conceptuallyRelated <fort> <anything>), from what is stored for the
term or for a collection it is an instance or a spec of; with the first
argument open, the stored facts"
          :example "(#$conceptuallyRelated #$MonotonicallyFalse ?X)")))

;; A date and a kind of calendar interval. ASSUMPTION from two answers of the
;; server: (#$temporallySubsumes-InsType (#$YearFn 2012) #$CalendarMonth) and
;; (#$temporallySubsumedBy-InsType (#$MonthFn #$March (#$YearFn 2012))
;; #$CalendarYear) are true. Taken to compare the size of the date's own
;; interval with that of the kind.
(defun clyc-calendar-rank (type)
  (position type (list #$CalendarSecond #$CalendarMinute #$CalendarHour #$CalendarDay
                       #$CalendarMonth #$CalendarYear)))

(defun clyc-date-calendar-rank (date)
  (let ((date (if (nart-p date) (nart-el-formula date) date)))
    (and (consp date)
         (position (car date) (list #$SecondFn #$MinuteFn #$HourFn #$DayFn #$MonthFn #$YearFn)))))

(define-tuple-removal-module :removal-temporally-subsumes-ins-type #$temporallySubsumes-InsType
  (:fully-bound :fort)
  "(#$temporallySubsumes-InsType <date> <kind of calendar interval>)"
  "(#$temporallySubsumes-InsType (#$YearFn 2012) #$CalendarMonth)"
  (asent)
  (destructuring-bind (date type) (formula-args asent)
    (let ((date-rank (clyc-date-calendar-rank date)) (type-rank (clyc-calendar-rank type)))
      (and date-rank type-rank (> date-rank type-rank)
           (list (list date type))))))

(define-tuple-removal-module :removal-temporally-subsumed-by-ins-type #$temporallySubsumedBy-InsType
  (:fully-bound :fort)
  "(#$temporallySubsumedBy-InsType <date> <kind of calendar interval>)"
  "(#$temporallySubsumedBy-InsType (#$MonthFn #$March (#$YearFn 2012)) #$CalendarYear)"
  (asent)
  (destructuring-bind (date type) (formula-args asent)
    (let ((date-rank (clyc-date-calendar-rank date)) (type-rank (clyc-calendar-rank type)))
      (and date-rank type-rank (< date-rank type-rank)
           (list (list date type))))))

;; The parts of a microtheory: (#$mtMonad MT MONAD), (#$mtTimeIndex MT TIME),
;; (#$mtTimeParameter MT PARAMETER).
(defun clyc-mt-space-parts (mt)
  "The monad, time index and time parameter of the microtheory term MT."
  (let ((mt (if (nart-p mt) (nart-el-formula mt) mt)))
    (if (and (consp mt) (eq (car mt) #$MtSpace))
        (let ((monad nil) (index nil) (parameter nil))
          (dolist (part (rest mt))
            (cond ((and (consp part) (eq (car part) #$MtTimeDimFn))
                   (setf index (second part)))
                  ((and (consp part) (eq (car part) #$MtTimeWithGranularityDimFn))
                   (setf index (second part) parameter (third part)))
                  ((null monad) (setf monad part))))
          (values monad index parameter))
        (values mt nil nil))))

(define-tuple-removal-module :removal-mt-monad #$mtMonad (:fully-bound :anything)
  "(#$mtMonad <microtheory> <microtheory>)"
  "(#$mtMonad (#$MtSpace #$BaseKB (#$MtTimeDimFn #$Now)) ?M)"
  (asent)
  (let* ((mt (formula-arg asent 1))
         (monad (clyc-mt-space-parts mt)))
    (and monad (list (list mt monad)))))

(define-tuple-removal-module :removal-mt-time-index #$mtTimeIndex (:fully-bound :anything)
  "(#$mtTimeIndex <microtheory> <time interval>)"
  "(#$mtTimeIndex (#$MtSpace #$BaseKB (#$MtTimeDimFn (#$YearFn 2012))) ?T)"
  (asent)
  (let ((mt (formula-arg asent 1)))
    (multiple-value-bind (monad index) (clyc-mt-space-parts mt)
      (declare (ignore monad))
      ;; a microtheory with no time of its own holds always
      (list (list mt (or index #$Always-TimeInterval))))))

(define-tuple-removal-module :removal-mt-time-parameter #$mtTimeParameter (:fully-bound :anything)
  "(#$mtTimeParameter <microtheory> <time parameter>)"
  "(#$mtTimeParameter (#$MtSpace #$BaseKB (#$MtTimeWithGranularityDimFn (#$YearFn 2012) #$CalendarDay)) ?T)"
  (asent)
  (let ((mt (formula-arg asent 1)))
    (multiple-value-bind (monad index parameter) (clyc-mt-space-parts mt)
      (declare (ignore monad index))
      (and parameter (list (list mt parameter))))))

;; The nearest collections of a given type.
(define-tuple-removal-module :removal-nearest-genls-of-type #$nearestGenlsOfType
  (:fort :fort :anything)
  "(#$nearestGenlsOfType <collection> <collection type> <collection>)"
  "(#$nearestGenlsOfType #$Dog #$BiologicalTaxon ?X)"
  (asent)
  (destructuring-bind (col type &rest ignore) (formula-args asent)
    (declare (ignore ignore))
    (mapcar (lambda (genl) (list col type genl))
            (minimal-collections
             (remove-if-not (lambda (genl) (ignore-errors (isa? genl type)))
                            (remove col (all-genls col)))))))

(define-tuple-removal-module :removal-nearest-isa-of-type #$nearestIsaOfType
  (:fort :fort :anything)
  "(#$nearestIsaOfType <term> <collection type> <collection>)"
  "(#$nearestIsaOfType #$PlanetMars #$Collection ?X)"
  (asent)
  (destructuring-bind (term type &rest ignore) (formula-args asent)
    (declare (ignore ignore))
    (let ((candidates nil))
      (dolist (col (asserted-isa term))
        (dolist (genl (cons col (all-genls col)))
          (when (ignore-errors (isa? genl type))
            (pushnew genl candidates))))
      (mapcar (lambda (col) (list term type col))
              (minimal-collections candidates)))))

(define-tuple-removal-module :removal-nearest-common-genls-of-set #$nearestCommonGenlsOfSet
  (:fully-bound :anything)
  "(#$nearestCommonGenlsOfSet <set of collections> <collection>)"
  "(#$nearestCommonGenlsOfSet (#$TheSet #$GasGiant #$TerrestrialPlanet) ?X)"
  (asent)
  (let* ((set (formula-arg asent 1))
         (cols (clyc-el-set-items set)))
    (when (and cols (every #'fort-p cols))
      (let ((common (adjoin (first cols) (all-genls (first cols)))))
        (dolist (col (rest cols))
          (setf common (intersection common (adjoin col (all-genls col)))))
        (mapcar (lambda (col) (list set col))
                (minimal-collections common))))))

;; (#$cycLForSubL CYCL SUBL): the CycL term for a SubL object.
(define-tuple-removal-module :removal-cycl-for-subl #$cycLForSubL (:anything :fully-bound)
  "(#$cycLForSubL <CycL expression> <SubL expression>)"
  "(#$cycLForSubL ?X 5)"
  (asent)
  (let ((subl (formula-arg asent 2)))
    (list (list (list #$SubLQuoteFn subl) subl))))

;; (#$assertedArg1BinaryPreds COL PRED): some instance of COL has an asserted
;; fact of the binary predicate PRED with the instance first.
;; (#$assertedArg1BinaryPreds-Count COL PRED N): N instances have.
(defun clyc-asserted-arg1-binary-pred-counts (col &optional any-arity?)
  "An alist from predicate to the number of instances of COL with an asserted
fact of it: of binary predicates, or with ANY-ARITY? of all."
  (let ((counts nil)
        (instances (ignore-errors (all-fort-instances col)))
        (in-view? (assertion-in-view-test)))
    (when (<= (length instances) 5000)
      (dolist (instance instances)
        (let ((seen nil))
          (dolist (assertion (let ((*mt* #$EverythingPSC)
                                   (*relevant-mt-function* #'relevant-mt-is-everything))
                               (ignore-errors (gather-gaf-arg-index instance 1))))
            (when (and (gaf-assertion? assertion)
                       (funcall in-view? assertion)
                       (assertion-has-truth assertion :true)
                       (asserted-assertion? assertion))
              (let ((formula (gaf-formula assertion)))
                (when (and (or any-arity? (= 3 (length formula))) (fort-p (first formula)))
                  (pushnew (first formula) seen)))))
          (dolist (pred seen)
            (let ((entry (assoc pred counts)))
              (if entry (incf (cdr entry)) (push (cons pred 1) counts)))))))
    counts))

(define-tuple-removal-module :removal-asserted-arg1-binary-preds #$assertedArg1BinaryPreds
  (:fort :anything)
  "(#$assertedArg1BinaryPreds <collection> <binary predicate>)"
  "(#$assertedArg1BinaryPreds #$Planet ?P)"
  (asent)
  (let ((col (formula-arg asent 1)))
    (mapcar (lambda (entry) (list col (car entry)))
            (clyc-asserted-arg1-binary-pred-counts col))))

(define-tuple-removal-module :removal-asserted-arg1-binary-preds-count #$assertedArg1BinaryPreds-Count
  (:fort :anything :anything)
  "(#$assertedArg1BinaryPreds-Count <collection> <binary predicate> <integer>)"
  "(#$assertedArg1BinaryPreds-Count #$Planet ?P ?N)"
  (asent)
  (let* ((col (formula-arg asent 1))
         (pred (formula-arg asent 2))
         (counts (clyc-asserted-arg1-binary-pred-counts col)))
    ;; [Clyc] 2026-12-29 (answers test cntfam): a predicate that is given and
    ;; that no instance has a fact of counts 0 on the server; it had no answer.
    (if (and (fort-p pred) (not (assoc pred counts))
             (ignore-errors (collection? col))
             (ignore-errors (predicate? pred)))
        (list (list col pred 0))
        (mapcar (lambda (entry) (list col (car entry) (cdr entry))) counts))))

;; (#$assertedArg1BinaryPreds-CountMin COL PRED N): at least N instances have.
;; N must be given (the server answers nothing when it is open). As on the
;; server, a predicate of any arity counts here.
(define-tuple-removal-module :removal-asserted-arg1-binary-preds-count-min #$assertedArg1BinaryPreds-CountMin
  (:fort :anything :fully-bound)
  "(#$assertedArg1BinaryPreds-CountMin <collection> <binary predicate> <integer>)"
  "(#$assertedArg1BinaryPreds-CountMin #$Planet ?P 9)"
  (asent)
  (let ((col (formula-arg asent 1))
        (n (formula-arg asent 3)))
    (when (integerp n)
      (loop for entry in (clyc-asserted-arg1-binary-pred-counts col t)
            when (>= (cdr entry) n)
              collect (list col (car entry) n)))))

;; [Clyc] NEW 2026-12-29 (sweep valpreds, steps test cntset).
;; (#$assertionCountForTermsInSet N (#$TheSet T ...)): the number of
;; assertions that mention one of the terms. Found by adding one kind of
;; assertion at a time to a new term on the server: each assertion in view
;; that the term's index holds counts once (a fact in either place, the same
;; fact in a second microtheory, a backward fact, a rule, a negated fact, a
;; deduced fact, the #$termOfUnit of a function term it is an argument of),
;; except those of #$comment and #$quotedIsa; with several terms an
;; assertion that mentions two of them counts once. A term must be a
;; constant or a stored function term: the server also counts for a number
;; (41,204 for 1), which Clyc keeps no index of, so nothing is answered then.
;; The number must be open: given, the server answers nothing.
(define-tuple-removal-module :removal-assertion-count-for-terms-in-set #$assertionCountForTermsInSet
  (:not-fully-bound (cons #$TheSet :fully-bound))
  "(#$assertionCountForTermsInSet <number> (#$TheSet <term> ...))"
  "(#$assertionCountForTermsInSet ?N (#$TheSet #$Dog #$Cat))"
  (asent)
  (let* ((set (formula-arg asent 2))
         (terms (mapcar (lambda (term)
                          (cond ((fort-p term) term)
                                ((consp term) (ignore-errors (find-nart term)))))
                        (rest set))))
    (when (every #'identity terms)
      (let ((seen (make-hash-table :test #'eq))
            (count 0))
        (dolist (term terms)
          (dolist (assertion (ignore-errors (all-term-assertions term)))
            (unless (gethash assertion seen)
              (setf (gethash assertion seen) t)
              (when (and (ignore-errors (relevant-mt? (assertion-mt assertion)))
                         (not (and (gaf-assertion? assertion)
                                   (member (gaf-predicate assertion)
                                           (list #$comment #$quotedIsa)))))
                (incf count)))))
        (list (list count set))))))

;; [Clyc] NEW 2026-12-29 (sweep quat, answers test substfam).
;; (#$formulaSubstitutionFor NEW OLD RESULT FORMULA): RESULT is FORMULA with
;; NEW in every place of OLD, the operator and the inside of function terms
;; included; a formula that is just OLD gives NEW. The result is the third
;; argument, not the last, so the module for predicates of functions
;; (:removal-function-value) does not serve it. The other places must be
;; given, as on the server.
(define-tuple-removal-module :removal-formula-substitution-for #$formulaSubstitutionFor
  (:fully-bound :fully-bound :anything :fully-bound)
  "(#$formulaSubstitutionFor <new term> <old term> <result> <formula>)"
  "(#$formulaSubstitutionFor #$Cat #$Dog ?X (#$isa #$Dog #$Collection))"
  (asent)
  (let* ((new (formula-arg asent 1))
         (old (nart-expand (formula-arg asent 2)))
         (formula (nart-expand (formula-arg asent 4)))
         (result (subst new old formula :test #'equal))
         (given (formula-arg asent 3)))
    (list (list new (formula-arg asent 2)
                (if (and (fully-bound-p given) (equal (nart-expand given) result))
                    given
                    result)
                (formula-arg asent 4)))))

;; [Clyc] NEW 2026-12-29 (sweeps unary and tern, answers test cntfam): three
;; more predicates the server works out.
;; (#$startOffset BIG LITTLE N): LITTLE is found N characters from the start
;; of BIG, case counting; every place, and for the empty string every place
;; up to the last character.
(define-tuple-removal-module :removal-start-offset #$startOffset (:string :string :anything)
  "(#$startOffset <string> <substring> <offset>)"
  "(#$startOffset \"abcabc\" \"bc\" ?N)"
  (asent)
  (let ((big (formula-arg asent 1)) (little (formula-arg asent 2)))
    (when (and (stringp big) (stringp little))
      (if (zerop (length little))
          (loop for n from 0 to (length big) collect (list big little n))
          (loop for n from 0 to (- (length big) (length little))
                when (string= little big :start2 n :end2 (+ n (length little)))
                  collect (list big little n))))))

;; (#$mtCardinalityForTerm MT TERM N): N assertions of MT itself mention
;; TERM, a constant or a stored function term. The number must be open (the
;; server answers nothing when it is given).
(define-tuple-removal-module :removal-mt-cardinality-for-term #$mtCardinalityForTerm
  (:fort :fully-bound :not-fully-bound)
  "(#$mtCardinalityForTerm <microtheory> <term> <number of assertions>)"
  "(#$mtCardinalityForTerm #$UniverseDataMt #$PlanetMars ?N)"
  (asent)
  (let* ((mt (formula-arg asent 1))
         (term (formula-arg asent 2))
         (fort (cond ((fort-p term) term)
                     ((consp term) (ignore-errors (find-nart term))))))
    (when (and fort (ignore-errors (isa-mt? mt)) (variable-p (formula-arg asent 3)))
      (list (list mt term
                  (count-if (lambda (assertion) (eq (assertion-mt assertion) mt))
                            (ignore-errors (all-term-assertions fort))))))))

;; (#$setOrCollectionIntersection2 RESULT SET1 SET2) for two written-out
;; sets: what is in both, #$TheEmptySet when nothing is.
(define-tuple-removal-module :removal-set-or-collection-intersection-2 #$setOrCollectionIntersection2
  (:anything (cons #$TheSet :fully-bound) (cons #$TheSet :fully-bound))
  "(#$setOrCollectionIntersection2 <set> (#$TheSet ...) (#$TheSet ...))"
  "(#$setOrCollectionIntersection2 ?X (#$TheSet #$Dog #$Cat) (#$TheSet #$Dog #$PlanetMars))"
  (asent)
  (let* ((given (formula-arg asent 1))
         (set-1 (formula-arg asent 2)) (set-2 (formula-arg asent 3))
         (common (remove-duplicates
                  (remove-if-not (lambda (x) (member x (rest set-2) :test #'equal)) (rest set-1))
                  :test #'equal))
         (result (if common (cons #$TheSet common) #$TheEmptySet)))
    (list (list (if (and (consp given) (eq (first given) #$TheSet) (fully-bound-p given)
                         (null (set-exclusive-or (rest given) common :test #'equal)))
                    given
                    result)
                set-1 set-2))))

;; (#$setOfListWithSameMemberInPos SET N LISTS): a set of those of LISTS
;; that have the same member in place N.
(define-tuple-removal-module :removal-set-of-list-with-same-member-in-pos #$setOfListWithSameMemberInPos
  (:anything :fully-bound :fully-bound)
  "(#$setOfListWithSameMemberInPos <set> <integer> <set of lists>)"
  "(#$setOfListWithSameMemberInPos ?S 1 (#$TheSet (#$TheList 1 2) (#$TheList 1 3) (#$TheList 2 3)))"
  (asent)
  (destructuring-bind (set n lists) (formula-args asent)
    (declare (ignore set))
    (let ((items (clyc-el-set-items lists))
          (groups nil))
      (when (and (integerp n) (plusp n)
                 (every (lambda (item) (and (consp item) (eq (car item) #$TheList))) items))
        (dolist (item items)
          (when (< n (length item))
            (let* ((key (nth n item))
                   (entry (assoc key groups :test #'equal)))
              (if entry
                  (push item (cdr entry))
                  (push (list key item) groups)))))
        (mapcar (lambda (entry) (list (cons #$TheSet (cdr entry)) n lists))
                groups)))))

;; (#$maximalConsistentSubsets SET SUBSET): a largest subset of the
;; collections in SET in which no two are disjoint.
(define-tuple-removal-module :removal-maximal-consistent-subsets #$maximalConsistentSubsets
  (:fully-bound :anything)
  "(#$maximalConsistentSubsets <set of collections> <set>)"
  "(#$maximalConsistentSubsets (#$TheSet #$Dog #$Cat #$Animal) ?X)"
  (asent)
  (let* ((set (formula-arg asent 1))
         (cols (clyc-el-set-items set))
         (n (length cols))
         (consistent nil))
    (when (and cols (<= n 12) (every #'fort-p cols))
      (dotimes (mask (ash 1 n))
        (let ((subset (loop for i from 0 below n
                            when (logbitp i mask) collect (nth i cols))))
          (when (and subset
                     (loop for (a . rest) on subset
                           never (some (lambda (b) (ignore-errors (disjoint-with? a b))) rest)))
            (push subset consistent))))
      (mapcar (lambda (subset) (list set (cons #$TheSet subset)))
              (remove-if (lambda (subset)
                           (some (lambda (other)
                                   (and (not (eq other subset))
                                        (subsetp subset other)
                                        (< (length subset) (length other))))
                                 consistent))
                         consistent)))))

;;; [Clyc] Predicates answered by computation alone. The original declares such
;;; a predicate "solely specific" where its modules are defined (#$isa,
;;; #$elementOf, #$natFunction, #$assertedSentence and twenty more in the
;;; ported files); for the modules whose files LarKC did not ship those
;;; declarations are lost with them. Without one the generic lookup of stored
;;; facts applies to the open literal, finds nothing and counts as a complete
;;; answer, and a conjunction is given up before the other literal has bound
;;; the variable: (#$and (#$isa ?B #$Planet) (#$nearestIsa ?B ?X)) gave nothing
;;; (answers test modjoin, 38 such questions). These are the predicates with a
;;; module written here and no stored fact in the OpenCyc 4.0 KB. They are
;;; kept apart from the original's set (CLYC-COMPUTED-ONLY-PREDICATE?) and
;;; only the generic modules for a positive literal are withheld: declared
;;; solely specific, (#$not (#$equalSymbols a b)) lost the generic module
;;; that answers it (steps test metafam).
(toplevel
  (dolist (predicate
           (list
          #$admittedArgument #$admittedSentence #$argN
          #$assertedArg1BinaryPreds #$assertedArg1BinaryPreds-Count
          #$assertedArg1BinaryPreds-CountMin #$assertedMoreSpecifically
          #$assertionArguments #$assertionAssertDate #$assertionAssertTime
          #$assertionDeductions #$assertionDirection #$assertionMt
          #$assertionSentence #$assertionTruth #$concatenateStrings
          #$consistent #$constantGUID #$constantID #$constantName
          #$cycLForSubL #$deductionSupports #$equalSymbols #$extentCardinality
          #$formulaArity #$instancesOfDisjointCollections #$ist #$ist-Asserted
          #$kbSentence #$knownSentence #$sourceSentence #$maximalConsistentSubsets
          ;; (the three the :sksi extension answers; no stored fact either)
          #$sksiSentence #$sksiUnknownSentence #$sourceUnknownSentence #$sksRegistered
          #$memberOfList #$mtMonad #$mtTimeIndex #$mtTimeParameter #$mtVisible
          #$myCreationDate #$nearestArgIsa #$nearestCommonGenlMt
          #$nearestCommonGenls #$nearestCommonGenlsOfSet #$nearestCommonIsa
          #$nearestCommonSpecs #$nearestDifferentGenls #$nearestDifferentIsa
          #$nearestGenlMt #$nearestGenlPreds #$nearestGenls
          #$nearestGenlsOfType #$nearestIsa #$nearestIsaOfType
          #$nthLargestElement #$nthSmallestElement #$operatorFormulas
          #$regexStringMatch #$regexSubstringMatch
          #$setOfListWithSameMemberInPos #$strongestAssertedSentence
          #$temporallySubsumedBy-InsType #$temporallySubsumes-InsType
          #$termChosen #$termExternalIDString #$unknownSentence))
    (clyc-note-computed-only-predicate predicate))
  ;; and every predicate of a module made by DEFINE-TUPLE-REMOVAL-MODULE,
  ;; but the ones that have stored facts as well
  (dolist (predicate *clyc-tuple-module-predicates*)
    (unless (member predicate (list #$conceptuallyRelated #$definingTimeUnit #$duration
                                    #$genlInverse #$genlMt #$genls #$isa #$negationInverse
                                    #$negationPreds #$quotedIsa #$subsetOf))
      (clyc-note-computed-only-predicate predicate))))

;; [Clyc] NEW 2026-12-29. A preference of the server's that came with the file
;; LarKC did not ship (removal-modules-term-strings), read off the levels of
;; its join-ordered tactics (tactic sets tqo, tqo2): a literal of
;; #$termStrings or of any predicate under it (#$nameString, #$prettyString,
;; #$givenNames, ... 31 asked, all the same) with both arguments open is
;; grossly dispreferred as the place to start a join: the strings of a term
;; are in part made on demand, so listing them all misses most. With either
;; argument given it is preferred. #$termStrings and #$wordStrings themselves
;; have no tactic at all when fully open on the server (disallowed).
(defun term-strings-pos-preference (asent bindable-vars strategic-context)
  (declare (ignore bindable-vars strategic-context))
  (let ((predicate (atomic-sentence-predicate asent)))
    (cond ((not (and (fort-p predicate)
                     (el-binary-formula-p asent)
                     (not (fully-bound-p (atomic-sentence-arg1 asent)))
                     (not (fully-bound-p (atomic-sentence-arg2 asent)))))
           nil)
          ((or (eq predicate #$termStrings) (eq predicate #$wordStrings))
           :disallowed)
          ((ignore-errors (genl-predicate? predicate #$termStrings))
           :grossly-dispreferred)
          (t nil))))

(toplevel
  (inference-preference-module :term-strings-open-pos
    (list :sense :pos
          :required-pattern '(:fully-bound :not-fully-bound :not-fully-bound)
          :preference 'term-strings-pos-preference)))

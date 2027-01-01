#|
  Copyright (c) 2019 White Flame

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


;; (defun nart-hl-formula (nart) ...) -- commented declareFunction, no body, Cyc API

;; commented declareFunction, but body present in Java -- ported for reference
;; [Clyc] The table lookup was stripped (871). NEW: an EQUAL hash table from
;; HL formula to NART, filled from every NART on first use and again whenever
;; the number of NARTs has changed. Constants and nested NARTs in a formula
;; are unique objects, so EQUAL compares them by identity.
(defglobal *nart-hl-formula-lookup-table* nil)
(defglobal *nart-hl-formula-lookup-table-count* -1)

(defun nart-hl-formula-table-lookup (nart-hl-formula)
  (unless (and *nart-hl-formula-lookup-table*
               (= *nart-hl-formula-lookup-table-count* (nart-count)))
    (rebuild-nart-lookup-tables))
  (values (gethash nart-hl-formula *nart-hl-formula-lookup-table*)))

(defglobal *nart-functor-lookup-table* nil
  "[Clyc] An EQ hash table from a functor to the NARTs whose formula it heads.")

(defun rebuild-nart-lookup-tables ()
  (let ((table (make-hash-table :test #'equal :size (max 16 (nart-count))))
        (functor-table (make-hash-table :test #'eq)))
    (do-id-index (id nart (do-narts-table))
      (let ((formula (nart-hl-formula nart)))
        (when (consp formula)
          (setf (gethash formula table) nart)
          (push nart (gethash (car formula) functor-table)))))
    (setf *nart-hl-formula-lookup-table* table
          *nart-functor-lookup-table* functor-table
          *nart-hl-formula-lookup-table-count* (nart-count))))

(defun narts-with-functor (functor)
  "[Clyc] The NARTs whose HL formula has FUNCTOR as its operator."
  (unless (and *nart-functor-lookup-table*
               (= *nart-hl-formula-lookup-table-count* (nart-count)))
    (rebuild-nart-lookup-tables))
  (values (gethash functor *nart-functor-lookup-table*)))

(defun nart-lookup (nart-hl-formula)
  "[Cyc] Return the NART implementing NART-HL-FORMULA, or NIL if none is present.
No substitutions for sub-NARTs are performed."
  (if (and (not *bootstrapping-kb?*)
           (or (not (reifiable-functor? (nat-functor nart-hl-formula)))
               (not (fully-bound-p nart-hl-formula))))
      nil
      (or (nart-hl-formula-table-lookup nart-hl-formula)
          ;; [Clyc] see NART-LOOKUP-COMMUTATIVE below
          (nart-lookup-commutative nart-hl-formula))))

;; [Clyc] NEW. The arguments of a commutative function have no order, and the
;; canonicalizer sorts them. The NARTs of the OpenCyc KB keep theirs in an
;; order this canonicalizer does not reproduce (it follows Cycorp's internal
;; ids, which the dump does not have: #$SubLList comes before #$SubLAtom
;; though its id here is the greater). So a sorted formula missed its NART,
;; a second NART was made for the same term, and a fact about the first
;; could not be found or removed. When the plain lookup fails for such a
;; function, the other orders are tried; and the same for a term with a
;; #$TheSet among its arguments, whose elements have no order either.
(defun unordered-term-p (term)
  "Whether the order of TERM's arguments means nothing: a #$TheSet, or a
term of a commutative function."
  (and (consp term)
       (listp (cdr (last term)))
       (or (eq (first term) #$TheSet)
           (and (fort-p (first term)) (commutative-relation? (first term))))))

(defun terms-equal-modulo-order? (term1 term2)
  "Whether TERM1 and TERM2 are the same but for the order of the arguments
of the unordered terms in them."
  (cond ((equal term1 term2) t)
        ((not (and (consp term1) (consp term2))) nil)
        ((not (and (listp (cdr (last term1))) (listp (cdr (last term2))))) nil)
        ((/= (length term1) (length term2)) nil)
        ((not (equal (first term1) (first term2))) nil)
        ((unordered-term-p term1)
         (let ((remaining (copy-list (rest term2))))
           (and (every (lambda (arg)
                         (let ((match (find arg remaining :test #'terms-equal-modulo-order?)))
                           (when match
                             (setf remaining (remove match remaining :count 1 :test #'eq))
                             t)))
                       (rest term1))
                (null remaining))))
        (t (every #'terms-equal-modulo-order? (rest term1) (rest term2)))))

;; [Clyc] NEW: the test by which a stored fact is recognized as the one a
;; formula asks for. A #$TheSet written as an argument of a stored fact
;; keeps the order its elements had when Cycorp built the KB, and the
;; canonicalizer sorts them otherwise, so such a fact could be neither found
;; nor removed by its own formula.
(defun gaf-formulas-match? (stored sought)
  (or (equal stored sought)
      (and (consp sought)
           (some #'consp (rest sought))
           (tree-find-if #'unordered-term-p (rest sought))
           (equal (first stored) (first sought))
           (= (length stored) (length sought))
           (every #'terms-equal-modulo-order? (rest stored) (rest sought)))))

(defun nart-lookup-commutative (nart-hl-formula)
  (let ((functor (nat-functor nart-hl-formula))
        (args (rest nart-hl-formula)))
    (when (and (fort-p functor)
               (listp (cdr (last args)))
               ;; something in the formula has no order
               (tree-find-if #'unordered-term-p nart-hl-formula))
      (if (and (<= 2 (length args) 5)
               (unordered-term-p nart-hl-formula)
               (notany #'consp args))
          ;; a few plain arguments: try each order
          (labels ((try (chosen remaining)
                     (if (null remaining)
                         (nart-hl-formula-table-lookup (cons functor (reverse chosen)))
                         (loop for tail on remaining
                               for arg = (car tail)
                               thereis (try (cons arg chosen)
                                            (append (ldiff remaining tail) (cdr tail)))))))
            (try nil args))
          ;; otherwise look through the function's terms
          (dolist (assertion (let ((*relevant-mt-function* #'relevant-mt-is-everything)
                                   (*mt* #$EverythingPSC))
                               (ignore-errors (gather-function-extent-index functor))))
            (let* ((nart (gaf-arg assertion 1))
                   (formula (and (nart-p nart) (nart-hl-formula nart))))
              (when (and formula (terms-equal-modulo-order? nart-hl-formula formula))
                (return nart))))))))

(defun naut-p (object)
  "[Cyc] Return T iff OBJECT is a datastructure implementing a non-atomic unreified term (NAUT).
By definition, this satisfies CYCL-NAT-P but not NART-P."
  (and (possibly-naut-p object)
       (cycl-nat-p object)))

;; (defun invalid-nart? (nart &optional robust?) ...) -- commented declareFunction, no body
;; (defun invalid-nart-robust? (nart) ...) -- commented declareFunction, no body
;; [Clyc] Stripped in LarKC. The HL formula of NART with any NARTs nested in it
;; expanded to their formulas in turn.
(defun nart-el-formula (nart)
  (labels ((expand (object)
             (cond ((nart-p object) (expand (nart-hl-formula object)))
                   ((consp object) (cons (expand (car object)) (expand (cdr object))))
                   (t object))))
    ;; [Clyc] NIL for what is no NART, as on the server (it signalled an error)
    ;; [Clyc] 2026-12-29 (apifort): and a constant comes back as it is.
    (cond ((nart-p nart) (expand (nart-hl-formula nart)))
          ((constant-p nart) nart)
          (t nil))))

;; commented declareFunction, but body present in Java -- ported for reference
(defun find-nart (nart-hl-formula)
  "[Cyc] Return the nart implementing NART-HL-FORMULA, or NIL if none is present.
Substitutions for existing sub-NARTs are performed."
  ;; [Clyc] 2026-12-31 (apisweep1): NIL for what is no function term
  ;; formula, as the server answers; the type declaration signalled.
  (unless (possibly-naut-p nart-hl-formula) (return-from find-nart nil))
  (let ((nart (nart-substitute nart-hl-formula)))
    (and (nart-p nart)
         nart)))

;; (defun random-nart (&optional test) ...) -- commented declareFunction, no body, Cyc API
;;; [Clyc] Creating NARTs. The three functions below had no bodies in LarKC,
;;; and neither did the storage code under them. This is NEW. A NART is made
;;; in four steps: reserve an id and make the handle, record its HL formula,
;;; give it an empty index, and assert (#$termOfUnit <nart> <formula>) in
;;; #$BaseKB, which is where the OpenCyc 4.0 KB keeps those assertions and what
;;; puts the NART into the argument indexes of the terms in its formula.

(deflexical *term-of-unit-defining-mt* #$BaseKB)

(defun nart-note-new-in-lookup-tables (nart nart-hl-formula)
  "Keep the lookup tables current without rebuilding them."
  (when (and *nart-hl-formula-lookup-table*
             (= *nart-hl-formula-lookup-table-count* (1- (nart-count))))
    (setf (gethash nart-hl-formula *nart-hl-formula-lookup-table*) nart)
    (push nart (gethash (car nart-hl-formula) *nart-functor-lookup-table*))
    (setf *nart-hl-formula-lookup-table-count* (nart-count))))

(defun kb-create-nart (nart-hl-formula)
  "Make a NART for NART-HL-FORMULA, whose own function subterms are already
reified, and assert its #$termOfUnit. Returns the NART."
  (let* ((id (id-index-reserve *nart-from-id*))
         (nart (make-nart-shell id)))
    (register-kb-object-content *nart-hl-formula-manager* id (copy-tree nart-hl-formula))
    (reset-nart-index nart (new-simple-index))
    (nart-note-new-in-lookup-tables nart nart-hl-formula)
    (hl-assert-as-kb-assertion (make-gaf-cnf (list #$termOfUnit nart (copy-tree nart-hl-formula)))
                               *term-of-unit-defining-mt* :monotonic :forward nil)
    nart))

(defun hl-find-or-create-nart (nart-hl-formula)
  (or (nart-lookup nart-hl-formula)
      (kb-create-nart nart-hl-formula)))

(defun tl-find-or-create-nart (nart-hl-formula)
  (hl-find-or-create-nart nart-hl-formula))

(defun find-or-create-nart (nart-hl-formula)
  "[Cyc] Return the NART implementing NART-HL-FORMULA, creating it and the NARTs
of its reifiable closed subterms if they do not exist."
  (labels ((reify (object top?)
             (cond ((nart-p object) object)
                   ((not (consp object)) object)
                   (t
                    (let ((formula (cons (car object)
                                         (let ((args nil) (rest (cdr object)))
                                           (loop while (consp rest)
                                                 do (push (reify (pop rest) nil) args))
                                           (nreconc args rest)))))
                      (if (or top?
                              (and (reifiable-functor? (car formula))
                                   (fully-bound-p formula)
                                   (not (tree-find-if #'cyc-var? formula))))
                          (hl-find-or-create-nart formula)
                          formula))))))
    (reify nart-hl-formula t)))

(defun remove-dependent-narts (fort)
  "[Cyc] Remove all current NARTs which are functions of FORT."
  (declare (type fort-p fort))
  (let ((dependencies (dependent-narts fort)))
    (dolist (dependent dependencies)
      ;; missing-larkc 30883 -- likely a predicate gating whether the dependent
      ;; should actually be removed (candidates: useful-nart?, invalid-nart?,
      ;; nart-specified-to-be-retained?, all commented-out in this same file)
      ;; [Clyc] The stripped test (30883) is taken as true: a NART cannot
      ;; outlive a term in its formula.
      (when t
        (must (not (eq fort dependent))
              "A horrible and gross circularity has occurred -- ~s is a dependent of itself!" fort)
        (cyc-kill dependent)))))

;; [Clyc] Had no body in LarKC. Removes NART's assertions, its formula and its
;; handle. TMS-REMOVE-ASSERTION leaves a #$termOfUnit assertion in place (see
;; TMS-REMOVE-ASSERTION-INT-2), as in Cyc, where the #$afterRemoving hook
;; REMOVE-TERM-OF-UNIT finishes the job; so both are written here.
(defvar *narts-being-removed* nil)

(defun remove-nart (nart)
  (when (and (valid-nart? nart)
             (not (member nart *narts-being-removed*)))
    (let* ((*narts-being-removed* (cons nart *narts-being-removed*))
           (formula (nart-hl-formula nart))
           (id (nart-id nart))
           (assertions (let ((*relevant-mt-function* #'relevant-mt-is-everything)
                             (*mt* #$EverythingPSC))
                         (gather-index nart t)))
           (tou-assertions (remove-if-not (lambda (assertion)
                                            (and (valid-assertion assertion)
                                                 (tou-assertion? assertion)
                                                 (eq nart (gaf-arg1 assertion))))
                                          assertions)))
      (dolist (assertion assertions)
        (when (valid-assertion assertion)
          (tms-remove-assertion assertion)))
      (dolist (assertion tou-assertions)
        (when (valid-assertion assertion)
          (remove-term-indices assertion)
          (remove-assertion assertion)))
      (when (and *nart-hl-formula-lookup-table* (consp formula))
        (remhash formula *nart-hl-formula-lookup-table*)
        (setf (gethash (car formula) *nart-functor-lookup-table*)
              (delete nart (gethash (car formula) *nart-functor-lookup-table*))))
      (deregister-kb-object-content *nart-hl-formula-manager* id)
      (deregister-kb-object-content *nart-index-manager* id)
      (id-index-remove *nart-from-id* id)
      (when *nart-hl-formula-lookup-table*
        (setf *nart-hl-formula-lookup-table-count* (nart-count)))
      (reset-nart-id nart nil)))
  nil)

(defun remove-term-of-unit (argument assertion)
  "The #$afterRemoving hook of #$termOfUnit: a NART goes with its defining assertion."
  (declare (ignore argument))
  (when (gaf-assertion? assertion)
    (let ((nart (gaf-arg1 assertion)))
      (when (nart-p nart)
        (remove-nart nart))))
  nil)

(defun nart-expand (object)
  "[Cyc] Recursively expand all NARTs in OBJECT into their EL forms (NAUTs)."
  (if (tree-find-if #'nart-p object)
      (transform object #'nart-p #'nart-el-formula)
      object))

(defun nart-substitute (object)
  "[Cyc] Substitute into OBJECT as many NARTs as possible.
If the entire formula can be converted to a NART, it will.
Returns OBJECT itself if no substitutions can be made."
  (if (possibly-naut-p object)
      (nart-substitute-recursive object)
      object))

;; commented declareFunction, but body present in Java -- ported for reference
(defun nart-substitute-recursive (tree)
  (if (subl-escape-p tree)
      tree
      (let ((result tree))
        (if (contains-nat-formula-as-element? tree)
            (let ((new-tree (copy-list tree)))
              (do ((list new-tree (cdr list)))
                  ((atom list)
                   (setf result new-tree))
                (let ((arg (car list)))
                  (when (nat-formula-p arg)
                    (let ((sub-nart (nart-substitute-recursive arg)))
                      (when sub-nart
                        (rplaca list sub-nart)))))))
            (setf result tree))
        (let ((nart (nart-lookup result)))
          (if (nart-p nart)
              nart
              result)))))

;; commented declareFunction, but body present in Java -- ported for reference
(defun contains-nat-formula-as-element? (list)
  "[Cyc] Return T iff LIST contains at least one element that could be reified as a nart. It does not consider whether LIST itself could be reified as a nart, and it does not look deeper than one level of nesting."
  (do ((rest list (cdr rest)))
      ((atom rest))
    (when (nat-formula-p (car rest))
      (return t))))

;; (defun nart-with-functor-p (functor nart) ...) -- commented declareFunction, no body
;; (defun nart-checkpoint-p (object) ...) -- commented declareFunction, no body
;; (defun new-nart-checkpoint () ...) -- commented declareFunction, no body
;; (defun nart-checkpoint-current? (checkpoint) ...) -- commented declareFunction, no body
;; (defun nart-dump-id (nart) ...) -- commented declareFunction, no body

(defparameter *nart-dump-id-table* nil)

(defun find-nart-by-dump-id (dump-id)
  "[Cyc] Return the NART with DUMP-ID during a KB load."
  (find-nart-by-id dump-id))

;; Reconstructed from Internal Constants: $sym29$CLET + $list30 =
;;   ((*NART-DUMP-ID-TABLE* (CREATE-NART-DUMP-ID-TABLE))
;;    (*CFASL-NART-HANDLE-FUNC* 'NART-DUMP-ID))
;; CREATE-NART-DUMP-ID-TABLE is registered as a macro-helper for
;; WITH-NART-DUMP-ID-TABLE in nart-handles.java
;; (access_macros.register_macro_helper $sym17$CREATE_NART_DUMP_ID_TABLE
;;                                      $sym18$WITH_NART_DUMP_ID_TABLE).
;; Parallel to with-assertion-dump-id-table in assertions-high.lisp.
(defmacro with-nart-dump-id-table (&body body)
  `(let ((*nart-dump-id-table* (create-nart-dump-id-table))
         (*cfasl-nart-handle-func* 'nart-dump-id))
     ,@body))

;; (defun useful-nart? (nart) ...) -- commented declareFunction, no body
;; (defun useless-nart? (nart) ...) -- commented declareFunction, no body
;; (defun nart-specified-to-be-retained? (nart) ...) -- commented declareFunction, no body
;; (defun skolemize-forward-nart? (nart) ...) -- commented declareFunction, no body
;; (defun nart-independent-assertions (nart) ...) -- commented declareFunction, no body
;; (defun nart-independent-assertions-internal (nart) ...) -- commented declareFunction, no body
;; (defun nart-id-from-recipe (recipe) ...) -- commented declareFunction, no body
;; (defun nart-knows-its-hl-formula? (nart) ...) -- commented declareFunction, no body
;; (defun all-narts-know-their-hl-formulas? () ...) -- commented declareFunction, no body
;; (defun narts-that-dont-know-their-hl-formulas () ...) -- commented declareFunction, no body
;; (defun nart-findable-by-hl-formula? (nart) ...) -- commented declareFunction, no body

;; Orphan Internal Constants from stripped function bodies:
;;   $sym27$NON_NEGATIVE_INTEGER_P -- checkType inside a stripped fn (likely
;;     find-nart-by-dump-id originally had a non-negative-integer-p type check)
;;   $list28 (CHECKPOINT-COUNT CHECKPOINT-NEXT-ID) -- accessor list for the
;;     stripped nart-checkpoint defstruct (slots removed with the body)
;;   $sym31$RELEVANT_MT_IS_EVERYTHING + $const32$EverythingPSC -- (with-all-mts ...)
;;     expansion that lived inside nart-independent-assertions-internal
;;   $sym33$NART_INDEPENDENT_ASSERTIONS_INTERNAL -- self-reference inside the
;;     stripped nart-independent-assertions wrapper
;;   $str34 "Looking for bad narts" + $sym35$STRINGP + $kw36$SKIP +
;;     $list37 (gensyms START END DELTA) -- progress-reporting macro expansion
;;     inside one of the stripped narts-walk functions



;;; Cyc API registrations

(register-cyc-api-function 'nart-hl-formula '(nart)
    "Return the hl formula of this NART."
    '((nart nart-p))
    '((nil-or consp)))


(register-cyc-api-function 'naut-p '(object)
    "Return T iff OBJECT is a datastructure implementing a non-atomic unreified term (NAUT).
   By definition, this satisies @xref CYCL-NAT-P but not @xref NART-P."
    'nil
    '(booleanp))


(register-cyc-api-function 'nart-el-formula '(nart)
    "Return the el formula of this NART."
    '((nart nart-p))
    '((nil-or consp)))


(register-cyc-api-function 'random-nart '(&optional (test (function true)))
    "Return a randomly chosen NART that satisfies TEST"
    'nil
    '(nart-p))


(define-obsolete-register 'hl-find-or-create-nart '(cyc-find-or-create-nart))


(define-obsolete-register 'find-or-create-nart '(hl-find-or-create-nart))


(register-cyc-api-function 'remove-nart '(nart)
    "Remove NART from the KB."
    '((nart nart-p))
    '(null))

;;; [Clyc] The #$afterAdding hook of #$termOfUnit. The KB names ADD-TERM-OF-UNIT;
;;; LarKC has no such function. This is NEW, written to give what the OpenCyc
;;; 4.0 server gives a new NART: for each (#$resultIsa <function> <col>)
;;; assertion, a deduced (#$isa <nart> <col>) in that assertion's microtheory,
;;; supported by it and by the #$termOfUnit assertion; likewise #$genls from
;;; #$resultGenl. The argument-dependent result predicates (#$resultIsaArg and
;;; the like) are not handled.

;; The server derives result types only for a term whose arguments meet the
;; function's argument types, judged with every microtheory in view:
;; (#$TerritoryFn #$PlanetMars) gets none, because #$PlanetMars is not a
;; #$GeographicalAgent anywhere. Only #$argIsa on FORT arguments is checked.
;; [Clyc] 2026-12-30 (nartmerge2): the function term a constant is being
;; merged into. As an argument of a new term it passes the type test (the
;; server draws (#$milkTypeOfMammalType K (#$MilkFn K)) for K =
;; (#$MilkFn #$Cow) with #$Echidna merged into it); the other arguments
;; are tested as ever (no #$cityWithNameInGeoEntity for
;; (#$CityNamedFn "Juba" K), merges 56 and 78).
(defvar *clyc-type-test-exempt-term* nil)

(defun clyc-nart-with-own-result-types? (term)
  "[Clyc] TERM is a reified function term that has one of its function's
#$resultIsa collections among its stored types."
  (and (nart-p term)
       (let* ((formula (ignore-errors (nart-el-formula term)))
              (functor (and (consp formula) (car formula))))
         (and (fort-p functor)
              (let ((*relevant-mt-function* #'relevant-mt-is-everything)
                    (*mt* #$EverythingPSC))
                (let ((result-cols (ignore-errors (pred-values functor #$resultIsa 1 2))))
                  (and result-cols
                       (some (lambda (col) (member col result-cols))
                             (ignore-errors (pred-values term #$isa 1 2))))))
              t))))

(defun naut-args-well-typed-anywhere? (formula)
  (let ((functor (car formula))
        (*relevant-mt-function* #'relevant-mt-is-everything)
        (*mt* #$EverythingPSC))
    (loop for arg in (cdr formula)
          for argnum from 1
          ;; [Clyc] 2027-01-01 (steps test symnotisa, step fn-nest): an
          ;; argument that is a function term made without result types
          ;; fails, also when a type that the place wants was asserted of
          ;; it afterwards: with (F B) made ill typed and then
          ;; (#$isa (F B) KA) asserted, the server gives (F (F B)) no
          ;; result type.
          always (or (and *clyc-type-test-exempt-term*
                          (eq arg *clyc-type-test-exempt-term*))
                     (and (nart-p arg)
                          (gethash arg (symbol-value '*clyc-narts-made-without-result-types*))
                          (return nil))
                     ;; [Clyc] 2027-01-01 (steps test nestres): an argument
                     ;; that is a function term with result types of its
                     ;; own passes, whatever they are to the type of the
                     ;; place. The server gives (OC (FA Y)) the result
                     ;; types of OC when FA's result type is unrelated to
                     ;; OC's argument type or above it (a disjoint one is
                     ;; refused before), and none when (FA Y) has none.
                     (clyc-nart-with-own-result-types? arg)
                     (and (not (fort-p arg))
                          ;; [Clyc] 2026-12-30 (countforms test strarg):
                          ;; a string is not known to be of a type. The
                          ;; server draws nothing that is not
                          ;; decontextualized for a new
                          ;; (#$CityNamedFn "Zzzq" #$Sudan), whose first
                          ;; place wants a #$ProperNameString, nor for
                          ;; (#$LinkGrammarLinkFn "Zq") (a
                          ;; #$CharacterString); the 5,365 stored
                          ;; #$CityNamedFn terms have no
                          ;; #$cityWithNameInGeoEntity fact. A number
                          ;; passes ((#$StringOfLengthFn 77): 13
                          ;; deductions on both).
                          (or (not (stringp arg))
                              (let ((cols (remove-if-not #'fort-p (argn-isa functor argnum))))
                                ;; (fnisa1: and where it wants a
                                ;; #$SubLString itself, as
                                ;; (#$VNVerbClassFn-Version2_0 "abc"); with
                                ;; the genls of #$SubLString let through
                                ;; too, 74 lines of fnisa1 were lost)
                                (or (null cols)
                                    (member #$Thing cols)
                                    (member #$SubLString cols)))))
                     ;; [Clyc] everything is a #$Thing, also a new term
                     ;; whose collection has no genls yet
                     ;; [Clyc] 2026-12-29 (answers tests fnisa1, fngenls1:
                     ;; the result types of a term of each of 2,493
                     ;; functions): when the place has several types, one
                     ;; of them is enough. The server types
                     ;; (#$AboveGroundRegionFn #$OuterSpace), whose place
                     ;; wants an #$Underground and a #$Place, and
                     ;; (#$BroadcastOfSportsTeamEventFn
                     ;; #$LosAngelesLakersFranchise), which wants a team and
                     ;; a league. This asked for every type.
                     (let ((cols (remove-if-not #'fort-p (argn-isa functor argnum))))
                       (or (null cols)
                           ;; [Clyc] 2026-12-30 (countforms test objt, 48
                           ;; new terms of #$MobFn and #$ElectronicFn on
                           ;; collections of eight kinds): or the place has
                           ;; #$argGenl constraints and the argument meets
                           ;; them. The server gives (#$MobFn C) its result
                           ;; types for every C under #$TemporalThing, the
                           ;; function's #$arg1Genl, whether or not C is
                           ;; known to be an #$ObjectType, its #$arg1Isa;
                           ;; and (#$ElectronicFn C) for a C that is an
                           ;; #$ExistingObjectType or is under
                           ;; #$InformationStore.
                           (let ((genl-cols (remove-if-not #'fort-p (ignore-errors (argn-genl functor argnum)))))
                             (and genl-cols
                                  ;; (one of them is enough, as with the
                                  ;; isa types: objt2 line 45,
                                  ;; (#$AccessoryFn-Artifact
                                  ;; #$ObjectWithOpenAreaUnderneath), under
                                  ;; #$PartiallyTangible and not under
                                  ;; #$Artifact)
                                  (some (lambda (col) (ignore-errors (genl? arg col))) genl-cols)))
                           (some (lambda (col)
                                   (or (eq col #$Thing)
                                       (isa? arg col)
                                       ;; [Clyc] 2026-12-30 (countforms test
                                       ;; nartsweep2 line 123): what has a
                                       ;; #$genls is a #$Collection, said or
                                       ;; not. The server gives
                                       ;; (#$CollectionIntersection2Fn
                                       ;; #$AcuteHeartFailure
                                       ;; #$Right-Non-coronaryCommissuroplasty)
                                       ;; its result types; the second
                                       ;; argument has three #$genls facts
                                       ;; and no (#$isa ... #$Collection).
                                       (and (eq col #$Collection)
                                            (ignore-errors (pred-values arg #$genls 1 2)))))
                                 cols)))))))

;; [Clyc] 2027-01-01 (steps test fnres). The function terms made here while
;; their arguments did not meet the function's argument types. Such a term
;; has no result types, and the server gives it none later either, when an
;; argument comes to be of the type; the argument-type checker asks
;; CLYC-NART-HAS-RESULT-TYPES? (at-routines.lisp).
(defglobal *clyc-narts-made-without-result-types*
    (make-hash-table :test #'eq :weakness :key :synchronized t))

(defun add-term-of-unit (argument assertion)
  (declare (ignore argument))
  (when (and (valid-assertion assertion)
             (gaf-assertion? assertion))
    (let ((nart (gaf-arg1 assertion))
          (formula (gaf-arg2 assertion)))
      (when (and (nart-p nart)
                 (consp formula)
                 (fort-p (car formula))
                 (not (naut-args-well-typed-anywhere? formula)))
        (setf (gethash nart *clyc-narts-made-without-result-types*) t))
      ;; [Clyc] A term whose arguments do not meet the argument types gets
      ;; no result types, but the server still says what kind of thing it
      ;; is, from the kind of its function: (#$isa <nart> #$Individual) in
      ;; #$UniversalVocabularyMt for an #$IndividualDenotingFunction
      ;; ((#$TerritoryFn #$PlanetMars)), #$Collection for a
      ;; #$CollectionDenotingFunction ((#$JuvenileFn #$PlanetMars)).
      (when (and (nart-p nart)
                 (consp formula)
                 (fort-p (car formula))
                 (not (and (boundp '*clyc-result-types-by-rule?*)
                           (symbol-value '*clyc-result-types-by-rule?*)))
                 (not (naut-args-well-typed-anywhere? formula)))
        (let* ((functor (car formula))
               (kind (let ((*relevant-mt-function* #'relevant-mt-is-everything)
                           (*mt* #$EverythingPSC))
                       (cond ((isa? functor #$IndividualDenotingFunction) #$Individual)
                             ((isa? functor #$CollectionDenotingFunction) #$Collection)))))
          (when kind
            (hl-add-argument (create-deduction-spec (list assertion))
                             (make-gaf-cnf (list #$isa nart kind))
                             #$UniversalVocabularyMt
                             :forward))))
      (when (and (nart-p nart)
                 (consp formula)
                 (fort-p (car formula))
                 (not (and (boundp '*clyc-result-types-by-rule?*)
                           (symbol-value '*clyc-result-types-by-rule?*)))
                 (naut-args-well-typed-anywhere? formula))
        (let ((functor (car formula))
              (*relevant-mt-function* #'relevant-mt-is-everything)
              (*mt* #$EverythingPSC))
          (flet ((propagate (result-pred type-pred)
                   (dolist (result-assertion (gather-gaf-arg-index functor 1 result-pred))
                     (when (and (valid-assertion result-assertion)
                                (eq :true (assertion-truth result-assertion)))
                       (let ((col (gaf-arg2 result-assertion)))
                         (when (fort-p col)
                           (hl-add-argument
                            (create-deduction-spec (list assertion result-assertion))
                            (make-gaf-cnf (list type-pred nart col))
                            (assertion-mt result-assertion)
                            :forward)))))))
            ;; [Clyc] The types that depend on an argument (#$resultIsaArg,
            ;; #$resultGenlArg) are not given here: the KB's forward rules
            ;; give them (forward-nat-function-expand-int).
            ;; [Clyc] (#$resultIsaArgIsa F N): the term is an instance of
            ;; each collection its Nth argument is asserted to be an instance
            ;; of (declscen: on the server (#$isa (KindFn rex) ?C) gives the
            ;; collections of rex). The argument's own #$isa assertion is
            ;; among the supports, so the conclusion goes when it goes.
            (dolist (result-assertion (gather-gaf-arg-index functor 1 #$resultIsaArgIsa))
              (when (and (valid-assertion result-assertion)
                         (eq :true (assertion-truth result-assertion)))
                (let* ((argnum (gaf-arg2 result-assertion))
                       (arg (and (integerp argnum) (< 0 argnum (length formula))
                                 (nth argnum formula))))
                  (when (fort-p arg)
                    (dolist (isa-assertion (gather-gaf-arg-index arg 1 #$isa))
                      (when (and (valid-assertion isa-assertion)
                                 (eq :true (assertion-truth isa-assertion))
                                 (fort-p (gaf-arg2 isa-assertion)))
                        (hl-add-argument
                         (create-deduction-spec (list assertion result-assertion isa-assertion))
                         (make-gaf-cnf (list #$isa nart (gaf-arg2 isa-assertion)))
                         (assertion-mt isa-assertion)
                         :forward)))))))
            (propagate #$resultIsa #$isa)
            (propagate #$resultGenl #$genls)
            ;; [Clyc] seen on the server for the term of a skolem function:
            ;; (#$quotedIsa <nart> #$IndeterminateTerm) from #$resultQuotedIsa
            (propagate #$resultQuotedIsa #$quotedIsa))))))
  nil)

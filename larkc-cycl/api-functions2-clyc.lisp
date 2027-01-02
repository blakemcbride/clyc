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

;;; [Clyc] More Cyc API functions that were registered with an argument list
;;; and a docstring and had no body. NEW; each is written from its docstring,
;;; which is kept (marked [Cyc]) so that the two can be compared. They are
;;; built on the ported closures (ALL-GENLS, ALL-ISA, GENL?, ...) and on
;;; PRED-VALUES. Where a docstring was not enough to settle the behaviour the
;;; choice made is marked ASSUMPTION.

;;; Sets of collections

(defun all-genls-among (col candidates &optional mt tv)
  "[Cyc] Returns those genls of COL that are included among CANDIDATES"
  (let ((genls (all-genls col mt tv)))
    (remove-if-not (lambda (candidate) (member candidate genls)) candidates)))

(defun all-specs-among (col candidates &optional mt tv)
  "[Cyc] Returns those specs of COL that are included among CANDIDATEs"
  (let ((specs (all-specs col mt tv)))
    (remove-if-not (lambda (candidate) (member candidate specs)) candidates)))

;; [Clyc] 2026-12-31 (apisweep2), corrected 2027-01-01 (apiill3): the
;; server calls the function only when there is something to call it on.
;; With nothing (the collection has no genls, or is none) it answers NIL
;; whatever was given as the function; otherwise what is no function is an
;; error. SBCL checks the function before it looks at the list.
(defun clyc-function-designator? (object)
  (or (functionp object)
      (and (symbolp object) object (not (keywordp object)) (fboundp object)
           (not (macro-function object)) (not (special-operator-p object)))))

(defmacro clyc-when-any ((var list-form &optional function collection) &body body)
  "BODY when LIST-FORM gives something. With nothing: NIL, but an error when
COLLECTION is a list and FUNCTION none (forms test apilist: the server takes
a list there for a function term, finds it something and calls)."
  `(let ((,var ,list-form))
     (cond (,var ,@body)
           ((and (consp ,collection) (not (clyc-function-designator? ,function)))
            (error "~s is not a function." ,function))
           (t nil))))

(defun all-genls-if (function col &optional mt tv)
  "[Cyc] Returns all genls of collection COL that satisfy FUNCTION"
  (clyc-when-any (items (all-genls col mt tv) function col) (remove-if-not function items)))

(defun all-specs-if (function col &optional mt tv)
  "[Cyc] Returns all specs of collection COL that satisfy FUNCTION"
  (clyc-when-any (items (all-specs col mt tv) function col) (remove-if-not function items)))

(defun all-genls-wrt (spec genl &optional mt tv)
  "[Cyc] Returns all genls of collection SPEC that are also specs of collection GENL"
  (with-optional-mt-relevance (mt)
    (remove-if-not (lambda (col) (and (fort-p col) (genl? col genl nil tv)))
                   (all-genls spec nil tv))))

(defun all-genl? (spec genls &optional mt tv)
  "[Cyc] Returns T iff (genl? spec genl) for every genl in GENLS"
  (every (lambda (genl) (genl? spec genl mt tv)) genls))

(defun any-genl? (spec genls &optional mt tv)
  "[Cyc] (any-genl? spec genls) is t iff (genl? spec genl) for some genl in genls"
  (and (some (lambda (genl) (genl? spec genl mt tv)) genls) t))

(defun all-spec? (genl specs &optional mt tv)
  "[Cyc] Returns T iff (spec? genl spec) for every spec in SPECS"
  (every (lambda (spec) (genl? spec genl mt tv)) specs))

(defun any-genl-any? (specs genls &optional mt tv)
  "[Cyc] Return T iff (genl? spec genl mt) for any spec in SPECS, genl in GENLS"
  (and (some (lambda (spec) (any-genl? spec genls mt tv)) specs) t))

(defun any-genl-all? (specs genls &optional mt tv)
  "[Cyc] Return T iff (genl? spec genl mt) for any spec in SPECS and all genl in GENLS"
  (and (some (lambda (spec) (all-genl? spec genls mt tv)) specs) t))

(defun all-spec-any? (specs genls &optional mt tv)
  "[Cyc] Return T iff for each spec in SPECS there is some genl in GENLS s.t. (genl? spec genl mt)"
  (every (lambda (spec) (any-genl? spec genls mt tv)) specs))

(defun any-all-genls (fn col &optional mt tv)
  "[Cyc] Return a non-nil result of applying FN to some all-genl of COL"
  (clyc-when-any (items (all-genls col mt tv) fn col) (some fn items)))

(defun any-all-specs (fn col &optional mt tv)
  "[Cyc] Return a non-nil result of applying FN to some all-spec of COL"
  (clyc-when-any (items (all-specs col mt tv) fn col) (some fn items)))

(defun any-genl-isa (col isa &optional mt tv)
  "[Cyc] Return some genl of COL that isa instance of ISA (if any such genl exists)"
  (with-optional-mt-relevance (mt)
    ;; [Clyc] 2026-12-30 (apizero1): the collection itself comes first
    (find-if (lambda (genl) (and (fort-p genl) (isa? genl isa nil tv)))
             (cons col (remove col (all-genls col nil tv))))))

(defun map-all-genls (fn col &optional mt tv)
  "[Cyc] Applies FN to every (all) genls of COL"
  (mapc fn (all-genls col mt tv))
  nil)

(defun map-all-specs (fn col &optional mt tv)
  "[Cyc] Applies FN to every (all) specs of COL"
  (mapc fn (all-specs col mt tv))
  nil)

(defun union-all-genls (cols &optional mt tv)
  "[Cyc] Returns all genls of each collection in COLs"
  (remove-duplicates (loop for col in cols append (all-genls col mt tv))))

(defun union-all-specs (cols &optional mt tv)
  "[Cyc] Returns all specs of each collection in COLs"
  (remove-duplicates (loop for col in cols append (all-specs col mt tv))))

(defun collection-leaves (col &optional mt tv)
  "[Cyc] Returns the minimally-general (the most specific) among all-specs of COL"
  ;; A leaf is a spec with no spec of its own but itself. (This was computed
  ;; by comparing every pair of specs, over a minute for the 12,000 specs of
  ;; #$Animal; the Java client's own unit test asks exactly that.)
  (with-optional-mt-relevance (mt)
    (remove-if (lambda (spec)
                 (some (lambda (sub) (not (eq sub spec)))
                       (ignore-errors (specs spec nil tv))))
               (remove-if-not #'fort-p (all-specs col nil tv)))))

;; [Clyc] RECONSTRUCTED from the 4.0 server's answers on freshly made
;; collections (tools/tests/depspec-forms.txt, depspec2-forms.txt); the SBHL
;; functions it used (SBHL-DEPENDENT-NODES, SBHL-CHECK-TARGET-MARKING-FOR-
;; DEPENDENCE, *SBHL-DEPENDENTS-CUT-NODE*) have no bodies. The server does not
;; compute what the documentation string says. It marks the proper genls of
;; COL as targets and walks down from COL, depth first. Each spec, the first
;; time it is reached, is checked by a search up from it that is cut at COL
;; and stops at the first target it reaches; a spec whose search reaches one
;; is independent, is left out, and is not walked below. All the upward
;; searches share one marking and none goes through a node an earlier one
;; visited, so only the first spec to use a way round COL is found
;; independent, and the answer depends on the order of the links.
;; The server follows the newest link first, which is the reverse of the order
;; Clyc lists them in. For links loaded with the KB the two systems' orders
;; are not always the same, so a few answers on old terms differ.
(defparameter *clyc-dependent-specs-links-reversed?* t)

(defun all-dependent-specs (col &optional mt tv)
  "[Cyc] Returns all specs s of COL s.t. every path connecting s to any genl of COL must pass through COL"
  (with-optional-mt-relevance (mt)
    (let ((targets (make-hash-table :test #'eq))
          (reached (make-hash-table :test #'eq))
          (searched (make-hash-table :test #'eq))
          (result nil))
      (dolist (genl (all-genls col nil tv))
        (unless (eq genl col) (setf (gethash genl targets) t)))
      (labels ((ordered (nodes)
                 (let ((nodes (remove-if-not #'fort-p nodes)))
                   (if *clyc-dependent-specs-links-reversed?* (reverse nodes) nodes)))
               (reaches-target? (node)
                 ;; depth first, upward
                 (cond ((eq node col) nil)
                       ((gethash node searched) nil)
                       (t (setf (gethash node searched) t)
                          (or (gethash node targets)
                              (some #'reaches-target? (ordered (asserted-genls node)))))))
               (independent? (spec)
                 (setf (gethash spec searched) t)
                 (some #'reaches-target? (ordered (asserted-genls spec))))
               (walk (node)
                 (unless (gethash node reached)
                   (setf (gethash node reached) t)
                   (unless (and (not (eq node col)) (independent? node))
                     (push node result)
                     (dolist (spec (ordered (specs node nil tv)))
                       (walk spec))))))
        (walk col))
      result)))

(defun min-col (cols &optional mt tv)
  "[Cyc] Returns the single minimally-general (the most specific) among reified collections COLS. Ties are broken by comparing the number of all-genls."
  (with-optional-mt-relevance (mt)
    ;; [Clyc] 2026-12-29 (apilist): among the most specific, the lightest:
    ;; #$Collie of #$Poodle, #$Collie and #$Dog on the server.
    ;; [Clyc] 2026-12-30 (apilist 25 to 36, all twelve): the one with the
    ;; most genls, and of several with as many the last: #$Dog of #$Dog and
    ;; #$Cat (101 genls against 99), #$Collie of #$Poodle and #$Collie,
    ;; #$relatives of #$mother and #$relatives and #$BaseKB of #$BiologyMt
    ;; and #$BaseKB (no genls, the last). "Among the most specific, the
    ;; lightest" had five of the twelve wrong.
    (let ((best nil) (best-depth -1))
      (dolist (col cols best)
        (let ((depth (length (ignore-errors (all-genls col)))))
          (when (>= depth best-depth)
            (setf best col best-depth depth)))))))

(defun lighter-col (col-a col-b)
  "[Cyc] Return COL-B iff it has fewer specs than COL-A, else return COL-A"
  ;; [Clyc] 2026-12-29 (forms tests apilist, colwt): by the stored spec
  ;; cardinality, which counts over every microtheory, as the server does:
  ;; it gives #$Male for #$Male and #$Female (199 against 249 there, though
  ;; ALL-SPECS in the default microtheories has 152 and 143).
  (flet ((weight (col)
           (or (ignore-errors (spec-cardinality col))
               (length (ignore-errors (all-specs col))))))
    (if (< (weight col-b) (weight col-a)) col-b col-a)))

(defun lightest-of-cols (cols)
  "[Cyc] Return the collection having the fewest specs given a list of collections."
  (when cols (reduce #'lighter-col cols)))

(defun shallower-col (col-a col-b)
  "[Cyc] Return COL-B iff it has fewer genls than COL-A, else return COL-A"
  ;; [Clyc] 2026-12-30 (apipair 251 and 253): by the stored genl
  ;; cardinality, as LIGHTER-COL goes by the spec one. It also counts the
  ;; genl predicates of a predicate: the server gives #$relatives for
  ;; #$mother and #$relatives in either order.
  (flet ((depth (col)
           (or (ignore-errors (genl-cardinality col))
               (length (ignore-errors (all-genls col))))))
    (if (< (depth col-b) (depth col-a)) col-b col-a)))

(defun collections-intersect? (col-1 col-2 &optional mt)
  "[Cyc] Do collections COL-1 and COL-2 intersect? (uses only sbhl graphs)"
  (with-optional-mt-relevance (mt)
    ;; [Clyc] NIL for what is no collection, as the server answers (apipair)
    (and (fort-p col-1) (fort-p col-2)
         (ignore-errors (collection? col-1))
         (ignore-errors (collection? col-2))
         (intersection (adjoin col-1 (all-specs col-1)) (adjoin col-2 (all-specs col-2))) t)))

(defun any-disjoint-collection-pair? (cols &optional mt)
  "[Cyc] Are any two collections in COLS disjoint?"
  ;; [Clyc] 2026-12-30 (apipred 3): what is no list is an error, as on the
  ;; server.
  (unless (listp cols)
    (error "~S is not a list of collections" cols))
  (loop for (col . rest) on cols
        thereis (some (lambda (other) (disjoint-with? col other mt)) rest)))

(defun why-collections-disjoint? (c1 c2 &optional mt)
  "[Cyc] @see why-disjoint-with?"
  (with-optional-mt-relevance (mt)
    (when (disjoint-with? c1 c2)
      (or (ignore-errors (why-disjoint-collections c1 c2))
          (ignore-errors (clyc-why-sibling-disjoint c1 c2))
          (list (make-hl-support :disjointwith (list #$disjointWith c1 c2)))))))

(defun set-or-collection? (term)
  "[Cyc] Return T iff TERM is a set or collection (i.e., *not* an individual)."
  (and (isa-in-any-mt? term #$SetOrCollection) t))

;;; Instances

(defun any-isa? (term collections &optional mt tv)
  "[Cyc] Returns whether TERM is an instance of any collection in COLLECTIONS"
  (and (some (lambda (collection) (isa? term collection mt tv)) collections) t))

(defun isa-any? (term collections &optional mt tv)
  "[Cyc] Returns whether TERM is an instance of any collection in COLLECTIONS"
  (any-isa? term collections mt tv))

(defun any-isa-any? (terms collections &optional mt tv)
  "[Cyc] @return booleanp; whether any term in TERMS is an instance of any collection in COLLECTIONS"
  (and (some (lambda (term) (any-isa? term collections mt tv)) terms) t))

(defun isa-in-mts? (term collection mts)
  "[Cyc] is <term> an element of <collection> via assertions in any mt in <mts>"
  (and (some (lambda (mt) (isa? term collection mt)) mts) t))

(defun instances? (collection &optional mt tv)
  "[Cyc] Returns whether COLLECTION has any direct instances"
  (and (instances collection mt tv) t))

(defun all-instances-among (col terms &optional mt tv)
  "[Cyc] Returns those elements of TERMS that include COL as an all-isa"
  (remove-if-not (lambda (term) (isa? term col mt tv)) terms))

(defun not-isa-among (term collections &optional mt tv)
  "[Cyc] Returns those elements of COLLECTIONS that do NOT include TERM"
  ;; [Clyc] 2027-01-01 (typed API sweep): those TERM is known not to be in
  ;; (NOT-ISA?), not those it is not known to be in: the server gives NIL for
  ;; #$AbrahamLincoln and (#$TerrestrialPlanet #$Planet #$Dog).
  (remove-if-not (lambda (collection) (ignore-errors (not-isa? term collection mt tv))) collections))

(defun all-isas-wrt (term isa &optional mt tv)
  "[Cyc] Returns all isa of term TERM that are also instances of collection ISA"
  (with-optional-mt-relevance (mt)
    (remove-if-not (lambda (col) (and (fort-p col) (isa? col isa nil tv)))
                   (all-isa term nil tv))))

(defun any-wrt-all-isa (function term &optional mt tv)
  "[Cyc] Return the first encountered non-nil result of applying FUNCTION to the all-isa of TERM"
  (clyc-when-any (items (all-isa term mt tv) function term) (some function items)))

(defun map-all-isa (fn term &optional mt tv)
  "[Cyc] Apply FUNCTION to every all-isa of TERM"
  (mapc fn (all-isa term mt tv))
  nil)

(defun map-all-instances (fn col &optional mt tv)
  "[Cyc] Apply FUNCTION to each unique instance of all specs of COLLECTION."
  (mapc fn (all-instances col mt tv))
  nil)

(defun map-instances (function term &optional mt tv)
  "[Cyc] apply FUNCTION to every (least general) #$isa of TERM"
  ;; [Clyc] 2026-12-30 (apizero2): the asserted instances of TERM seen from
  ;; MT (#$BaseKB when none is given), not what TERM is an instance of: for
  ;; #$Planet, whose instances are stated in an astronomy microtheory, the
  ;; server calls FUNCTION no times at its prompt. It was the least general
  ;; collections of TERM, as the reference's sentence has it.
  (declare (ignore tv))
  ;; (once for each fact, so a term stated an instance in two microtheories
  ;; comes twice: 15 calls for #$Planet in #$UniverseDataMt, 8 terms)
  (dolist (assertion (with-optional-mt-relevance ((or mt #$BaseKB))
                       (gather-gaf-arg-index term 2 #$isa)))
    (funcall function (gaf-arg1 assertion)))
  nil)

(defun union-all-isa (terms &optional mt tv)
  "[Cyc] Returns all collections that include any term in TERMS"
  (remove-duplicates (loop for term in terms append (all-isa term mt tv))))

(defun union-all-instances (cols &optional mt tv)
  "[Cyc] Returns set of all instances of each collection in COLS"
  (remove-duplicates (loop for col in cols append (all-instances col mt tv))))

(defun isa-siblings (term &optional mt tv)
  "[Cyc] Returns the direct isas of those collections of which TERM is a direct instance"
  ;; [Clyc] 2026-12-29 (apifort): on the server these are the other
  ;; collections that the instances of TERM are asserted to be in
  ;; (#$DogTypeByBreed-Pure gives #$OrganismClassificationType and two more;
  ;; a term with no instances gives NIL). This went up from TERM instead.
  (let ((result nil))
    (when (and (fort-p term) (ignore-errors (collection? term)))
      (dolist (instance (ignore-errors (instances term mt tv)))
        (when (fort-p instance)
          (dolist (col (isa instance mt tv))
            (unless (eq col term)
              (pushnew col result))))))
    (nreverse result)))

;;; Quoted instances

(defun quoted-instances (col &optional mt tv)
  "[Cyc] Returns the asserted instances of COL"
  (declare (ignore tv))
  (with-optional-mt-relevance (mt)
    (pred-values col #$quotedIsa 2 1)))

(defun all-quoted-instances (col &optional mt tv)
  "[Cyc] Returns all instances of COLLECTION (expensive)"
  ;; [Clyc] 2026-12-30 (forms test apigood3): terms only, as the server's
  ;; list has them (the KB says a string, "198.198.6.282", is a quoted
  ;; instance of a collection; the server's 11,514 quoted instances of
  ;; #$Individual seen from #$UniverseDataMt were 11,515 here).
  (with-optional-mt-relevance (mt)
    (remove-duplicates
     (loop for spec in (adjoin col (all-specs col nil tv))
           when (fort-p spec)
             append (remove-if-not #'fort-p (pred-values spec #$quotedIsa 2 1))))))

(defun count-all-quoted-instances (collection &optional mt tv)
  "[Cyc] Counts the number of quoted instances in COLLECTION and then returns the count."
  (length (all-quoted-instances collection mt tv)))

(defun union-all-quoted-instances (cols &optional mt tv)
  "[Cyc] Returns set of all quoted instances of each collection in COLS"
  (remove-duplicates (loop for col in cols append (all-quoted-instances col mt tv))))

(defun all-quoted-isa? (term collections &optional mt tv)
  "[Cyc] Returns whether TERM is a quoted instance of all collections in COLLECTIONS"
  (every (lambda (collection) (quoted-isa? term collection mt tv)) collections))

(defun any-quoted-isa? (term collections &optional mt tv)
  "[Cyc] Returns whether TERM is an instance of any collection in COLLECTIONS"
  (and (some (lambda (collection) (quoted-isa? term collection mt tv)) collections) t))

(defun quoted-isa-any? (term collections &optional mt tv)
  "[Cyc] Returns whether TERM is an instance of any collection in COLLECTIONS"
  (any-quoted-isa? term collections mt tv))

(defun all-quoted-isa-among (term collections &optional mt tv)
  "[Cyc] Returns those elements of COLLECTIONS that include TERM as an all-quoted-instance"
  (remove-if-not (lambda (collection) (quoted-isa? term collection mt tv)) collections))

(defun all-quoted-isas-wrt (term isa &optional mt tv)
  "[Cyc] Returns all quoted isa of term TERM that are also instances of collection ISA"
  (with-optional-mt-relevance (mt)
    (remove-if-not (lambda (col) (and (fort-p col) (isa? col isa nil tv)))
                   (all-quoted-isa term nil tv))))

(defun map-all-quoted-isa (fn term &optional mt tv)
  "[Cyc] Apply FUNCTION to every all-quoted-isa of TERM"
  (mapc fn (all-quoted-isa term mt tv))
  nil)

;;; What is asserted not to hold. Only what is asserted false is reported:
;;; these do not close over the taxonomy as the originals' docstrings describe.

(defun asserted-false-values (term pred index-arg gather-arg mt)
  (with-optional-mt-relevance (mt)
    (pred-values term pred index-arg gather-arg :false)))

(defun not-genl? (col not-genl &optional mt tv)
  "[Cyc] Return whether collection NOT-GENL is not a genl of COL."
  (declare (ignore tv))
  ;; [Clyc] As the server answers (sampled): also when the two are disjoint,
  ;; and when a spec of COL is disjoint with NOT-GENL (countforms test
  ;; genlcyc2; a proper spec of COL as NOT-GENL is not enough by itself).
  (and (or (member not-genl (asserted-false-values col #$genls 1 2 mt))
           (and (fort-p col) (fort-p not-genl)
                (not (genl? col not-genl mt))
                (or (disjoint-with? col not-genl mt)
                    (clyc-some-spec-disjoint-with? col not-genl mt
                                                   #$SiblingDisjointCollectionType))))
       t))

(defun any-not-genl? (col not-genls &optional mt tv)
  "[Cyc] Returns whether any collection in NOT-GENLS is not a genl of COL."
  (and (some (lambda (not-genl) (not-genl? col not-genl mt tv)) not-genls) t))

(defun max-not-genls (col &optional mt tv)
  "[Cyc] Returns the least-specific negated genls of collection COL"
  (declare (ignore tv))
  (with-optional-mt-relevance (mt)
    (maximal-collections (remove-if-not #'fort-p (asserted-false-values col #$genls 1 2 nil)))))

(defun all-not-genls (col &optional mt tv)
  "[Cyc] Returns all negated genls of collection COL"
  (declare (ignore tv))
  (asserted-false-values col #$genls 1 2 mt))

(defun min-not-specs (col &optional mt tv)
  "[Cyc] Returns the most-specific negated specs of collection COL"
  (declare (ignore tv))
  (with-optional-mt-relevance (mt)
    (minimal-collections (remove-if-not #'fort-p (asserted-false-values col #$genls 2 1 nil)))))

(defun all-not-specs (col &optional mt tv)
  "[Cyc] Returns all negated specs of collection COL"
  ;; [Clyc] RECONSTRUCTED 2026-12-30 from the server's answers (forms test
  ;; notspecs; its counts for nine collections, 2 for #$Thing to 72,880 for
  ;; #$Integer, are met exactly). A collection is known not to be a spec of
  ;; COL when it is disjoint with COL, by assertion or as a sibling
  ;; (SBHL-ALL-IMPLIED-DISJOINS, which needs ALL-SDC), and when it is a genl
  ;; of an A for which (#$not (#$genls A B)) is asserted, B being COL or a
  ;; genl of COL: were it a spec of COL, A would be a spec of B. Before,
  ;; only the A asserted for COL itself were given.
  (let ((table (make-hash-table :test #'eq))
        (result nil))
    (flet ((add (x)
             (unless (gethash x table)
               (setf (gethash x table) t)
               (push x result))))
      (when (fort-p col)
        (dolist (x (ignore-errors
                    (sbhl-all-implied-disjoins (get-sbhl-module #$disjointWith) col mt tv)))
          (add x)))
      (dolist (b (cons col (and (fort-p col) (ignore-errors (all-genls col mt tv)))))
        (dolist (a (asserted-false-values b #$genls 2 1 mt))
          (add a)
          (when (fort-p a)
            (dolist (genl (ignore-errors (all-genls a mt tv)))
              (add genl))))))
    (nreverse result)))

(defun all-not-spec? (col not-specs &optional mt tv)
  "[Cyc] Return whether every collection in NOT-SPECS is not a spec of COL."
  ;; [Clyc] 2026-12-29 (apipair): by NOT-GENL?, as the server answers: T
  ;; for #$Dog and (#$Animal #$Plant), one being a proper genl and the
  ;; other disjoint. Only what is asserted false counted here.
  ;; [Clyc] 2026-12-30 (apipair 590): T when COL is no collection (nothing
  ;; is a spec of #$PlanetMars), as the server answers.
  ;; [Clyc] 2026-12-31 (apisweep2): the server's error for what is no list
  (unless (listp not-specs) (error "~s is not of type: LIST." not-specs))
  (when (and (fort-p col) (not (ignore-errors (isa-in-any-mt? col #$Collection))))
    (return-from all-not-spec? t))
  (let ((negated (all-not-specs col mt tv)))
    (every (lambda (not-spec)
             (or (member not-spec negated)
                 (ignore-errors (not-genl? not-spec col mt))))
           not-specs)))

;; [Clyc] 2026-12-29 (forms test apifort). The server closes these over the
;; taxonomy: MAX-NOT-ISA of #$Collie is the eighteen other biological ranks
;; (#$Collie is a #$BiologicalSubspecies, and the ranks are instances of the
;; #$BiologicalTaxonType), ALL-NOT-ISA those and
;; their specs. Only what is asserted false was given, which is next to
;; nothing in this KB.
(defun all-not-isa (term &optional mt tv)
  "[Cyc] Returns all collections that do not include TERM"
  (declare (ignore tv))
  ;; [Clyc] 2026-12-30 (apifort, all seven lines that differed): by ALL-SDC
  ;; of each collection the term is in, the pair test deciding which
  ;; siblings count (the reckoning before took the instances of each type that
  ;; are neither above nor below, and missed #$FixedArityCodingFunction for
  ;; every predicate and three quarters of the 516 for #$Inefficient), with
  ;; what is asserted not to hold the term and its specs.
  (let ((table (make-hash-table :test #'eq))
        (result nil))
    (flet ((add (x)
             (unless (gethash x table)
               (setf (gethash x table) t)
               (push x result))))
      (dolist (col (asserted-false-values term #$isa 1 2 mt))
        (when (fort-p col)
          (add col)
          (dolist (spec (ignore-errors (all-specs col mt))) (add spec))))
      (dolist (col (ignore-errors (all-isa term mt)))
        (when (fort-p col)
          (dolist (other (ignore-errors (all-sdc col mt))) (add other)))))
    (nreverse result)))

(defun all-not-instances (col &optional mt tv)
  "[Cyc] Returns all terms that are not members of col (by assertion)"
  (declare (ignore tv))
  ;; [Clyc] 2026-12-29: what is asserted not to be in a genl of COL is not in
  ;; COL either, and the server gives that.
  (let ((result nil))
    (dolist (genl (if (fort-p col)
                      (or (ignore-errors (all-genls col mt)) (list col))
                      (list col)))
      (dolist (term (asserted-false-values genl #$isa 2 1 mt))
        (pushnew term result)))
    result))

(defun min-not-instances (col &optional mt tv)
  "[Cyc] Returns the most-specific negated instances of collection COL"
  (declare (ignore tv))
  ;; [Clyc] 2026-12-29: only what is asserted of COL itself (the server gives
  ;; NIL for #$DogTypeByBreed-Pure, whose genls have six)
  (asserted-false-values col #$isa 2 1 mt))

(defun not-quoted-isa? (term collection &optional mt tv)
  "[Cyc] @return booleanp; whether TERM is known to not be an instance of COLLECTION"
  (declare (ignore tv))
  (and (member collection (asserted-false-values term #$quotedIsa 1 2 mt)) t))

;;; Predicates

(defun spec-predicates (pred &optional mt tv)
  "[Cyc] Returns the specPreds of PRED"
  (declare (ignore tv))
  (with-optional-mt-relevance (mt)
    (remove-if-not #'fort-p (pred-values pred #$genlPreds 2 1))))

(defun spec-inverses (pred &optional mt tv)
  "[Cyc] Returns the specInverses of PRED"
  (declare (ignore tv))
  (with-optional-mt-relevance (mt)
    (remove-if-not #'fort-p (pred-values pred #$genlInverse 2 1))))

(defun spec-predicate? (genl spec &optional mt tv)
  "[Cyc] Is GENL a genlPred of SPEC?"
  (genl-predicate? spec genl mt tv))

(defun spec-inverse? (genl spec &optional mt tv)
  "[Cyc] Is GENL a genlInverse of SPEC?"
  (genl-inverse? spec genl mt tv))

(defun any-genl-predicate? (spec genls &optional mt tv)
  "[Cyc] Returns T iff (genl-predicate? SPEC GENL) for some genl in GENLS"
  (and (some (lambda (genl) (genl-predicate? spec genl mt tv)) genls) t))

(defun all-genl-preds-among (pred candidates &optional mt tv)
  "[Cyc] Returns those genlPreds of PRED that are included among CANDIDATEs"
  (let ((genls (all-genl-predicates pred mt tv)))
    (remove-if-not (lambda (candidate) (member candidate genls)) candidates)))

(defun predicate-roots-among (preds)
  "The members of PREDS with no proper genl-pred among them."
  (remove-if (lambda (pred)
               (some (lambda (other)
                       (and (not (eq other pred)) (fort-p pred) (fort-p other)
                            (genl-predicate? pred other)
                            (not (genl-predicate? other pred))))
                     preds))
             preds))

(defun predicate-leaves-among (preds)
  "The members of PREDS with no proper spec-pred among them."
  (remove-if (lambda (pred)
               (some (lambda (other)
                       (and (not (eq other pred)) (fort-p pred) (fort-p other)
                            (genl-predicate? other pred)
                            (not (genl-predicate? pred other))))
                     preds))
             preds))

(defun genl-predicate-roots (pred &optional mt tv)
  "[Cyc] Returns the most general genlPreds of PRED."
  (with-optional-mt-relevance (mt)
    (predicate-roots-among (all-genl-predicates pred nil tv))))

(defun genl-inverse-roots (pred &optional mt tv)
  "[Cyc] Returns the most general genlInverses of PRED."
  (with-optional-mt-relevance (mt)
    (predicate-roots-among (all-genl-inverses pred nil tv))))

(defun min-genl-inverses (pred &optional mt tv)
  "[Cyc] Returns the most-specific local genlInverses of PRED"
  (with-optional-mt-relevance (mt)
    (predicate-leaves-among (remove-if-not #'fort-p (genl-inverses pred nil tv)))))

(defun max-spec-inverses (pred &optional mt tv)
  "[Cyc] Returns the most-general specInverses of PRED"
  (with-optional-mt-relevance (mt)
    (predicate-roots-among (remove-if-not #'fort-p (spec-inverses pred nil tv)))))

(defun genl-predicate-siblings (pred &optional mt tv)
  "[Cyc] Returns the direct #$genlPreds of those predicates having direct spec-preds PRED"
  (let ((result nil))
    (dolist (spec (spec-predicates pred mt tv))
      (when (fort-p spec)
        (dolist (genl (genl-predicates spec mt tv))
          (unless (eq genl pred) (pushnew genl result)))))
    (nreverse result)))

(defun spec-predicate-siblings (pred &optional mt tv)
  "[Cyc] Returns the direct spec-preds of those collections having direct #$genlPreds PRED"
  (let ((result nil))
    (dolist (genl (genl-predicates pred mt tv))
      (when (fort-p genl)
        (dolist (spec (spec-predicates genl mt tv))
          (unless (eq spec pred) (pushnew spec result)))))
    (nreverse result)))

(defun genl-inverse-siblings (pred &optional mt tv)
  "[Cyc] Returns the direct #$genlInverse of those predicates having direct spec-inverses PRED"
  (let ((result nil))
    (dolist (spec (spec-inverses pred mt tv))
      (when (fort-p spec)
        (dolist (genl (genl-inverses spec mt tv))
          (unless (eq genl pred) (pushnew genl result)))))
    (nreverse result)))

(defun spec-inverse-siblings (pred &optional mt tv)
  "[Cyc] Returns the direct spec-inverses of those collections having direct #$genlInverse PRED"
  (let ((result nil))
    (dolist (genl (genl-inverses pred mt tv))
      (when (fort-p genl)
        (dolist (spec (spec-inverses genl mt tv))
          (unless (eq spec pred) (pushnew spec result)))))
    (nreverse result)))

(defun map-all-genl-preds (pred fn &optional mt tv)
  "[Cyc] Apply FN to each genlPred of PRED"
  (mapc fn (all-genl-predicates pred mt tv))
  nil)

(defun map-all-spec-preds (pred fn &optional mt tv)
  "[Cyc] Apply FN to each specPred of PRED"
  (mapc fn (all-spec-predicates pred mt tv))
  nil)

(defun some-all-genl-preds (pred fn &optional mt tv)
  "[Cyc] Apply FN to each genlPred of PRED until FN returns a non-nil result"
  (and (clyc-function-designator? fn) (some fn (all-genl-predicates pred mt tv))))

(defun some-all-spec-preds (pred fn &optional mt tv)
  "[Cyc] Apply FN to each specPred of PRED until FN returns a non-nil result"
  (and (clyc-function-designator? fn) (some fn (all-spec-predicates pred mt tv))))

(defun some-all-genl-inverses (pred fn &optional mt tv)
  "[Cyc] Apply FN to each genlInverse of PRED until FN returns a non-nil result"
  (and (clyc-function-designator? fn) (some fn (all-genl-inverses pred mt tv))))

(defun union-all-genl-predicates (preds &optional mt tv)
  "[Cyc] Returns all genl-predicates of each predicate in PREDS"
  (remove-duplicates (loop for pred in preds append (all-genl-predicates pred mt tv))))

(defun union-all-spec-predicates (preds &optional mt tv)
  "[Cyc] Returns all spec-predicates of each predicate in PREDS"
  (remove-duplicates (loop for pred in preds append (all-spec-predicates pred mt tv))))

(defun union-all-genl-inverses (preds &optional mt tv)
  "[Cyc] Returns all genl-inverses of each predicate in PREDS"
  (remove-duplicates (loop for pred in preds append (all-genl-inverses pred mt tv))))

(defun union-all-spec-inverses (preds &optional mt tv)
  "[Cyc] Returns all spec-inverses of each predicate in PREDS"
  (remove-duplicates (loop for pred in preds append (all-spec-inverses pred mt tv))))

(defun min-ceiling-predicates (preds &optional candidates mt tv)
  "[Cyc] Returns the most-specific common generalizations (ceilings) of PREDS"
  (unless preds (return-from min-ceiling-predicates nil)) ; [Clyc] as the server answers
  (with-optional-mt-relevance (mt)
    (let ((common (reduce #'intersection
                          (mapcar (lambda (pred) (adjoin pred (all-genl-predicates pred nil tv))) preds))))
      (when candidates (setf common (intersection common candidates)))
      (predicate-leaves-among common))))

(defun max-floor-predicates (preds &optional candidates mt tv)
  "[Cyc] Returns the most-general common specializations (floors) of PREDS"
  (unless preds (return-from max-floor-predicates nil)) ; [Clyc] as the server answers
  (with-optional-mt-relevance (mt)
    (let ((common (reduce #'intersection
                          (mapcar (lambda (pred) (adjoin pred (all-spec-predicates pred nil tv))) preds))))
      (when candidates (setf common (intersection common candidates)))
      (predicate-roots-among common))))

(defun not-genl-predicates (pred &optional mt tv)
  "[Cyc] Returns the local negated genlPreds of PRED"
  (declare (ignore tv))
  (asserted-false-values pred #$genlPreds 1 2 mt))

(defun not-genl-inverses (pred &optional mt tv)
  "[Cyc] Returns the local negated genlInverses of PRED"
  (declare (ignore tv))
  (asserted-false-values pred #$genlInverse 1 2 mt))

(defun not-spec-predicates (pred &optional mt tv)
  "[Cyc] Returns the negated specPreds of PRED"
  (declare (ignore tv))
  (asserted-false-values pred #$genlPreds 2 1 mt))

(defun not-spec-inverses (pred &optional mt tv)
  "[Cyc] Returns the negated specInverses of PRED"
  (declare (ignore tv))
  (asserted-false-values pred #$genlInverse 2 1 mt))

(defun max-not-genl-predicates (pred &optional mt tv)
  "[Cyc] Returns the most-general local negated genlPreds of PRED"
  (predicate-roots-among (not-genl-predicates pred mt tv)))

(defun max-not-genl-inverses (pred &optional mt tv)
  "[Cyc] Returns the most-general local negated genlInverses of PRED"
  (predicate-roots-among (not-genl-inverses pred mt tv)))

(defun min-not-spec-predicates (pred &optional mt tv)
  "[Cyc] Returns the most-specific negated specPreds of PRED"
  (predicate-leaves-among (not-spec-predicates pred mt tv)))

(defun min-not-spec-inverses (pred &optional mt tv)
  "[Cyc] Returns the most-specific negated specInverses of PRED"
  (predicate-leaves-among (not-spec-inverses pred mt tv)))

(defun all-not-genl-predicates (pred &optional mt tv)
  "[Cyc] Returns all negated genlPreds of predicate PRED"
  (not-genl-predicates pred mt tv))

(defun all-not-genl-inverses (pred &optional mt tv)
  "[Cyc] Returns all negated genlInverses of predicate PRED"
  (not-genl-inverses pred mt tv))

;; [Clyc] 2026-12-30 (forms test notspecs): with what the negation links
;; imply, as the server gives it: for #$genls 113 predicates by
;; #$negationPreds and 517 by #$negationInverse, where only what is
;; asserted false had been given (nothing).
(defun clyc-implied-negation-preds (pred module-pred mt tv)
  (and (fort-p pred)
       (ignore-errors
        (sbhl-all-implied-disjoins (get-sbhl-module module-pred) pred mt tv))))

;; And what follows from an asserted (#$not (#$genlPreds A B)) or
;; (#$not (#$genlInverse A B)) when B is above PRED: whatever is above A
;; cannot be below PRED, or A would be below B. "Above" is by #$genlPreds
;; or by #$genlInverse, and the two mix: with B a genl inverse of PRED, or
;; the fact one of #$genlInverse, the other reading of A's genls is meant.
;; (The server's 277 and 873 for #$biologicalMother, where the links alone
;; give 271 and 867: the KB says #$coCellMembers is no spec of #$awareOf.)
(defun clyc-false-link-not-spec-preds (pred mt tv inverse?)
  (let ((result nil))
    (when (fort-p pred)
      (flet ((above (a same-direction?)
               ;; same-direction?: A is below what is added as a predicate
               (dolist (r (if same-direction?
                              (cons a (ignore-errors (all-genl-predicates a mt tv)))
                              (ignore-errors (all-genl-inverses a mt tv))))
                 (pushnew r result))))
        (dolist (b (adjoin pred (ignore-errors (all-genl-predicates pred mt tv))))
          (dolist (a (asserted-false-values b #$genlPreds 2 1 mt))
            (when (fort-p a) (above a (not inverse?))))
          (dolist (a (asserted-false-values b #$genlInverse 2 1 mt))
            (when (fort-p a) (above a inverse?))))
        (dolist (b (ignore-errors (all-genl-inverses pred mt tv)))
          (dolist (a (asserted-false-values b #$genlPreds 2 1 mt))
            (when (fort-p a) (above a inverse?)))
          (dolist (a (asserted-false-values b #$genlInverse 2 1 mt))
            (when (fort-p a) (above a (not inverse?)))))))
    result))

(defun all-not-spec-predicates (pred &optional mt tv)
  "[Cyc] Returns all negated specPreds of predicate PRED"
  ;; [Clyc] CL:UNION, not the SubL-ordered one of subl-support.lisp: this
  ;; function is new, and its order was fitted to the server's list with
  ;; CL's (forms test notspecs: the server prints the first 100 only).
  (cl:union (cl:union (not-spec-predicates pred mt tv)
                      (clyc-implied-negation-preds pred #$negationPreds mt tv))
            (clyc-false-link-not-spec-preds pred mt tv nil)))

(defun all-not-spec-inverses (pred &optional mt tv)
  "[Cyc] Returns all predicates having PRED as a negated genlInverse"
  (cl:union (cl:union (not-spec-inverses pred mt tv)
                      (clyc-implied-negation-preds pred #$negationInverse mt tv))
            (clyc-false-link-not-spec-preds pred mt tv t)))

(defun not-genl-predicate? (spec not-genl &optional mt tv)
  "[Cyc] Is NOT-GENL known to be not a genlPred of SPEC?"
  (and (member not-genl (not-genl-predicates spec mt tv)) t))

(defun not-genl-inverse? (spec not-genl &optional mt tv)
  "[Cyc] Is NOT-GENL a negated genlInverse of SPEC?"
  (and (member not-genl (not-genl-inverses spec mt tv)) t))

(defun any-not-genl-predicate? (pred not-genls &optional mt tv)
  "[Cyc] Is any predicate in NOT-GENLS not a genlPred of PRED?"
  (and (some (lambda (not-genl) (not-genl-predicate? pred not-genl mt tv)) not-genls) t))

(defun commutative-function? (function)
  "[Cyc] Return T iff FUNCTION is a commutative function."
  (and (isa-in-any-mt? function #$CommutativeRelation) t))

(defun intersecting-predicates? (pred1 pred2 &optional mt)
  "[Cyc] Does the extension of PRED1 include some tuple in the extension of PRED2?"
  ;; [Clyc] 2027-01-01 (apisweep2 and a probe of ten pairs): answered from
  ;; the predicate hierarchy, as the server does, not from the facts: T for
  ;; a predicate with itself and for #$mother with #$biologicalMother in
  ;; either order (something is a spec of both), NIL for #$genls with #$isa,
  ;; which share tuples. Sharing a tuple was the test here.
  (and (fort-p pred1) (fort-p pred2)
       (ignore-errors (predicate? pred1))
       (ignore-errors (predicate? pred2))
       (or (eq pred1 pred2)
           (with-optional-mt-relevance (mt)
             (and (intersection (adjoin pred1 (ignore-errors (all-spec-predicates pred1)))
                                (adjoin pred2 (ignore-errors (all-spec-predicates pred2))))
                  t)))))

(defun any-genl-mt? (spec genls &optional (mt-mt *mt-mt*) tv)
  "[Cyc] (any-genl-mt? spec genls) is t iff (genl-mt? spec genl) for some genl in genls"
  (and (some (lambda (genl) (genl-mt? spec genl mt-mt tv)) genls) t))

;;; Why

(defun why-genl-predicate? (spec genl &optional mt tv behavior)
  "[Cyc] A justification of (genlPreds SPEC GENL)"
  (declare (ignore behavior))
  ;; [Clyc] 2026-12-30 (apizero1): as WHY-GENL? does it, the asserted links
  ;; of a shortest chain and the transitivity of #$genlPreds, which is what
  ;; the server gives; the one HL support where there is no such chain.
  ;; [Clyc] 2026-12-30 (apiill3): a term and itself, the server's reflexive
  ;; support, as WHY-GENL? gives it
  (when (and (eq spec genl) (fort-p spec))
    (return-from why-genl-predicate?
      (list (make-hl-support :reflexive (list #$genlPreds spec genl) #$BaseKB :true-def))))
  (when (and (not (eq spec genl)) (genl-predicate? spec genl mt tv))
    (let ((path (ignore-errors (clyc-asserted-pred-path spec genl #$genlPreds))))
      (if (cdr path)
          (append (loop for (lower upper) on path
                        while upper
                        collect (list (list #$genlPreds lower upper) :true))
                  (when (cddr path)
                    (list (make-hl-support :isa
                                           (list #$isa #$genlPreds #$TransitiveBinaryPredicate)
                                           #$UniversalVocabularyMt :true-def))))
          (list (make-genl-preds-support spec genl))))))

(defun clyc-asserted-pred-path (from to pred)
  "The terms on the chain of asserted PRED links from FROM to TO that the
server shows, both included, or NIL: the first a depth-first search over
the stored links finds (CLYC-SBHL-FIRST-PATH, 2026-12-31); failing that, a
shortest one."
  (or (ignore-errors
       (let ((module (get-sbhl-module pred)))
         (and module (clyc-sbhl-first-path from to module))))
      (clyc-asserted-pred-path-shortest from to pred)))

(defun clyc-asserted-pred-path-shortest (from to pred)
  "The terms on a shortest chain of asserted PRED links from FROM to TO, both included, or NIL."
  (let ((previous (make-hash-table :test #'eq))
        (frontier (list from)))
    (setf (gethash from previous) from)
    (loop while (and frontier (not (gethash to previous)))
          do (let ((next nil))
               (dolist (node frontier)
                 (dolist (up (with-every-mt-relevant (pred-values node pred 1 2)))
                   (when (and (fort-p up) (not (gethash up previous)))
                     (setf (gethash up previous) node)
                     (push up next))))
               (setf frontier (nreverse next))))
    (when (gethash to previous)
      (let ((path (list to)))
        (loop until (eq (first path) from)
              do (push (gethash (first path) previous) path))
        path))))

(defun why-genl-inverse? (pred genl-inverse &optional mt tv behavior)
  "[Cyc] A justification of (genlInverse PRED GENL-INVERSE)"
  (declare (ignore behavior))
  (when (genl-inverse? pred genl-inverse mt tv)
    (list (make-genl-inverse-support pred genl-inverse))))

;; [Clyc] The two functions below gave only an asserted negation.  The server
;; justifies by disjointness (api6): the #$genls chain from each side up to
;; two collections asserted disjoint, and that #$disjointWith fact.  Which
;; chain it takes when there are several is its own business; this gives
;; shortest ones.  Nothing for two collections that are disjoint only as
;; siblings.
(defun asserted-disjoint-pair (lower-a lower-b)
  "Values: a genl of LOWER-A (or itself), a genl of LOWER-B (or itself), and the
stored sentence that calls the two disjoint; NIL when there is none."
  (dolist (above-a (cons lower-a (ignore-errors (all-genls lower-a))))
    (when (fort-p above-a)
      (dolist (argnums '((1 . 2) (2 . 1)))
        (dolist (other (ignore-errors (pred-values above-a #$disjointWith (car argnums) (cdr argnums))))
          (when (and (fort-p other)
                     (or (eq other lower-b) (ignore-errors (genl? lower-b other))))
            (return-from asserted-disjoint-pair
              (values above-a other
                      (if (= 1 (car argnums))
                          (list #$disjointWith above-a other)
                          (list #$disjointWith other above-a))))))))))

(defun genls-chain-justification (lower upper)
  (let ((path (and (not (eq lower upper)) (asserted-genls-path lower upper))))
    (loop for (below above) on path
          while above
          collect (list (list #$genls below above) :true))))

;; [Clyc] 2027-01-01. The server's justification of a disjointness that
;; rests on an asserted #$disjointWith, from 43 of its answers for random
;; pairs (notes/modules.md): a depth-first search up from the first
;; collection, over the stored links, stops at the first node with a
;; #$disjointWith link into the genls of the second (43 of 43: that pair,
;; and that chain); the chain on the other side is found going down from
;; the disjoint node to the second collection, depth first over the stored
;; spec links (37 of 43; at a node with over a thousand specs the server
;; holds the links in another order than the dump).
(defun clyc-why-disjoint-by-search (lower-a lower-b &optional (starts (list lower-a)))
  "STARTS: the collections the search goes up from, in order (for a term
that is no collection, the collections it is an instance of)."
  (declare (ignorable lower-a))
  (let* ((genls-module (get-sbhl-module #$genls))
         (disjoint-module (get-sbhl-module #$disjointWith))
         (above-b (make-hash-table :test #'eq))
         (seen (make-hash-table :test #'eq)))
    (labels ((mark (node)
               (unless (gethash node above-b)
                 (setf (gethash node above-b) t)
                 (dolist (next (clyc-sbhl-stored-links node genls-module)) (mark next))))
             (up (node path)
               (unless (gethash node seen)
                 (setf (gethash node seen) t)
                 (let ((path (cons node path)))
                   (dolist (other (clyc-sbhl-stored-links node disjoint-module))
                     (when (gethash other above-b)
                       (return-from up (values (reverse path) other))))
                   (dolist (next (clyc-sbhl-stored-links node genls-module))
                     (multiple-value-bind (found other) (up next path)
                       (when found (return-from up (values found other))))))))
             (down (node seen-down)
               (setf (gethash node seen-down) t)
               (if (eq node lower-b)
                   (list node)
                   (dolist (next (clyc-sbhl-stored-links node genls-module t) nil)
                     (when (and (gethash next above-b) (not (gethash next seen-down)))
                       (let ((path (down next seen-down)))
                         (when path (return (cons node path)))))))))
      (mark lower-b)
      (multiple-value-bind (path-a other)
          (dolist (start starts (values nil nil))
            (multiple-value-bind (found other) (up start nil)
              (when found (return (values found other)))))
        (when path-a
          (let* ((path-b (reverse (down other (make-hash-table :test #'eq))))
                 (above-a (car (last path-a)))
                 ;; the server writes the first collection's side first,
                 ;; however the sentence is stored
                 (sentence (list #$disjointWith above-a other)))
            (when path-b
              (flet ((steps (path) (loop for (below above) on path
                                         while above
                                         collect (list (list #$genls below above) :true))))
                (append (steps path-a) (list (list sentence :true)) (steps path-b))))))))))

(defun why-disjoint-collections (lower-a lower-b)
  (or (ignore-errors (clyc-why-disjoint-by-search lower-a lower-b))
      (why-disjoint-collections-shortest lower-a lower-b)))

(defun why-disjoint-collections-shortest (lower-a lower-b)
  (multiple-value-bind (above-a above-b sentence) (asserted-disjoint-pair lower-a lower-b)
    (when sentence
      (append (genls-chain-justification lower-a above-a)
              (list (list sentence :true))
              (genls-chain-justification lower-b above-b)))))

;; [Clyc] NEW 2026-12-29 (forms test apipair): the server's justification
;; of sibling disjointness, e.g. for #$Dog and #$Cat: (#$isa #$Dog
;; #$BiologicalSpecies), (#$isa #$Cat #$BiologicalSpecies), (#$isa
;; #$BiologicalSpecies #$DisjointCollectionType) and (#$genls
;; #$DisjointCollectionType #$SiblingDisjointCollectionType), with the
;; #$genls links between where a type is reached through its genls. Clyc
;; gave NIL (WHY-NOT-GENL?) or one :disjointwith support.
(defun clyc-why-sibling-disjoint (c1 c2)
  (when (and (fort-p c1) (fort-p c2))
    (let* ((types2 (ignore-errors (all-isa c2)))
           (shared (remove-if-not
                    (lambda (type)
                      (and (fort-p type)
                           (member type types2)
                           (ignore-errors (isa? type #$SiblingDisjointCollectionType))))
                    (ignore-errors (all-isa c1))))
           (type (first (minimal-collections shared))))
      (when type
        ;; [Clyc] 2026-12-31: each chain is the one WHY-ISA? shows (the stored
        ;; order of the links, depth first), without its transitivity support
        (flet ((isa-chain (term collection)
                 (remove-if-not (lambda (step) (consp (car step)))
                                (ignore-errors (why-isa? term collection)))))
          (let ((meta (isa-chain type #$SiblingDisjointCollectionType))
                (chain1 (isa-chain c1 type))
                (chain2 (isa-chain c2 type)))
            (and meta chain1 chain2
                 (append chain1 chain2 meta))))))))

(defun why-not-genl? (spec genl &optional mt tv behavior)
  "[Cyc] Justification of (not (genls SPEC GENL))"
  (declare (ignore behavior))
  (with-optional-mt-relevance (mt)
    (cond ((member genl (ignore-errors (asserted-false-values spec #$genls 1 2 mt)))
           (list (list (list #$not (list #$genls spec genl)) :true)))
          ((and (fort-p spec) (fort-p genl) (ignore-errors (disjoint-with? spec genl)))
           (let ((why (why-disjoint-collections spec genl)))
             (if why
                 (cons (make-hl-support :isa (list #$isa #$genls #$TransitiveBinaryPredicate)
                                        #$UniversalVocabularyMt :true-def)
                       why)
                 (clyc-why-sibling-disjoint spec genl))))
          ((not-genl? spec genl mt tv)
           (list (list (list #$not (list #$genls spec genl)) :true))))))

(defun why-not-isa? (term collection &optional mt tv behavior)
  "[Cyc] Returns justification of (not (isa TERM COLLECTION))"
  (declare (ignore tv behavior))
  (with-optional-mt-relevance (mt)
    (if (member collection (asserted-false-values term #$isa 1 2 mt))
        (list (list (list #$not (list #$isa term collection)) :true))
        (or
         ;; [Clyc] 2027-01-01: one search up from the collections TERM is an
         ;; instance of, the monotonic #$isa links first (the server's order)
         (ignore-errors
          (let ((why (and (fort-p collection)
                          (clyc-why-disjoint-by-search
                           term collection
                           (clyc-sbhl-stored-links-monotonic-first term (get-sbhl-module #$isa))))))
            (when why
              (let ((col (second (first (first why)))))
                (cons (list (list #$isa term col) #$True-JustificationTruth) why)))))
         (dolist (col (ignore-errors (asserted-isa term)))
           (when (and (fort-p col) (fort-p collection)
                      (ignore-errors (disjoint-with? col collection)))
             (let ((why (why-disjoint-collections col collection)))
               (when why
                 ;; the server writes the truth of this one link as a term
                 (return (cons (list (list #$isa term col) #$True-JustificationTruth)
                               why))))))))))

(defun why-not-genl-predicate? (spec genl &optional mt tv behavior)
  "[Cyc] A justification of (not (genlPreds SPEC GENL))"
  (declare (ignore behavior))
  (when (not-genl-predicate? spec genl mt tv)
    (list (list (list #$not (list #$genlPreds spec genl)) :true))))

(defun why-not-genl-inverse? (spec genl &optional mt tv behavior)
  "[Cyc] A justification of (not (genlInverse SPEC GENL)"
  (declare (ignore behavior))
  (when (not-genl-inverse? spec genl mt tv)
    (list (list (list #$not (list #$genlInverse spec genl)) :true))))

(defun why-collections-intersect? (c1 c2 &optional mt)
  "A collection that is a spec of both, as (SENTENCE :TRUE) pairs, when they intersect."
  ;; [Clyc] 2026-12-30 (apipair 337 to 339): when one is a genl of the
  ;; other the server gives the justification of that.
  ;; (2026-12-30, apiill4: and for a collection and itself.)
  (when (and (fort-p c1) (eq c1 c2))
    (return-from why-collections-intersect? (why-genl? c1 c2 mt)))
  (when (and (fort-p c1) (fort-p c2) (not (eq c1 c2)))
    (cond ((ignore-errors (genl? c1 c2 mt))
           (return-from why-collections-intersect? (why-genl? c1 c2 mt)))
          ((ignore-errors (genl? c2 c1 mt))
           (return-from why-collections-intersect? (why-genl? c2 c1 mt)))))
  (with-optional-mt-relevance (mt)
    (let ((common (first (intersection (adjoin c1 (all-specs c1)) (adjoin c2 (all-specs c2))))))
      (when common
        (list (list (list #$genls common c1) :true)
              (list (list #$genls common c2) :true))))))

(defun why-not-assert-genls? (spec genl &optional mt)
  "[Cyc] Justification of why asserting (genls SPEC GENL) is not consistent"
  (with-optional-mt-relevance (mt)
    (cond ((disjoint-with? spec genl)
           ;; [Clyc] 2026-12-30 (apizero1): the chains and the disjointness
           ;; fact, as WHY-NOT-GENL? gives them and the server does
           (let ((why (and (fort-p spec) (fort-p genl)
                           (ignore-errors (why-disjoint-collections spec genl)))))
             (if why
                 (cons (make-hl-support :isa (list #$isa #$genls #$TransitiveBinaryPredicate)
                                        #$UniversalVocabularyMt :true-def)
                       why)
                 (list (make-hl-support :disjointwith (list #$disjointWith spec genl))))))
          ((not-genl? spec genl)
           (list (list (list #$not (list #$genls spec genl)) :true))))))

;;; Argument types and definitions

(defun argn-isa-of (collection argnum &optional mt)
  "[Cyc] Returns the relations for which COLLECTION is a local isa constraint applied to argument ARGNUM."
  ;; [Clyc] 2026-12-31 (apisweep2): NIL for an argument place that is no number
  (unless (integerp argnum) (return-from argn-isa-of nil))
  (with-optional-mt-relevance (mt)
    (let ((pred (nth (1- argnum) (list #$arg1Isa #$arg2Isa #$arg3Isa #$arg4Isa #$arg5Isa #$arg6Isa))))
      (remove-duplicates
       (append (and pred (pred-values collection pred 2 1))
               (mapcar (lambda (assertion) (gaf-arg1 assertion))
                       (remove-if-not (lambda (assertion) (eql argnum (gaf-arg2 assertion)))
                                      (gather-gaf-arg-index collection 3 #$argIsa))))))))

(defun argn-genl-of (collection argnum &optional mt)
  "[Cyc] Returns a list of the predicates for which COLLECTION is a local genl constraint applied to the Nth argument."
  (unless (integerp argnum) (return-from argn-genl-of nil))
  (with-optional-mt-relevance (mt)
    (let ((pred (nth (1- argnum) (list #$arg1Genl #$arg2Genl #$arg3Genl #$arg4Genl #$arg5Genl #$arg6Genl))))
      (remove-duplicates
       (append (and pred (pred-values collection pred 2 1))
               (mapcar (lambda (assertion) (gaf-arg1 assertion))
                       (remove-if-not (lambda (assertion) (eql argnum (gaf-arg2 assertion)))
                                      (gather-gaf-arg-index collection 3 #$argGenl))))))))

(defun min-argn-isa (relation n &optional mt)
  "[Cyc] Returns a list of the most specific local isa-constraints applicable to argument N of RELATION."
  (with-optional-mt-relevance (mt)
    (minimal-collections (remove-if-not #'fort-p (argn-isa relation n)))))

(defun min-argn-genl (relation n &optional mt)
  "[Cyc] Return a list of the most specific local genl constraints applicable to the argument N of RELATION."
  (with-optional-mt-relevance (mt)
    (minimal-collections (remove-if-not #'fort-p (argn-genl relation n)))))

(defun arg2-format (relation &optional mt)
  (with-optional-mt-relevance (mt)
    (clyc-argn-format relation 2)))

(defun inter-arg-isa1-2 (relation &optional mt)
  "[Cyc] return a list of pairs of (<arg1-isa> <arg2-isa>) that are the #$interArgIsa1-2 constraints of RELATION"
  (with-optional-mt-relevance (mt)
    (mapcar (lambda (assertion) (list (gaf-arg2 assertion) (gaf-arg3 assertion)))
            (gather-gaf-arg-index relation 1 #$interArgIsa1-2))))

(defun result-quoted-isa (functor &optional mt)
  "[Cyc] return the collections that include as quoted instances the results of non-predicate function constant FUNCTOR."
  (when (fort-p functor)
    (pred-values-in-relevant-mts functor #$resultQuotedIsa mt)))

(defun evaluation-result-quoted-isa (functor &optional mt)
  "[Cyc] return the collections that include as quoted instances the evaluation results of non-predicate function constant FUNCTOR."
  (when (fort-p functor)
    (pred-values-in-relevant-mts functor #$evaluationResultQuotedIsa mt)))

(defun defn-names (col pred mt)
  (with-optional-mt-relevance (mt)
    (mapcar (lambda (value) (if (and (consp value) (eq (first value) #$SubLQuoteFn)) (second value) value))
            (pred-values col pred 1 2))))

(defun defining-defns (col &optional mt)
  "[Cyc] Return a list of the local defining (necessary and sufficient definitions) of collection COL."
  (defn-names col #$defnIff mt))

(defun necessary-defns (col &optional mt)
  "[Cyc] Return a list of the local necessary definitions of collection COL."
  (defn-names col #$defnNecessary mt))

(defun sufficient-defns (col &optional mt)
  "[Cyc] Return a list of the local sufficient definitions of collection COL."
  (defn-names col #$defnSufficient mt))

(defun all-sufficient-defns (col &optional mt)
  "[Cyc] Return a list of all sufficient definitions of collection COL."
  (with-optional-mt-relevance (mt)
    (remove-duplicates
     (loop for spec in (adjoin col (all-specs col))
           when (fort-p spec)
             append (append (defn-names spec #$defnSufficient nil)
                            (defn-names spec #$defnIff nil))))))

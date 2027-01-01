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

;;; [Clyc] Cyc API functions that the port declares, or that clients call,
;;; and that had no body: the plain accessors for the taxonomy, argument
;;; types, comments and names. NEW; written from their names and docstrings
;;; and checked against the OpenCyc 4.0 server's values
;;; (tools/tests/forms-test.sh api). The fuller relatives of most of them
;;; (ALL-ISA, ALL-GENLS, GENL?, ...) were ported and are what these call.
;;;
;;; An optional MT argument that is not given means the microtheory relevance
;;; in force, as it does for the ported functions.

(defmacro with-optional-mt-relevance ((mt) &body body)
  `(let* ((*mt* (update-inference-mt-relevance-mt ,mt))
          (*relevant-mt-function* (update-inference-mt-relevance-function ,mt))
          (*relevant-mts* (update-inference-mt-relevance-mt-list ,mt)))
     ,@body))

(defmacro with-every-mt-relevant (&body body)
  `(let ((*mt* #$EverythingPSC)
         (*relevant-mt-function* #'relevant-mt-is-everything))
     ,@body))

;;; Comments and names

(defun comment (term &optional mt)
  "The comment string for TERM as seen from MT, or from #$BaseKB when no MT is given."
  ;; [Clyc] 2026-12-30 (apifort 426, probe cmt): without MT the server gives
  ;; the comment visible from its default microtheory and no other: NIL for
  ;; #$PlanetMars and #$PlanetVenus, whose comments are in
  ;; #$SimpleAstronomyVocabularyMt. Any microtheory was searched here;
  ;; COMMENT-IN-ANY-MT does that now.
  ;; [Clyc] later the same day (the Java client's unit test
  ;; testBinaryCycAccess3): without MT the microtheories relevant at the call
  ;; are used, so (with-all-mts (comment X)), which the client's getComment
  ;; sends, sees every one; #$BaseKB only when nothing says otherwise.
  (find-if #'stringp
           (cond (mt (with-optional-mt-relevance (mt) (pred-values term #$comment 1 2)))
                 ((or (eq *relevant-mt-function* 'relevant-mt-is-everything)
                      (eq *relevant-mt-function* #'relevant-mt-is-everything)
                      (eq *mt* #$EverythingPSC))
                  (pred-values term #$comment 1 2))
                 (t (with-optional-mt-relevance (#$BaseKB) (pred-values term #$comment 1 2))))))

(defun comment-in-any-mt (term)
  "[Clyc] The comment string for TERM from whatever microtheory has one."
  (find-if #'stringp (with-every-mt-relevant (pred-values term #$comment 1 2))))

(defun constants-with-name-matching (text)
  "Two lists, each in name order: the constants whose name starts with TEXT,
and those that have it elsewhere in the name. Case does not count. The names
are scanned; with 188,000 constants that takes a few hundredths of a second."
  (let ((starting nil) (containing nil))
    (do-id-index (id constant (do-constants-table))
      (let* ((name (and id (constant-p constant) (constant-name constant)))
             (position (and (stringp name) (search text name :test #'char-equal))))
        (cond ((null position))
              ((zerop position) (push constant starting))
              (t (push constant containing)))))
    (flet ((by-name (constants) (sort constants #'string-lessp :key #'constant-name)))
      (values (by-name starting) (by-name containing)))))

(defun constant-apropos (substring &optional case-sensitive? (start 0) end)
  "The constants with SUBSTRING anywhere in their name, in name order. With
CASE-SENSITIVE? the case of the letters counts. START and END pick the part
of SUBSTRING that is looked for."
  ;; [Clyc] 2026-12-30: the three optional arguments of the OpenCyc 4.0
  ;; server (self-check arity), with the meaning its answers show:
  ;; (constant-apropos "planetma" t) is NIL, and (constant-apropos
  ;; "lanetMar" nil 0 5) is every constant with "lanet" in its name.
  (let ((substring (if (or end (and start (plusp start)))
                       (subseq substring (or start 0) end)
                       substring)))
    (multiple-value-bind (starting containing) (constants-with-name-matching substring)
      ;; (the server's order is by character code: capitals first)
      (let ((found (sort (append starting containing) #'string< :key #'constant-name)))
        (if case-sensitive?
            (remove-if-not (lambda (constant) (search substring (constant-name constant)))
                           found)
            found)))))

;;; #$isa

;; [Clyc] The server takes a function term given as a list for its stored
;; term when it has one (sampled, gen/mksampacc.py nart).
(defun clyc-stored-term (term)
  (if (consp term)
      (or (ignore-errors (find-nart term)) term)
      term))

(defun isa (v-term &optional mt tv)
  "The collections V-TERM is asserted to be an instance of."
  (declare (ignore tv))
  (let ((v-term (clyc-stored-term v-term)))
    (cond
      ;; a function term that is not stored: the #$resultIsa of its function
      ((consp v-term)
       (and (fort-p (car v-term))
            (with-optional-mt-relevance (mt)
              ;; [Clyc] and what is asserted of the term itself
              (union (remove-if-not #'fort-p (pred-values (car v-term) #$resultIsa 1 2))
                     (clyc-naut-asserted-isa v-term)))))
      ;; [Clyc] MT is bound as the relevance, so that #$EverythingPSC and
      ;; #$InferencePSC mean every microtheory, as on the server.
      (mt (with-optional-mt-relevance (mt) (asserted-isa v-term)))
      (t (asserted-isa v-term)))))

(defun min-isa (v-term &optional mt tv)
  "The most specific collections V-TERM is an instance of."
  ;; [Clyc] The server takes the most specific of the asserted collections
  ;; (function terms among them); of two collections that are genls of each
  ;; other it so gives the asserted one. A term with none asserted gets the
  ;; most specific of all of them.
  (let ((v-term (clyc-stored-term v-term)))
    (with-optional-mt-relevance (mt)
      (minimal-collections (or (and (fort-p v-term) (asserted-isa v-term))
                               (all-isa v-term nil tv))))))

(defun max-not-isa (v-term &optional mt tv)
  "The most general collections V-TERM is asserted not to be an instance of."
  (declare (ignore tv))
  ;; [Clyc] 2026-12-29: closed over disjointness; 2026-12-30: the most
  ;; general of ALL-NOT-ISA, which has the server's lists now
  ;; [Clyc] 2027-01-01: the list is closed under specs (ALL-NOT-ISA adds the
  ;; specs of each collection), so a member is among the most general exactly
  ;; when none of its direct genls is a member. MAXIMAL-COLLECTIONS compared
  ;; every pair and did not end in 100 s for #$PlanetMars, whose list holds
  ;; tens of thousands of collections.
  (with-optional-mt-relevance (mt)
    (let* ((all (remove-if-not #'fort-p (all-not-isa v-term nil)))
           (table (make-hash-table :test #'eq :size (+ 16 (length all)))))
      (dolist (col all) (setf (gethash col table) t))
      (remove-if (lambda (col)
                   (some (lambda (genl) (and (not (eq genl col)) (gethash genl table)))
                         (ignore-errors (genls col))))
                 all))))

(defun instances (col &optional mt tv)
  "The terms asserted to be instances of COL."
  (declare (ignore tv))
  ;; [Clyc] Stored terms only, as on the server.
  (let ((col (clyc-stored-term col)))
    (and (fort-p col)
         (with-optional-mt-relevance (mt)
           (remove-if-not #'fort-p (pred-values col #$isa 2 1))))))

;; ASSUMPTION: with no order among individuals, the same as INSTANCES.
(defun max-instances (col &optional mt tv)
  (instances col mt tv))

(defun count-all-instances (collection &optional mt tv)
  (length (all-instances collection mt tv)))

(defun all-instances-in-all-mts (col)
  (with-every-mt-relevant (all-instances col)))

(defun instance-siblings (v-term &optional mt tv)
  "The other instances of the collections V-TERM is asserted to be an instance of."
  ;; [Clyc] 2027-01-01: by a table. PUSHNEW looked through the whole result
  ;; for every instance, and #$PlanetMars, an #$Individual by assertion, has
  ;; over a hundred thousand siblings: no answer in 8 s.
  (let ((result nil)
        (seen (make-hash-table :test #'equal)))
    (dolist (col (isa v-term mt tv))
      (dolist (instance (instances col mt tv))
        (unless (or (eq instance v-term) (gethash instance seen))
          (setf (gethash instance seen) t)
          (push instance result))))
    (nreverse result)))

;; [Clyc] 2026-12-29 (forms test apipred): the server answers T for whatever
;; is not a collection or a set: strings, numbers, symbols, sentences, lists,
;; (#$YearFn 2001), (#$Meter 3) and (#$TheList 1 2); NIL for #$Dog,
;; (#$JuvenileFn #$Dog) reified or not, and (#$TheSet ...). It answered NIL
;; here for everything but a constant known to be an #$Individual.
(defun individual? (term)
  (cond ((fort-p term) (and (isa-in-any-mt? term #$Individual) t))
        ((and (consp term) (fort-p (car term)) (ignore-errors (function? (car term))))
         (let ((nart (ignore-errors (find-nart term))))
           (if nart
               (and (isa-in-any-mt? nart #$Individual) t)
               (and (some (lambda (col)
                            (and (fort-p col)
                                 (or (eq col #$Individual)
                                     (ignore-errors (genl? col #$Individual #$EverythingPSC)))))
                          (ignore-errors (result-isa (car term) #$EverythingPSC)))
                    t))))
        (t t)))

;;; #$genls

(defun genls (col &optional mt tv)
  "The collections COL is asserted to be a spec of."
  (declare (ignore tv))
  ;; [Clyc] Not COL itself where the KB asserts (#$genls COL COL): the server
  ;; leaves it out.
  (let ((col (clyc-stored-term col)))
    (cond
      ;; a function term that is not stored: the #$resultGenl of its function
      ((consp col)
       (and (fort-p (car col))
            (with-optional-mt-relevance (mt)
              (remove-if-not #'fort-p (pred-values (car col) #$resultGenl 1 2)))))
      (t (remove col (if mt
                         (with-optional-mt-relevance (mt) (asserted-genls col))
                         (asserted-genls col)))))))

(defun min-genls (col &optional mt tv)
  "The most specific of the asserted genls of COL."
  ;; [Clyc] A collection with no genls asserted has #$Thing on the server.
  (let ((col (clyc-stored-term col)))
    (with-optional-mt-relevance (mt)
      (or (minimal-collections (remove col (genls col nil tv)))
          (and (not (eq col #$Thing))
               (ignore-errors (isa? col #$Collection))
               (list #$Thing))))))

(defun specs (col &optional mt tv)
  "The collections asserted to be specs of COL."
  (declare (ignore tv))
  ;; [Clyc] Stored terms only, as on the server.
  (let ((col (clyc-stored-term col)))
    (and (fort-p col)
         (with-optional-mt-relevance (mt)
           (remove col (remove-if-not #'fort-p (pred-values col #$genls 2 1)))))))

(defun max-specs (col &optional mt tv)
  "The most general of the asserted specs of COL."
  (let ((col (clyc-stored-term col)))
    (with-optional-mt-relevance (mt)
      (maximal-collections (remove col (remove-if-not #'fort-p (specs col nil tv)))))))

(defun count-all-specs (collection &optional mt tv)
  (length (all-specs collection mt tv)))

(defun genl-in-any-mt? (spec genl)
  (with-every-mt-relevant (genl? spec genl)))

(defun genl-siblings (col &optional mt tv)
  "The other asserted genls of the asserted specs of COL."
  (let ((result nil))
    (dolist (spec (specs col mt tv))
      (when (fort-p spec)
        (dolist (genl (genls spec mt tv))
          (unless (eq genl col)
            (pushnew genl result)))))
    (nreverse result)))

(defun spec-siblings (col &optional mt tv)
  "The other asserted specs of the asserted genls of COL."
  (let ((result nil))
    (dolist (genl (genls col mt tv))
      (when (fort-p genl)
        (dolist (spec (specs genl mt tv))
          (unless (eq spec col)
            (pushnew spec result)))))
    (nreverse result)))

(defun max-cols (cols &optional mt tv)
  "The members of COLS that have no proper genl among them."
  (declare (ignore tv))
  (unless (listp cols) (error "~s is not of type: LIST." cols))
  (with-optional-mt-relevance (mt)
    (maximal-collections cols)))

(defun min-ceiling-cols (cols &optional candidates mt tv)
  "The most specific collections that are genls of every one of COLS, among
CANDIDATES if given."
  (unless cols (return-from min-ceiling-cols nil)) ; [Clyc] as the server answers
  (with-optional-mt-relevance (mt)
    (let ((common (reduce #'intersection
                          (mapcar (lambda (col) (adjoin col (all-genls col nil tv))) cols))))
      (when candidates
        (setf common (intersection common candidates)))
      (minimal-collections common))))

(defun max-floor-cols (cols &optional candidates mt tv)
  "The most general collections that are specs of every one of COLS, among
CANDIDATES if given."
  (unless cols (return-from max-floor-cols nil)) ; [Clyc] as the server answers
  ;; [Clyc] 2027-01-01 (random scenarios kz22, kz26: #$genls cycles): the
  ;; ported SBHL-MAX-FLOORS is asked first. With the most specific of COLS
  ;; on a cycle the server gives that one collection when it is the only
  ;; most specific one and the whole cycle otherwise, which is what that
  ;; function does; the reckoning below gave the whole cycle always.
  (let ((floors (and (every #'fort-p cols)
                     (ignore-errors
                      (sbhl-max-floors (get-sbhl-module #$genls) cols candidates mt tv)))))
    (when floors
      (return-from max-floor-cols floors)))
  (with-optional-mt-relevance (mt)
    (let ((common (reduce #'intersection
                          (mapcar (lambda (col) (adjoin col (all-specs col nil tv))) cols))))
      (when candidates
        (setf common (intersection common candidates)))
      (maximal-collections common))))

(defun collections-disjoint? (col-1 col-2 &optional mt)
  (and (disjoint-with? col-1 col-2 mt) t))

(defun collections-coextensional? (col-1 col-2 &optional mt)
  ;; [Clyc] a term and itself: T on the server, collection or not (apipair)
  (and (or (eq col-1 col-2)
           (and (genl? col-1 col-2 mt) (genl? col-2 col-1 mt)))
       t))

;;; Why

(defun clyc-sbhl-stored-links-monotonic-first (node module)
  "[Clyc] As CLYC-SBHL-STORED-LINKS, with the monotonic links before the
default ones. It is the order in which the server takes the #$isa links of
a term when it justifies a disjointness (2027-01-01: the link it starts
from in 43 of 45 answers; in stored order 35)."
  (let* ((link (ignore-errors (get-sbhl-graph-link node module)))
         (table (and link (not (sbhl-undirected-link-p link))
                     (sbhl-directed-link-predicate-links link)))
         (monotonic nil) (default nil))
    (when (hash-table-p table)
      (maphash (lambda (mt tv-links)
                 (when (and (relevant-mt? mt) (hash-table-p tv-links))
                   (maphash (lambda (tv nodes)
                              (dolist (linked (if (listp nodes) nodes (list nodes)))
                                (cond ((eq tv #$MonotonicallyTrue) (push linked monotonic))
                                      ((eq tv #$DefaultTrue) (push linked default)))))
                            tv-links)))
               table))
    (append (nreverse monotonic) (nreverse default))))

(defun clyc-sbhl-stored-links (node module &optional inverse?)
  "[Clyc] The nodes NODE is linked to in MODULE, true links in the
microtheories now relevant, in the order the graph holds them: by
microtheory, then truth value, then node."
  (let* ((link (ignore-errors (get-sbhl-graph-link node module)))
         (table (cond ((null link) nil)
                      ;; a symmetric predicate (#$disjointWith) has one table
                      ((sbhl-undirected-link-p link) (sbhl-undirected-link-links link))
                      (inverse? (sbhl-directed-link-inverse-links link))
                      (t (sbhl-directed-link-predicate-links link))))
         (result nil))
    (when (hash-table-p table)
      (maphash (lambda (mt tv-links)
                 (when (and (relevant-mt? mt) (hash-table-p tv-links))
                   (maphash (lambda (tv nodes)
                              (when (member tv (list #$MonotonicallyTrue #$DefaultTrue))
                                (dolist (linked (if (listp nodes) nodes (list nodes)))
                                  (push linked result))))
                            tv-links)))
               table))
    (nreverse result)))

(defun clyc-sbhl-first-path (start goal module &optional (seen (make-hash-table :test #'eq)))
  "[Clyc] The nodes of the chain a depth-first search finds from START to
GOAL over the stored links of MODULE, both included, or NIL. It is the
chain the server's justifications show (2026-12-31: 49 of 50 random pairs
for #$genls, notes/modules.md); a shortest chain agreed for 15."
  (labels ((walk (node)
             (setf (gethash node seen) t)
             (dolist (next (clyc-sbhl-stored-links node module))
               (cond ((eq next goal) (return-from walk (list node goal)))
                     ((not (gethash next seen))
                      (let ((path (walk next)))
                        (when path (return-from walk (cons node path)))))))
             nil))
    (if (eq start goal) (list start) (walk start))))

(defun asserted-genls-path-shortest (spec genl)
  "The collections on a shortest chain of asserted #$genls links from SPEC to
GENL, both included, or NIL."
  (let ((previous (make-hash-table :test #'eq))
        (frontier (list spec)))
    (setf (gethash spec previous) spec)
    (loop while (and frontier (not (gethash genl previous)))
          do (let ((next nil))
               (dolist (col frontier)
                 (dolist (up (asserted-genls col))
                   (unless (gethash up previous)
                     (setf (gethash up previous) col)
                     (push up next))))
               (setf frontier (nreverse next))))
    (when (gethash genl previous)
      (let ((path (list genl)))
        (loop until (eq (first path) spec)
              do (push (gethash (first path) previous) path))
        path))))

(defun asserted-genls-path (spec genl)
  "The collections on the chain of asserted #$genls links from SPEC to GENL
that the server shows, both included, or NIL: the first a depth-first
search over the stored links finds; failing that, a shortest one."
  (or (ignore-errors (clyc-sbhl-first-path spec genl (get-sbhl-module #$genls)))
      (asserted-genls-path-shortest spec genl)))

(defun why-genl? (spec genl &optional mt tv behavior)
  "A justification that GENL is a genl of SPEC: the asserted links on a
shortest chain between them, each as (SENTENCE :TRUE), and, when there is
more than one link, the support for the transitivity of #$genls."
  (declare (ignore tv behavior))
  (with-optional-mt-relevance (mt)
    (let ((path (and (genl? spec genl) (asserted-genls-path spec genl))))
      ;; [Clyc] a collection and itself: the server's reflexive support (api6)
      ;; (2026-12-30, apipair 270: for any term, (why-genl? #$spouse
      ;; #$spouse) gives it too.)
      (when (and (eq spec genl) (fort-p spec))
        (return-from why-genl?
          (list (make-hl-support :reflexive (list #$genls spec genl) #$BaseKB :true-def))))
      (when (cdr path)
        (append (loop for (lower upper) on path
                      while upper
                      collect (list (list #$genls lower upper) :true))
                (when (cddr path)
                  (list (make-hl-support :isa
                                         (list #$isa #$genls #$TransitiveBinaryPredicate)
                                         #$UniversalVocabularyMt :true-def))))))))

(defun why-isa? (v-term collection &optional mt tv behavior)
  "A justification that V-TERM is an instance of COLLECTION: an asserted
#$isa link and the #$genls chain from there."
  (declare (ignore tv behavior))
  (with-optional-mt-relevance (mt)
    (when (isa? v-term collection)
      ;; the shortest: the asserted link itself when there is one, else
      ;; the asserted collection with the fewest #$genls steps from it (the
      ;; server's choice in forms-test.sh api6)
      (or
       ;; [Clyc] 2026-12-31: the server's chain: the #$isa links in stored
       ;; order, and from each the first #$genls chain a depth-first search
       ;; finds, one search over them all (see CLYC-SBHL-FIRST-PATH)
       (ignore-errors
        (let ((seen (make-hash-table :test #'eq))
              (genls-module (get-sbhl-module #$genls)))
          (dolist (col (clyc-sbhl-stored-links v-term (get-sbhl-module #$isa)))
            (let ((path (cond ((eq col collection) (list col))
                              ((gethash col seen) nil)
                              (t (clyc-sbhl-first-path col collection genls-module seen)))))
              (when path
                (return
                  (cons (list (list #$isa v-term col) :true)
                        ;; no support for the transitivity of #$genls here:
                        ;; the server gives none in 60 of 60 answers
                        (loop for (lower upper) on path
                              while upper
                              collect (list (list #$genls lower upper) :true)))))))))
       (let ((best nil))
         (dolist (col (asserted-isa v-term))
           (when (or (eq col collection) (and (fort-p col) (genl? col collection)))
             (let ((just (cons (list (list #$isa v-term col) :true)
                               (and (not (eq col collection))
                                    (why-genl? col collection)))))
               (when (or (null best) (< (length just) (length best)))
                 (setf best just)))))
         best)))))

;;; Microtheories and predicates

(defun min-genl-mts (mt &optional mt-mt tv)
  "The most specific of the asserted genl microtheories of MT."
  (declare (ignore tv))
  (with-optional-mt-relevance (mt-mt)
    (nearest-by (remove mt (pred-values mt #$genlMt 1 2)) #'genl-mt?)))

(defun genl-predicates (pred &optional mt tv)
  "The predicates PRED is asserted to be a spec-pred of."
  (declare (ignore tv))
  ;; [Clyc] Only predicates: the server leaves out a #$Kappa term.
  (with-optional-mt-relevance (mt)
    (remove-if-not #'fort-p (pred-values pred #$genlPreds 1 2))))

(defun min-genl-predicates (pred &optional mt tv)
  (with-optional-mt-relevance (mt)
    (nearest-by (remove pred (genl-predicates pred nil tv)) #'genl-predicate?)))

(defun max-spec-predicates (pred &optional mt tv)
  "The most general of the predicates asserted to be spec-preds of PRED."
  (declare (ignore tv))
  (with-optional-mt-relevance (mt)
    (let ((specs (remove pred (remove-if-not #'fort-p (pred-values pred #$genlPreds 2 1)))))
      (remove-if (lambda (spec)
                   (some (lambda (other)
                           (and (not (eq other spec)) (genl-predicate? spec other)))
                         specs))
                 specs))))

(defun genl-inverses (pred &optional mt tv)
  "The predicates PRED is asserted to be a spec-inverse of."
  (declare (ignore tv))
  (with-optional-mt-relevance (mt)
    (remove-if-not #'fort-p (pred-values pred #$genlInverse 1 2))))

(defun genl-inverse? (spec genl &optional mt tv)
  (and (member genl (all-genl-inverses spec mt tv)) t))

(defun negation-preds (pred &optional mt)
  (declare (ignore mt))
  (with-every-mt-relevant (inherited-negation-preds pred)))

(defun reflexive-predicate? (predicate)
  (and (isa-in-any-mt? predicate #$ReflexiveBinaryPredicate) t))

(defun symmetric-predicate? (predicate)
  (and (isa-in-any-mt? predicate #$SymmetricBinaryPredicate) t))

;;; Argument and result types

(defun arg1-isa (relation &optional mt)
  (argn-isa relation 1 mt))

(defun arg2-isa (relation &optional mt)
  (argn-isa relation 2 mt))

;; [Clyc] A format is stated two ways in the KB: (#$arg2Format P FORMAT) and
;; (#$singleEntryFormatInArgs P 2), with any instance of
;; #$SpecificEntryFormatPredicate. The server gives both.
(defun clyc-argn-format (relation argnum)
  (let ((result (copy-list (pred-values relation (argn-format-pred argnum) 1 2))))
    (when (fort-p relation)
      (dolist (assertion (gather-gaf-arg-index relation 1))
        (let ((pred (gaf-arg0 assertion)))
          (when (and (eql (gaf-arg2 assertion) argnum)
                     (fort-p pred)
                     (isa-in-any-mt? pred #$SpecificEntryFormatPredicate))
            (pushnew pred result)))))
    result))

(defun arg1-format (relation &optional mt)
  (with-optional-mt-relevance (mt)
    (clyc-argn-format relation 1)))

(defun result-genl (functor &optional mt)
  "The collections that every result of FUNCTOR is a spec of."
  (when (fort-p functor)
    (pred-values-in-relevant-mts functor #$resultGenl mt)))

;;; Sentences and queries

(defun el-formula-ok? (formula &optional mt)
  (and (el-wff? formula (or mt *mt*)) t))

(defun pred-values-in-any-mt (term pred &optional (index-arg 1) (gather-arg 2) (truth :true))
  (with-every-mt-relevant (pred-values term pred index-arg gather-arg truth)))

(defvar *last-cyc-query-inference* nil
  "The inference of the most recent continuable query made with CYC-QUERY.")

(defun cyc-query (sentence &optional mt properties)
  "The answers to SENTENCE in MT, as NEW-CYC-QUERY gives them. A continuable
query is remembered, for CYC-CONTINUE-QUERY."
  ;; [Clyc] 2026-12-31 (apisweep1): with no microtheory the server's API
  ;; signals; a call from Lisp keeps the default.
  (when (and (null mt) (fboundp 'clyc-api-request?) (funcall 'clyc-api-request?))
    (error "~s ~s does not adequately specify a microtheory." sentence mt))
  (multiple-value-bind (answers halt-reason inference metrics)
      (new-cyc-query sentence mt properties)
    (when (inference-p inference)
      (setf *last-cyc-query-inference* inference))
    (values answers halt-reason inference metrics)))

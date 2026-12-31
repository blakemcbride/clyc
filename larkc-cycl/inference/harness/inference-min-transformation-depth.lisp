#|
  Copyright (c) 2019-2026 White Flame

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

(defun problem-min-transformation-depth-from-signature (problem inference)
  (let ((signature (problem-min-transformation-depth-signature problem inference)))
    (min-transformation-depth-from-signature signature)))

(defun min-transformation-depth-from-signature (signature)
  (cond ((eq :undetermined signature)
         :undetermined)
        ((eq *transformation-depth-computation* :counterintuitive)
         (tree-min-number signature))
        (t (tree-sum signature))))

;; [Clyc] The body was stripped. RECONSTRUCTED: the depth of the problem the
;; tactic would work on next. For a join-ordered tactic that is its focal
;; literal, whose signature is cut out of the conjunction's as
;; PROPAGATE-MTDS-VIA-JOIN-ORDERED-LINK does it; for any other logical tactic
;; the conjunction's own depth is used. The caller takes a result that is not
;; a number to mean "allowed".
(defun logical-tactic-lookahead-min-transformation-depth (tactic inference)
  (let ((parent-mtds (problem-min-transformation-depth-signature (tactic-problem tactic) inference)))
    (cond ((eq parent-mtds :undetermined) :undetermined)
          ((and (join-ordered-tactic-p tactic) (consp parent-mtds))
           (let ((focal-mtds (ignore-errors
                              (join-ordered-link-focal-mtds (join-ordered-tactic-link tactic)
                                                            parent-mtds))))
             (if focal-mtds
                 (or (ignore-errors (min-transformation-depth-from-signature focal-mtds))
                     :undetermined)
                 :undetermined)))
          (t (or (ignore-errors (min-transformation-depth-from-signature parent-mtds))
                 :undetermined)))))

(defun propagate-min-transformation-depth-signature-via-link (link)
  "[Cyc] Propagates transformation depth down via LINK."
  (do-id-index (id inference (problem-store-inference-id-index (problem-link-store link)))
    (propagate-min-transformation-depth-signature-via-link-wrt-inference link inference))
  nil)

;; [Clyc] 2026-12-28. Nothing is taken back here when the depth of a problem
;; is lowered. From 2026-12-26 to 2026-12-28 the strategies' decisions about
;; the problem were cleared (and, for a day, a problem made pending wrt
;; transformation was activated again), so that a problem thrown away at the
;; full rule depth had rules tried on it when a shorter path reached it
;; later. The server does not do that: with (p2 ?X) at depth 2 its store has
;; (r1 ?X ?Y) made first at depth 2, then reached at depth 1 as a literal of
;; a conjunction, and never rewritten (one proof, Clyc had two). With the
;; clearing Clyc had answers above the rule depth in 35 lines of the tmp6,
;; tmq5, tmv7 and tmh6 tests; without it they are the same as the server's
;; and no test of 476 changed otherwise (*clyc-recompute-on-lower-depth?*
;; brings the clearing of the cached decisions back for a trial).
(defvar *clyc-recompute-on-lower-depth?* nil)

(defun propagate-min-transformation-depth-signature (problem mtds inference)
  (let ((updated? (note-problem-min-transformation-depth-signature problem inference mtds)))
    (when updated?
      (when *clyc-recompute-on-lower-depth?*
        (ignore-errors
         (set-problem-recompute-thrown-away-wrt-all-relevant-strategies-and-all-motivations problem)
         (set-problem-tactics-recompute-thrown-away-wrt-all-relevant-strategies-and-all-motivations problem)))
      (let* ((set-contents-var (problem-argument-links problem))
             (basis-object (do-set-contents-basis-object set-contents-var))
             (state (do-set-contents-initial-state basis-object set-contents-var)))
        (loop until (do-set-contents-done? basis-object state)
              do (let ((link (do-set-contents-next basis-object state)))
                   (when (do-set-contents-element-valid? state link)
                     (propagate-min-transformation-depth-signature-via-link link)))
                 (setf state (do-set-contents-update-state state)))))
    updated?))

(defun propagate-min-transformation-depth-signature-via-link-wrt-inference (link inference)
  "[Cyc] Propagates transformation depth wrt INFERENCE down via LINK."
  (let* ((supported-problem (problem-link-supported-problem link))
         (parent-mtds (problem-min-transformation-depth-signature supported-problem inference)))
    (when (not (eq :undetermined parent-mtds))
      (cond ((transformation-link-p link)
             (propagate-mtds-via-transformation-link parent-mtds link inference))
            ((join-ordered-link-p link)
             (propagate-mtds-via-join-ordered-link parent-mtds link inference))
            ((residual-transformation-link-p link)
             ;; Likely propagates mtds via residual transformation link, parallel to transformation link case
             (missing-larkc 35423))
            ((split-link-p link)
             (propagate-mtds-via-split-link parent-mtds link inference))
            ;; [Clyc] NEW. The original has no case for a join link, so the
            ;; two problems under one got no depth, nor did anything made
            ;; from them: a rule applied there, and every residual
            ;; conjunction below, escaped :max-transformation-depth (part of
            ;; the depth-2 runaway on the rule macros, steps-test.sh macscen).
            ;; Each side takes the depths of its literals, as under a split.
            ((join-link-p link)
             (when (consp parent-mtds)
               (propagate-mtds-via-split-link parent-mtds link inference)))
            ((restriction-link-p link)
             (propagate-mtds-via-restriction-link parent-mtds link inference))
            ((union-link-p link)
             ;; Likely propagates mtds via union link, parallel to other link type cases
             (missing-larkc 35424))))))

;; [Clyc] NEW. The depth signature of a residual conjunction, literal by
;; literal as the original had it (in stripped code,
;; compute-residual-transformation-mtds): a literal that came from the rule's
;; antecedent is one deeper than the focal literal the rule rewrote, and a
;; literal that came from the rest of the conjunction keeps the depth it had
;; there. Giving every literal "the deepest plus one" cost a rule step that
;; was never taken: (samebuy ?X ?Y) from two (bought ...) literals, each
;; itself from a rule, needed depth 3 for the server's 2 (steps-test.sh
;; shopscen). NIL when the literals cannot be told apart.
(defun clyc-residual-conjunction-mtds (parent-mtds t-link)
  (let* ((motivation (gethash t-link *clyc-residual-link-motivations*))
         (clauses (gethash t-link *clyc-residual-link-literals*))
         (jo-link (cdr motivation))
         (mapped (transformation-link-supporting-mapped-problem t-link)))
    (when (and motivation clauses mapped (consp parent-mtds)
               (singleton? (problem-query (mapped-problem-problem mapped))))
      (let* ((focal-mtds (join-ordered-link-focal-mtds jo-link parent-mtds))
             ;; [Clyc] 2026-12-31: in the order of the non-focal problem's
             ;; own literals, which is the order of (SECOND CLAUSES)
             (non-focal-mtds (let ((ported (join-ordered-link-non-focal-mtds jo-link parent-mtds)))
                               (if (join-ordered-link-has-non-focal-mapped-problem? jo-link)
                                   (clyc-join-ordered-side-mtds
                                    jo-link (join-ordered-link-non-focal-mapped-problem jo-link)
                                    parent-mtds ported)
                                   ported)))
             (focal-depth (and focal-mtds
                               (ignore-errors
                                (let ((*transformation-depth-computation* :counterintuitive))
                                  (min-transformation-depth-from-signature focal-mtds)))))
             (antecedent (first clauses))
             (non-focal (second clauses))
             (clause (apply-bindings (mapped-problem-variable-map mapped)
                                     (copy-tree (problem-sole-clause
                                                 (mapped-problem-problem mapped)))))
             (ok? t))
        (when (integerp focal-depth)
          (labels ((non-focal-depths (lits depths)
                     ;; LITS of the non-focal clause with their depths
                     (cond ((integerp non-focal-mtds)
                            (mapcar (lambda (lit) (cons lit non-focal-mtds)) lits))
                           ((and (listp depths) (= (length depths) (length lits)))
                            (mapcar #'cons lits depths))
                           (t (setf ok? nil) nil)))
                   (depth-of (lit antecedent-lits table)
                     (let ((from-rule (and (member lit antecedent-lits :test #'equal)
                                           (1+ focal-depth)))
                           (from-rest (cdr (assoc lit table :test #'equal))))
                       (cond ((and (integerp from-rule) (integerp from-rest))
                              (min from-rule from-rest))
                             ((integerp from-rule) from-rule)
                             ((integerp from-rest) from-rest)
                             (t (setf ok? nil) 0)))))
            (let* ((neg-table (non-focal-depths (neg-lits non-focal)
                                                (and (consp non-focal-mtds) (first non-focal-mtds))))
                   (pos-table (non-focal-depths (pos-lits non-focal)
                                                (and (consp non-focal-mtds) (second non-focal-mtds))))
                   (result (list (mapcar (lambda (lit) (depth-of lit (neg-lits antecedent) neg-table))
                                         (neg-lits clause))
                                 (mapcar (lambda (lit) (depth-of lit (pos-lits antecedent) pos-table))
                                         (pos-lits clause)))))
              (when ok?
                (intern-problem-query-depth-signature result)))))))))

(defun propagate-mtds-via-transformation-link (parent-mtds t-link inference)
  ;; [Clyc] A link that stands for a residual transformation link is on a
  ;; conjunction, whose signature has a depth for each literal; see
  ;; clyc-residual-conjunction-mtds. When that cannot tell, the residual
  ;; conjunction gets one more than the deepest.
  (must (or (single-literal-problem-query-depth-signature-p parent-mtds)
            (clyc-residual-link-motivating-transformation-link t-link))
        "Time to support ~S propagation" parent-mtds)
  (when (problem-link-with-supporting-problem-p t-link)
    (let* ((supporting-problem (problem-link-sole-supporting-problem t-link))
           (supporting-problem-query (problem-query supporting-problem))
           (parent-depth (if (single-literal-problem-query-depth-signature-p parent-mtds)
                             parent-mtds
                             (let ((deepest 0))
                               (labels ((walk (x)
                                          (cond ((integerp x) (setf deepest (max deepest x)))
                                                ((consp x) (walk (car x)) (walk (cdr x))))))
                                 (walk parent-mtds))
                               deepest)))
           (child-mtds (or (and (not (single-literal-problem-query-depth-signature-p parent-mtds))
                                (ignore-errors (clyc-residual-conjunction-mtds parent-mtds t-link)))
                           (new-initial-pqds supporting-problem-query (1+ parent-depth)))))
      (propagate-min-transformation-depth-signature supporting-problem child-mtds inference))))

;; (defun propagate-mtds-via-residual-transformation-link (parent-mtds rt-link inference) ...) -- active declareFunction, no body
;; (defun compute-residual-transformation-mtds (parent-mtds rt-link) ...) -- active declareFunction, no body

(defun propagate-mtds-via-join-ordered-link (parent-mtds jo-link inference)
  (let* ((focal-problem (join-ordered-link-focal-problem jo-link))
         (focal-mtds (join-ordered-link-focal-mtds jo-link parent-mtds)))
    ;; [Clyc] Until the link's other side is connected it has no focal
    ;; spec, and the focal problem got no depth; if the other side never
    ;; came, it never did. The focal literal's depth is then found by
    ;; matching the literal, as under a split.
    (when (and (null focal-mtds) (consp parent-mtds))
      (let ((mtds (ignore-errors
                   (intern-problem-query-depth-signature
                    (split-problem-conjunct-mtds
                     (problem-link-supported-problem jo-link)
                     (join-ordered-link-focal-mapped-problem jo-link)
                     parent-mtds)))))
        (when (or (integerp mtds)
                  (and (consp mtds) (not (tree-find :uninitialized mtds))))
          (propagate-min-transformation-depth-signature focal-problem mtds inference))))
    (when focal-mtds
      (setf focal-mtds (clyc-join-ordered-side-mtds
                        jo-link (join-ordered-link-focal-mapped-problem jo-link)
                        parent-mtds focal-mtds))
      (propagate-min-transformation-depth-signature focal-problem focal-mtds inference)
      (when (join-ordered-link-has-non-focal-mapped-problem? jo-link)
        (let* ((non-focal-problem (join-ordered-link-non-focal-problem jo-link))
               (non-focal-mtds (join-ordered-link-non-focal-mtds jo-link parent-mtds)))
          (when non-focal-mtds
            (setf non-focal-mtds (clyc-join-ordered-side-mtds
                                  jo-link (join-ordered-link-non-focal-mapped-problem jo-link)
                                  parent-mtds non-focal-mtds))
            (propagate-min-transformation-depth-signature non-focal-problem non-focal-mtds inference))))))
  nil)

;; [Clyc] NEW 2026-12-31. NEW-SUBCLAUSE-PQDS gives the depths of a side of a
;; join in the order its literals have in the conjunction; the side is a
;; problem of its own, whose literals are sorted for themselves, and the two
;; orders need not agree. Then a depth stood against the wrong literal: of
;; (p3 ?X) (r1 ?Y ?X) (p0 ?X) (p0 ?Y) with depths (1 0 1 0) the rest without
;; (p0 ?Y) is the problem (p0 ?X) (p3 ?X) (r1 ?Y ?X) and got (1 0 1), and the
;; least of several such gave (p0 ?X) (p3 ?X), the antecedent of a rule,
;; depth 0, so a rule was used on (p3 ?X) one step too deep (steps-test.sh
;; tmi6 C13: 5 answers at depth 1, the server 4). A side of two or more
;; literals now gets its depths literal by literal, as under a split.
(defparameter *clyc-match-join-side-depths?* t)

(defun clyc-join-ordered-side-mtds (jo-link mapped-problem parent-mtds ported-mtds)
  (if (and *clyc-match-join-side-depths?*
           mapped-problem
           (consp ported-mtds)
           (consp parent-mtds))
      (let ((mtds (ignore-errors
                   (intern-problem-query-depth-signature
                    (split-problem-conjunct-mtds
                     (problem-link-supported-problem jo-link) mapped-problem parent-mtds)))))
        (if (and (consp mtds) (not (tree-find :uninitialized mtds)))
            mtds
            ported-mtds))
      ported-mtds))

(defun join-ordered-link-focal-mtds (jo-link parent-mtds)
  (let ((focal-spec (join-ordered-link-focal-supporting-problem-spec jo-link)))
    (when focal-spec
      (new-subclause-pqds parent-mtds focal-spec))))

(defun join-ordered-link-non-focal-mtds (jo-link parent-mtds)
  (let ((non-focal-spec (join-ordered-link-non-focal-supporting-problem-spec jo-link)))
    (when non-focal-spec
      (new-subclause-pqds parent-mtds non-focal-spec))))

;; (defun join-ordered-tactic-lookahead-mtds (tactic parent-mtds) ...) -- active declareFunction, no body

(defun propagate-mtds-via-split-link (parent-mtds split-link inference)
  (let ((split-problem (problem-link-supported-problem split-link)))
    (do-problem-link-supporting-mapped-problems (conjunct-mapped-problem split-link)
      (let* ((conjunct-problem (mapped-problem-problem conjunct-mapped-problem))
             (conjunct-mtds (split-problem-conjunct-mtds split-problem conjunct-mapped-problem parent-mtds)))
        (setf conjunct-mtds (intern-problem-query-depth-signature conjunct-mtds))
        (propagate-min-transformation-depth-signature conjunct-problem conjunct-mtds inference))))
  nil)

;; (defun split-tactic-lookahead-mtds (tactic parent-mtds) ...) -- active declareFunction, no body

(defun split-problem-conjunct-mtds (split-problem conjunct-mapped-problem parent-mtds)
  (let* ((conjunct-problem (mapped-problem-problem conjunct-mapped-problem))
         (literal-map (split-problem-conjunct-literal-map split-problem conjunct-mapped-problem))
         (conjunct-mtds (copy-tree (new-initial-pqds (problem-query conjunct-problem) :uninitialized))))
    (setf conjunct-mtds (napply-literal-map parent-mtds literal-map conjunct-mtds))
    conjunct-mtds))

(defun split-problem-conjunct-literal-map (split-problem conjunct-mapped-problem)
  (let* ((split-problem-query (problem-query split-problem))
         (split-problem-clause (first split-problem-query))
         (conjunct-variable-map (mapped-problem-variable-map conjunct-mapped-problem))
         (conjunct-problem (mapped-problem-problem conjunct-mapped-problem))
         (conjunct-problem-query (problem-query conjunct-problem))
         (conjunct-problem-clause (first conjunct-problem-query))
         (conjunct-problem-clause-wrt-split (apply-bindings conjunct-variable-map conjunct-problem-clause)))
    (new-subclause-literal-map split-problem-clause conjunct-problem-clause-wrt-split)))

(defun propagate-mtds-via-restriction-link (parent-mtds restriction-link inference)
  (let* ((restricted-problem (problem-link-sole-supporting-problem restriction-link))
         (restricted-mtds (restriction-link-restricted-mtds restriction-link parent-mtds)))
    (propagate-min-transformation-depth-signature restricted-problem restricted-mtds inference)))

(defun restriction-link-restricted-mtds (restriction-link parent-mtds)
  (when (single-literal-problem-p (problem-link-supported-problem restriction-link))
    (return-from restriction-link-restricted-mtds parent-mtds))
  (let* ((restricted-problem (problem-link-sole-supporting-problem restriction-link))
         (literal-map (restriction-link-literal-map restriction-link))
         (restricted-mtds (copy-tree (new-initial-pqds (problem-query restricted-problem) :uninitialized))))
    (setf restricted-mtds (napply-literal-map parent-mtds literal-map restricted-mtds))
    restricted-mtds))

(defun restriction-link-literal-map (restriction-link)
  (let* ((unrestricted-clause (first (problem-query (problem-link-supported-problem restriction-link))))
         (restriction-bindings (restriction-link-bindings restriction-link))
         (unrestricted-clause-qua-restricted (apply-bindings restriction-bindings unrestricted-clause))
         (restricted-mapped-problem (problem-link-sole-supporting-mapped-problem restriction-link))
         (restricted-variable-map (mapped-problem-variable-map restricted-mapped-problem))
         (restricted-clause (first (problem-query (mapped-problem-problem restricted-mapped-problem))))
         (restricted-clause-qua-unrestricted (apply-bindings restricted-variable-map restricted-clause))
         (literal-map (compute-restricted-clause-literal-map unrestricted-clause-qua-restricted restricted-clause-qua-unrestricted)))
    literal-map))

(defun compute-restricted-clause-literal-map (unrestricted-clause restricted-clause)
  (let ((literal-map (compute-clause-literal-map unrestricted-clause restricted-clause)))
    (when (or (member-eq? nil (first literal-map))
              (member-eq? nil (second literal-map)))
      (setf unrestricted-clause (inference-simplify-contextualized-dnf-clause (copy-tree unrestricted-clause)))
      (setf literal-map (compute-clause-literal-map unrestricted-clause restricted-clause)))
    literal-map))

(defun compute-clause-literal-map (parent-clause child-clause)
  "[Cyc] Compute a mapping between the literals in the PARENT-CLAUSE to CHILD-CLAUSE."
  (destructuring-bind (parent-neg-lits parent-pos-lits) parent-clause
    (destructuring-bind (child-neg-lits child-pos-lits) child-clause
      (let ((neg-lit-map nil)
            (pos-lit-map nil))
        (dolist (parent-neg-lit parent-neg-lits)
          (let ((child-index (position parent-neg-lit child-neg-lits :test #'equal)))
            (push child-index neg-lit-map)))
        (dolist (parent-pos-lit parent-pos-lits)
          (let ((child-index (position parent-pos-lit child-pos-lits :test #'equal)))
            (push child-index pos-lit-map)))
        (setf pos-lit-map (nreverse pos-lit-map))
        (list neg-lit-map pos-lit-map)))))

;; (defun propagate-mtds-via-union-link (parent-mtds union-link inference) ...) -- active declareFunction, no body
;; (defun union-tactic-lookahead-mtds (tactic parent-mtds) ...) -- active declareFunction, no body
;; (defun problem-query-depth-signature-p (object) ...) -- active declareFunction, no body

(defun single-literal-problem-query-depth-signature-p (object)
  (non-negative-integer-p object))

;; (defun multi-literal-problem-query-depth-signature-p (object) ...) -- active declareFunction, no body
;; (defun multi-clause-problem-query-depth-signature-p (object) ...) -- active declareFunction, no body

;; intern-problem-query-depth-signature is a globally-cached function (defun-cached pattern).
;; clear-intern-problem-query-depth-signature and remove-intern-problem-query-depth-signature
;; are generated by the defun-cached form.
(defun-cached intern-problem-query-depth-signature (pqds)
    (:test equal :declare ((type problem-query-depth-signature-p pqds)))
  (copy-tree pqds))

(defun new-initial-pqds (problem-query &optional (depth 0))
  (cond ((single-literal-problem-query-p problem-query)
         depth)
        ((singleton? problem-query)
         (new-initial-clause-pqds (first problem-query) depth))
        (t (let ((clause-pqds-list nil))
             (dolist (contextualized-clause problem-query)
               (push (new-initial-clause-pqds contextualized-clause depth) clause-pqds-list))
             (setf clause-pqds-list (nreverse clause-pqds-list))
             (when (integerp depth)
               (setf clause-pqds-list (intern-problem-query-depth-signature clause-pqds-list)))
             clause-pqds-list))))

(defun new-initial-clause-pqds (contextualized-clause &optional (depth 0))
  (let ((pqds (list (make-list (length (neg-lits contextualized-clause)) :initial-element depth)
                    (make-list (length (pos-lits contextualized-clause)) :initial-element depth))))
    (when (integerp depth)
      (setf pqds (intern-problem-query-depth-signature pqds)))
    pqds))

(defun new-subclause-pqds (parent-pqds subclause-spec)
  (declare (type multi-literal-problem-query-depth-signature-p parent-pqds))
  (destructuring-bind (neg-lit-pqds pos-lit-pqds) parent-pqds
    (destructuring-bind (neg-lit-specs pos-lit-specs) subclause-spec
      (let ((result-neg-lit-pqds nil)
            (result-pos-lit-pqds nil))
        (dolist (neg-lit-spec neg-lit-specs)
          (push (nth neg-lit-spec neg-lit-pqds) result-neg-lit-pqds))
        (dolist (pos-lit-spec pos-lit-specs)
          (push (nth pos-lit-spec pos-lit-pqds) result-pos-lit-pqds))
        (setf result-neg-lit-pqds (nreverse result-neg-lit-pqds))
        (setf result-pos-lit-pqds (nreverse result-pos-lit-pqds))
        (cond ((and (null result-neg-lit-pqds)
                    (singleton? result-pos-lit-pqds))
               (first result-pos-lit-pqds))
              ((and (null result-pos-lit-pqds)
                    (singleton? result-neg-lit-pqds))
               (first result-neg-lit-pqds))
              (t (intern-problem-query-depth-signature
                  (list result-neg-lit-pqds result-pos-lit-pqds))))))))

;; pqds-depth is a globally-cached function (defun-cached pattern).
;; Both pqds-depth-internal and pqds-depth have no bodies in Java.
;; clear-pqds-depth and remove-pqds-depth are also generated by defun-cached.
;; (defun-cached pqds-depth (pqds mode) (:test equal) ...) -- active declareFunction, no body
;; (defun clear-pqds-depth () ...) -- active declareFunction, no body (generated by defun-cached)
;; (defun remove-pqds-depth (pqds mode) ...) -- active declareFunction, no body (generated by defun-cached)

;; [Clyc] The three merge functions were stripped (35425, 35422, 35420, 35418),
;; so a problem reached by two routes at different rule depths, which every
;; join under a rule is, signalled an error. RECONSTRUCTED from the name of the
;; file: a signature holds the least number of rule applications by which each
;; literal has been reached, so two signatures merge to the lesser number for
;; each literal. A signature is a number for a single literal, a list of two
;; lists of numbers (negative and positive literals) for a clause, and a list
;; of those for several clauses; one walk covers all three shapes.
(defun pqds-merge (pqds1 pqds2)
  (cond ((equal pqds1 pqds2) pqds1)
        ((and (atom pqds1) (atom pqds2)) (single-literal-pqds-merge pqds1 pqds2))
        ((and (consp pqds1) (consp pqds2) (= (length pqds1) (length pqds2)))
         (mapcar #'pqds-merge pqds1 pqds2))
        (t pqds1)))

(defun single-literal-pqds-merge (pqds1 pqds2)
  "The lesser depth; a value that is not a number yet (:UNINITIALIZED) gives way."
  (cond ((not (integerp pqds1)) pqds2)
        ((not (integerp pqds2)) pqds1)
        (t (min pqds1 pqds2))))

(defun new-subclause-literal-map (clause subclause &optional (missing nil))
  (destructuring-bind (clause-neg-lits clause-pos-lits) clause
    (destructuring-bind (subclause-neg-lits subclause-pos-lits) subclause
      (let ((map-neg-lits (make-list (length clause-neg-lits) :initial-element missing))
            (map-pos-lits (make-list (length clause-pos-lits) :initial-element missing)))
        (loop for clause-lit in clause-neg-lits
              for clause-index from 0
              do (let ((subclause-index (position clause-lit subclause-neg-lits :test #'equal)))
                   (when (integerp subclause-index)
                     (setf (nth clause-index map-neg-lits) subclause-index))))
        (loop for clause-lit in clause-pos-lits
              for clause-index from 0
              do (let ((subclause-index (position clause-lit subclause-pos-lits :test #'equal)))
                   (when (integerp subclause-index)
                     (setf (nth clause-index map-pos-lits) subclause-index))))
        (let ((literal-map (list map-neg-lits map-pos-lits)))
          (must (tree-find-if #'integerp literal-map)
                "Failed literal map ~S" literal-map)
          literal-map)))))

(defun napply-literal-map (source-mtds literal-map target-mtds)
  (destructuring-bind (source-neg-mtds-list source-pos-mtds-list) source-mtds
    (destructuring-bind (neg-lit-map pos-lit-map) literal-map
      (let ((target-neg-mtds-list (if (consp target-mtds) (first target-mtds) nil))
            (target-pos-mtds-list (if (consp target-mtds) (second target-mtds) nil)))
        (loop for source-neg-mtds-17 in source-neg-mtds-list
              for neg-index-18 in neg-lit-map
              do (when (integerp neg-index-18)
                   (if (consp target-mtds)
                       (setf (nth neg-index-18 target-neg-mtds-list) source-neg-mtds-17)
                       (setf target-mtds source-neg-mtds-17))))
        (loop for source-pos-mtds-19 in source-pos-mtds-list
              for pos-index-20 in pos-lit-map
              do (when (integerp pos-index-20)
                   (if (consp target-mtds)
                       (setf (nth pos-index-20 target-pos-mtds-list) source-pos-mtds-19)
                       (setf target-mtds source-pos-mtds-19)))))))
  target-mtds)

(defun tree-sum (tree)
  "[Cyc] Return the sum of all numbers in TREE."
  (tree-sum-recursive tree 0))

(defun tree-sum-recursive (tree accumulator)
  (cond ((numberp tree)
         (setf accumulator (+ accumulator tree)))
        ((atom tree))
        (t (let ((sublist tree)
                 (first nil))
             (loop while (not (atom (rest sublist)))
                   do (setf first (first sublist))
                      (setf accumulator (tree-sum-recursive first accumulator))
                      (setf sublist (rest sublist)))
             (setf accumulator (tree-sum-recursive (first sublist) accumulator))
             (setf accumulator (tree-sum-recursive (rest sublist) accumulator)))))
  accumulator)

(defun tree-min-number (tree)
  "[Cyc] Return the lowest number TREE."
  (tree-min-number-recursive tree :positive-infinity))

(defun tree-min-number-recursive (tree lowest)
  (cond ((potentially-infinite-number-p tree)
         (setf lowest (potentially-infinite-number-min lowest tree)))
        ((atom tree))
        (t (let ((sublist tree)
                 (first nil))
             (loop while (not (atom (rest sublist)))
                   do (setf first (first sublist))
                      (setf lowest (tree-min-number-recursive first lowest))
                      (setf sublist (rest sublist)))
             (setf lowest (tree-min-number-recursive (first sublist) lowest))
             (setf lowest (tree-min-number-recursive (rest sublist) lowest)))))
  lowest)

;; (defun validate-problem-store-wrt-mtsd (store &optional stream) ...) -- active declareFunction, no body
;; (defun validate-min-transformation-depth-signature-propagation (problem &optional stream) ...) -- active declareFunction, no body

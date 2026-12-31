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

(deflexical *residual-transformation-link-motivating-object-test* #'equal
  "[Cyc] The test used in the set-contents for the data of residual transformation links")

(defun residual-transformation-link-p (object)
  (and (problem-link-p object)
       (eq :residual-transformation (problem-link-type object))))

;; (defun find-residual-transformation-link (join-ordered-link transformation-link) ...) -- active declareFunction, no body
;; (defun new-residual-transformation-link (store supported-problem join-ordered-link transformation-link variable-map) ...) -- active declareFunction, no body
;; (defun destroy-residual-transformation-link (residual-transformation-link) ...) -- active declareFunction, no body
;; (defun destroy-join-ordered-link-wrt-residual-transformation-links (join-ordered-link) ...) -- active declareFunction, no body
;; (defun destroy-transformation-link-wrt-residual-transformation-links (transformation-link) ...) -- active declareFunction, no body
;; (defun residual-transformation-link-supporting-mapped-problem (residual-transformation-link) ...) -- active declareFunction, no body
;; (defun residual-transformation-link-supporting-problem (residual-transformation-link) ...) -- active declareFunction, no body
;; (defun residual-transformation-link-supporting-variable-map (residual-transformation-link) ...) -- active declareFunction, no body
;; (defun residual-transformation-link-motivating-join-ordered-link (residual-transformation-link) ...) -- active declareFunction, no body
;; (defun residual-transformation-link-motivating-transformation-link (residual-transformation-link) ...) -- active declareFunction, no body
;; (defun residual-transformation-link-conjunctive-problem-dont-care-variable-map (residual-transformation-link) ...) -- active declareFunction, no body
;; (defun residual-transformation-link-residual-conjunction-literal-map (residual-transformation-link) ...) -- active declareFunction, no body
;; (defun residual-transformation-link-motivated-by-link-pair? (residual-transformation-link join-ordered-link transformation-link) ...) -- active declareFunction, no body
;; (defun residual-transformation-link-motivated-by-join-ordered-link? (residual-transformation-link join-ordered-link) ...) -- active declareFunction, no body
;; (defun residual-transformation-link-motivated-by-transformation-link? (residual-transformation-link transformation-link) ...) -- active declareFunction, no body
;; (defun residual-transformation-link-residual-problem (residual-transformation-link) ...) -- active declareFunction, no body
;; (defun residual-transformation-link-rule-assertion (residual-transformation-link) ...) -- active declareFunction, no body
;; (defun set-residual-transformation-link-data (residual-transformation-link join-ordered-link transformation-link dont-care-variable-map conjunction-literal-map) ...) -- active declareFunction, no body

(defun maybe-possibly-add-residual-transformation-links-via-join-ordered-link (join-ordered-link)
  (when (problem-store-transformation-allowed?
         (problem-link-store join-ordered-link))
    (possibly-add-residual-transformation-links-via-join-ordered-link join-ordered-link)))

(defun maybe-possibly-add-residual-transformation-links-via-transformation-link (transformation-link)
  (when (problem-store-transformation-allowed?
         (problem-link-store transformation-link))
    (when (problem-link-with-supporting-problem-p transformation-link)
      (possibly-add-residual-transformation-links-via-transformation-link transformation-link))))

(defun possibly-add-residual-transformation-links-via-join-ordered-link (join-ordered-link)
  (let ((focal-problem (join-ordered-link-focal-problem join-ordered-link))
        (total 0))
    (do-set (transformation-link (problem-argument-links focal-problem))
      (when (problem-link-has-type? transformation-link :transformation)
        (when (problem-link-with-supporting-problem-p transformation-link)
          ;; Likely calls possibly-add-residual-transformation-link with join-ordered-link
          ;; and transformation-link, returning whether one was added.
          ;; Evidence: the parallel function below has the same structure and same missing-larkc pattern.
          (when (possibly-add-residual-transformation-link join-ordered-link transformation-link)
            (incf total)))))
    total))

(defun possibly-add-residual-transformation-links-via-transformation-link (transformation-link)
  (let* ((supported-problem (problem-link-supported-problem transformation-link))
         (total 0)
         (problem-var supported-problem))
    (do-set (join-ordered-link (problem-dependent-links supported-problem))
      (when (problem-link-has-type? join-ordered-link :join-ordered)
        (do-problem-link-supporting-mapped-problems
            (conjunct-mapped-problem join-ordered-link :open? t)
          (when (eq problem-var (mapped-problem-problem conjunct-mapped-problem))
            ;; Likely calls possibly-add-residual-transformation-link with join-ordered-link
            ;; and transformation-link, returning whether one was added.
            ;; Evidence: parallel to the function above; both iterate links and conditionally add rt links.
            (when (possibly-add-residual-transformation-link join-ordered-link transformation-link)
              (incf total))))))
    total))

;; [Clyc] NEW, not a reconstruction. The body, and everything it would call to
;; build a residual transformation link, was stripped. Such a link is made
;; when the focal literal of a join is rewritten by a rule: it joins the
;; rule's antecedent with the rest of the conjunction as one problem, so that
;; another literal of the conjunction can bind a variable before the
;; antecedent is asked. Without it
;;   (#$and (#$arg2Genl ?W ?X) (#$requiredArg1Pred ?X #$subSituations))
;; with one rule step gave 420 of the server's 1,114 answers
;; (answers-test.sh prules).
;;
;; The link type itself is not built here. The same thing is said with an
;; ordinary transformation link on the conjunction: the conjunction is proved
;; by the rule from the residual conjunction, and the transformation worker's
;; own code for bindings, proofs and depth does the rest. The bindings of the
;; motivating link are in the focal problem's variables and are moved into
;; the conjunction's through the join link's variable map; the rule's
;; variables (the non-base ones) stay as they are.
(defglobal *clyc-residual-link-motivations* (make-hash-table :test #'eq :weakness :key)
  "[Clyc] A transformation link that stands for a residual transformation
link -> the transformation link on the focal problem that motivated it.")

(defglobal *clyc-residual-link-literals* (make-hash-table :test #'eq :weakness :key)
  "[Clyc] A link that stands for a residual transformation link -> (ANTECEDENT
RESTRICTED-NON-FOCAL), the two clauses its residual conjunction was put
together from, in the variables of the conjunction the link is on. Read by
the depth signature (clyc-residual-conjunction-mtds).")

(defun clyc-residual-link-motivating-transformation-link (link)
  (car (gethash link *clyc-residual-link-motivations*)))

(defun clyc-problem-is-a-question? (problem)
  "Is PROBLEM the root of an inference (has an answer link above it)?"
  (do-set (link (problem-dependent-links problem))
    (when (eq :answer (problem-link-type link))
      (return-from clyc-problem-is-a-question? t)))
  nil)

(defun clyc-problem-rests-on? (problem ancestor)
  "Does ANCESTOR depend on PROBLEM, through any chain of links?"
  (let ((seen (make-hash-table :test #'eq))
        (queue (list problem))
        (steps 0))
    (setf (gethash problem seen) t)
    (loop while (and queue (< steps 5000))
          do (let ((current (pop queue)))
               (incf steps)
               (do-set (link (problem-dependent-links current))
                 (let ((above (ignore-errors (problem-link-supported-problem link))))
                   (when (and above (problem-p above))
                     (when (eq above ancestor)
                       (return-from clyc-problem-rests-on? t))
                     (unless (gethash above seen)
                       (setf (gethash above seen) t)
                       (push above queue)))))))
    nil))

(defparameter *clyc-residual-nesting-limit?* t)
(defparameter *clyc-residual-nesting-wide-cap* 16
  "[Clyc] The most the bound L * (2^D - 1) may allow (see CLYC-RESIDUAL-NESTING-REACHES-DEPTH-LIMIT?).")
(defparameter *clyc-residual-nesting-extra* 2
  "[Clyc] How many more residual links, one under another, a conjunction may
be reached through than the question allows rule steps. Fitted, not derived:
with 0 a conjunction of two literals that each need a rule lost its answers
at depth 1 (steps-test.sh aggscen, retscen, shopscen), with 1 one of three
such literals did (crsscen), and with no limit the rule macros at depth 2 ran
to the cap of 100,000 problems (macscen: (#$relationAllExistsCount P ?C ?W ?N)
now ends with 1,242 problems; the server has 295, and no conjunction of more
than 14 literals where Clyc had 25 and more).
2026-12-31: 2 again. The limit is now also L * (2^D - 1) (see
CLYC-RESIDUAL-NESTING-REACHES-DEPTH-LIMIT?), which covers the case below, and
4 gave answers below the depth the server needs (steps-test.sh tmk1 C06).
2026-12-30: 4, was 2. (#$and (beat ?X ?Y) (beat ?Y ?X)) at depth 2, each
literal from a rule over two literals that each need a rule, takes six rule
steps one under another; with 2 it had no answer below depth 4 (the server:
2 answers at depth 2; steps-test.sh cupscen). macscen is the same and as
fast with 4.")

;; [Clyc] NEW
(defun clyc-residual-nesting-reaches-depth-limit? (problem)
  "Was PROBLEM reached only through as many residual links, one under
another, as the question allows rule steps? Then it gets no further one. Each
residual link is a rule step on some literal of a conjunction, and depth is
counted for each literal, so with rules that conclude one another and long
antecedents (#$relationAllExistsCount, Max and Min) the literals still short
of the limit were rewritten in turn without end (steps-test.sh macscen; the
server ends with 691 problems at depth 2). Two steps under one another are
needed at depth 2: (samebuy ?X ?Y) from two (bought ...) literals, each from
a rule (steps-test.sh shopscen).
The nesting is the least number of residual links on a way up from PROBLEM
to a single literal or the question; a sub-conjunction left by a join or made
by a restriction or split is as deep as the conjunction it came from."
  (let ((limit nil)
        (literals 0))
    (do-id-index (id inference (problem-store-inference-id-index (problem-store problem)))
      (let ((l (inference-max-transformation-depth inference)))
        (when (integerp l)
          (setf limit (if limit (max limit l) l))))
      ;; [Clyc] 2026-12-30: the literals of the question
      (let ((root (ignore-errors (inference-root-problem inference))))
        (when root
          (setf literals
                (max literals
                     (or (ignore-errors
                          (loop for clause in (problem-query root)
                                sum (+ (length (neg-lits clause)) (length (pos-lits clause)))))
                         0))))))
    (unless limit
      (return-from clyc-residual-nesting-reaches-depth-limit? nil))
    ;; [Clyc] 2026-12-30 (steps test cupjoin). The rule steps of a proof come
    ;; one under another here, and a question of L literals at depth D may
    ;; need L steps for each level of each literal: three (beat ...)
    ;; literals at depth 2, each from a rule over two literals that each
    ;; need a rule, take nine, and had no answer under the limit of depth
    ;; plus *CLYC-RESIDUAL-NESTING-EXTRA* (the server: 6). The limit is now
    ;; the larger of that and L * (2^D - 1), at most 16. With no limit at
    ;; all a disjunction of two such literals does not end.
    ;; 2026-12-31: only for a question of two or more literals. For one
    ;; literal it gave 7 at depth 3 where depth plus extra is 5, and four
    ;; questions on recursive rules ran to their time limit (tmz6).
    (setf limit (max (+ limit *clyc-residual-nesting-extra*)
                     (if (< literals 2)
                         0
                         (min *clyc-residual-nesting-wide-cap* (* literals (1- (expt 2 (min limit 5))))))))
    ;; search upwards, least nesting first; only ways with fewer than LIMIT
    ;; residual links are followed
    (let ((seen (make-hash-table :test #'eq))
          (levels (make-array (max limit 1) :initial-element nil))
          (steps 0))
      (when (< 0 limit)
        (push problem (aref levels 0)))
      (dotimes (level limit)
        (loop while (aref levels level)
              do (let ((current (pop (aref levels level))))
                   (unless (gethash current seen)
                     (setf (gethash current seen) t)
                     (when (or (> (incf steps) 3000)
                               (single-literal-problem-p current)
                               (clyc-problem-is-a-question? current))
                       (return-from clyc-residual-nesting-reaches-depth-limit?
                         (> steps 3000)))
                     (do-set (link (problem-dependent-links current))
                       (let ((above (ignore-errors (problem-link-supported-problem link))))
                         (when (and above (problem-p above) (not (gethash above seen)))
                           (if (clyc-residual-link-motivating-transformation-link link)
                               (when (< (1+ level) limit)
                                 (push above (aref levels (1+ level))))
                               (push above (aref levels level))))))))))
      t)))

;; [Clyc] NEW
(defun clyc-focal-literal-at-depth-limit? (join-ordered-link)
  "Is the focal literal of JOIN-ORDERED-LINK, in its conjunction, already as
many rule steps deep as every inference on the store allows? The focal problem
is shared, and can have rule links made for it where it was less deep; joined
to this conjunction they would put literals beyond the limit. The depth of a
conjunction is that of its least deep literal, so nothing later stops it
(steps-test.sh macscen: chains of (#$numericallyEquals ?M ?N) without end)."
  (let* ((problem (problem-link-supported-problem join-ordered-link))
         (any? nil))
    (do-id-index (id inference (problem-store-inference-id-index (problem-store problem)))
      (let* ((limit (inference-max-transformation-depth inference))
             (mtds (and (integerp limit)
                        (problem-min-transformation-depth-signature problem inference)))
             (focal-mtds (and (consp mtds)
                              (join-ordered-link-focal-mtds join-ordered-link mtds)))
             (depth (and focal-mtds (min-transformation-depth-from-signature focal-mtds))))
        (unless (and (integerp depth) (>= depth limit))
          (return-from clyc-focal-literal-at-depth-limit? nil))
        (setf any? t)))
    any?))

(defun possibly-add-residual-transformation-link (join-ordered-link transformation-link)
  (let* ((problem (problem-link-supported-problem join-ordered-link))
         (store (problem-store problem))
         (focal-mapped-problem (join-ordered-link-focal-mapped-problem join-ordered-link))
         (antecedent-mapped-problem
           (transformation-link-supporting-mapped-problem transformation-link)))
    (when (and focal-mapped-problem
               antecedent-mapped-problem
               (null (clyc-residual-link-motivating-transformation-link transformation-link))
               (eq (mapped-problem-problem focal-mapped-problem)
                   (problem-link-supported-problem transformation-link))
               (singleton? (problem-query problem))
               (singleton? (problem-query (mapped-problem-problem antecedent-mapped-problem)))
               (not (clyc-focal-literal-at-depth-limit? join-ordered-link))
               (or (not *clyc-residual-nesting-limit?*)
                   (not (clyc-residual-nesting-reaches-depth-limit? problem)))
               ;; once for each pair
               (not (do-set (link (problem-argument-links problem))
                      (let ((motivation (gethash link *clyc-residual-link-motivations*)))
                        (when (and motivation
                                   (eq (car motivation) transformation-link)
                                   (eq (cdr motivation) join-ordered-link))
                          (return t))))))
      (let* ((focal-map (mapped-problem-variable-map focal-mapped-problem))
             (non-focal-mapped-problem
               (join-ordered-link-non-focal-mapped-problem join-ordered-link))
             (non-focal-clause
               (apply-bindings (mapped-problem-variable-map non-focal-mapped-problem)
                               (problem-sole-clause
                                (mapped-problem-problem non-focal-mapped-problem))))
             ;; focal problem's variables -> the conjunction's
             (transformation-bindings
               (apply-bindings focal-map
                               (copy-tree (transformation-link-bindings transformation-link))))
             (antecedent-clause
               (apply-bindings focal-map
                               (apply-bindings
                                (mapped-problem-variable-map antecedent-mapped-problem)
                                (copy-tree (problem-sole-clause
                                            (mapped-problem-problem antecedent-mapped-problem))))))
             ;; The bindings can be a chain: with one variable of the
             ;; question matched to two of the rule,
             ;; (#$multiplicationUnits ?X ?X N) against
             ;; (#$multiplicationUnits ?A ?B ?C), they are (?X . ?A)
             ;; (?A . ?B), and the antecedent is written with ?B. Followed
             ;; one step only, the other literal kept ?A and was no longer
             ;; joined to the antecedent: every time unit was an answer
             ;; (answers test sampandd1). They are followed to the end.
             (restricted-non-focal-clause
               (let ((clause (copy-tree non-focal-clause)))
                 (dotimes (i 8 clause)
                   (let ((next (apply-bindings transformation-bindings (copy-tree clause))))
                     (when (equal next clause) (return clause))
                     (setf clause next)))))
             (residual-clause (make-clause (append (neg-lits antecedent-clause)
                                                   (neg-lits restricted-non-focal-clause))
                                           (append (pos-lits antecedent-clause)
                                                   (pos-lits restricted-non-focal-clause))))
             (residual-mapped-problem
               (find-or-create-problem
                store (new-problem-query-from-contextualized-clause residual-clause))))
        (when residual-mapped-problem
          (let ((link (new-problem-link :transformation problem)))
            (new-transformation-link-data link)
            (set-transformation-link-hl-module
             link (transformation-link-hl-module transformation-link))
            (set-transformation-link-bindings link transformation-bindings)
            (set-transformation-link-supports
             link (transformation-link-supports transformation-link))
            (set-transformation-link-non-explanatory-subquery link nil)
            (setf (gethash link *clyc-residual-link-motivations*)
                  (cons transformation-link join-ordered-link))
            (setf (gethash link *clyc-residual-link-literals*)
                  (list antecedent-clause restricted-non-focal-clause))
            ;; [Clyc] Not when the focal problem itself rests on this
            ;; conjunction.  A recursive rule, (anc ?X ?Z) from
            ;; (parent ?X ?Y) and (anc ?Y ?Z), has the question as the focal
            ;; literal of its own antecedent; each proof of the question
            ;; must go back into the join, or the recursion stops after one
            ;; round (3 of the server's 5 ancestors, steps-test.sh famscen).
            ;; Only when the focal problem is itself what was asked: in a
            ;; question that is a join whose literal has such a rule, the
            ;; server's answers are those of the residual conjunction
            ;; (prules; 1,114, where feeding the proofs back gives 1,274).
            ;; Tried and dropped: deciding by the conjunction's depth.
            (unless (let ((focal (mapped-problem-problem focal-mapped-problem)))
                      (and (clyc-problem-is-a-question? focal)
                           (clyc-problem-rests-on? problem focal)))
              (pushnew join-ordered-link
                       (gethash transformation-link *clyc-residual-transformation-joins*)))
            (connect-supporting-mapped-problem-with-dependent-link residual-mapped-problem link)
            (problem-link-open-all link)
            (propagate-problem-link link)
            link))))))

;; (defun compute-residual-transformation-link-query (join-ordered-link transformation-link) ...) -- active declareFunction, no body
;; (defun compute-residual-conjunction-literal-map (residual-conjunction-query motivating-conjunction-query residual-conjunction-variable-map motivating-conjunction-variable-map) ...) -- active declareFunction, no body
;; (defun compute-residual-conjunction-literal-map-internal (residual-conjunction-query motivating-conjunction-query residual-conjunction-variable-map motivating-conjunction-variable-map) ...) -- active declareFunction, no body
;; (defun new-residual-transformation-proof (residual-transformation-link supporting-proof rule-bindings) ...) -- active declareFunction, no body
;; (defun residual-transformation-proof-rule-bindings (residual-transformation-proof) ...) -- active declareFunction, no body
;; (defun residual-transformation-proof-motivating-transformation-link (residual-transformation-proof) ...) -- active declareFunction, no body
;; (defun residual-transformation-link-residual-conjunction-to-motivating-conjunction-variable-map (residual-transformation-link) ...) -- active declareFunction, no body
;; (defun conjoin-problem-queries (problem1 problem2) ...) -- active declareFunction, no body
;; (defun rt-apply-bindings (bindings formula) ...) -- active declareFunction, no body
;; (defun compute-conjunctive-problem-dont-care-variable-map (conjunction-query residual-query variable-map) ...) -- active declareFunction, no body
;; (defun transformation-link-first-unused-extended-var-number (transformation-link) ...) -- active declareFunction, no body
;; (defun filter-transformation-link-bindings (transformation-link) ...) -- active declareFunction, no body

(defun residual-transformation-proof-p (object)
  (and (proof-p object)
       (residual-transformation-link-p (proof-link object))))

;; (defun residual-transformation-proof-rule-assertion (residual-transformation-proof) ...) -- active declareFunction, no body
;; (defun residual-transformation-proof-subproof (residual-transformation-proof) ...) -- active declareFunction, no body
;; (defun bubble-up-proof-to-residual-transformation-link (residual-transformation-link proof supporting-proof) ...) -- active declareFunction, no body
;; (defun residual-transformation-proof-abnormal? (proof) ...) -- active declareFunction, no body
;; (defun problem-is-a-residual-conjunction? (problem) ...) -- active declareFunction, no body
;; (defun problem-store-problematic-residual-transformation-links (store) ...) -- active declareFunction, no body
;; (defun problem-store-problematic-residual-transformation-link-count (store) ...) -- active declareFunction, no body

(defvar *residual-transformation-proof-bubbling-triggers-additional-restrictions?* nil)
(defvar *residual-transformation-proof-bubbling-opens-split-links?* nil)

(toplevel
  (define-obsolete-register 'problem-store-problematic-residual-transformation-links '(null))
  (define-obsolete-register 'problem-store-problematic-residual-transformation-link-count '(zero)))

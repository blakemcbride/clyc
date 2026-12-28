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

(deflexical *simplification-module-names*
  '(:removal-simplification-conjunction-duplicate-literals-via-functionality))

(defun simplification-module-p (hl-module)
  (and (hl-module-p hl-module)
       (member-eq? (hl-module-name hl-module) *simplification-module-names*)))

(defparameter *simplification-modules-enabled?* t
  "[Cyc] Temporary control variable, should eventually stay T.
When non-nil, we allow for simplification modules to apply.")

;; [Clyc] RECONSTRUCTED 2026-12-28: the equivalence map, eight functions that
;; had no bodies. A map is a cons of the test and a list of (ID . MEMBERS);
;; an object not in the map is equivalent to itself alone.
(defun new-equivalence-map (&optional (test #'eql))
  (cons test nil))

(defun equivalence-map-class-ids (equivalence-map)
  (reverse (mapcar #'car (cdr equivalence-map))))

(defun equivalence-map-class-id-for-object (equivalence-map object)
  (let ((test (car equivalence-map)))
    (dolist (class (cdr equivalence-map))
      (when (member object (cdr class) :test test)
        (return (car class))))))

(defun equivalence-map-class-list-by-id (equivalence-map class-id)
  (cdr (assoc class-id (cdr equivalence-map))))

(defun equivalence-map-equivalent? (equivalence-map object1 object2)
  (or (funcall (car equivalence-map) object1 object2)
      (let ((id1 (equivalence-map-class-id-for-object equivalence-map object1)))
        (and id1
             (eql id1 (equivalence-map-class-id-for-object equivalence-map object2))))))

(defun equivalence-map-insert (equivalence-map object)
  (unless (equivalence-map-class-id-for-object equivalence-map object)
    (let ((id (if (cdr equivalence-map)
                  (1+ (reduce #'max (cdr equivalence-map) :key #'car))
                  0)))
      (push (list id object) (cdr equivalence-map))))
  equivalence-map)

(defun equivalence-map-join (equivalence-map object1 object2)
  (equivalence-map-insert equivalence-map object1)
  (equivalence-map-insert equivalence-map object2)
  (let ((id1 (equivalence-map-class-id-for-object equivalence-map object1))
        (id2 (equivalence-map-class-id-for-object equivalence-map object2)))
    (unless (eql id1 id2)
      (let ((class1 (assoc id1 (cdr equivalence-map)))
            (class2 (assoc id2 (cdr equivalence-map))))
        (setf (cdr class1) (append (cdr class1) (cdr class2)))
        (setf (cdr equivalence-map) (remove class2 (cdr equivalence-map))))))
  equivalence-map)

(defun print-equivalence-map (equivalence-map)
  (dolist (class (reverse (cdr equivalence-map)))
    (format t "~&~a: ~s~%" (car class) (cdr class)))
  equivalence-map)

(defun simplification-duplicate-literals-via-functionality-pos-lits-applicability (contextualized-dnf-clause)
  (when *simplification-modules-enabled?*
    (let ((problem (currently-active-problem)))
      (when (problem-is-a-topological-root? problem)
        (let* ((minimal-problem-query (supporting-residual-conjunction-problem-minimal-problem-query problem))
               (equivalence-classes (simplification-duplicate-literals-via-functionality-pos-lits-equivalence-classes
                                     (problem-query-sole-clause minimal-problem-query)))
               (non-singleton-classes (find-all-if-not #'singleton? equivalence-classes)))
          (when non-singleton-classes
            (return-from simplification-duplicate-literals-via-functionality-pos-lits-applicability
              ;; [Clyc] was (list (missing-larkc 30276)). RECONSTRUCTED: the
              ;; whole clause, when the classes give bindings (see
              ;; COMPUTE-SIMPLIFICATION-VIA-FUNCTIONALITY-VARIABLE-MAP).
              (when (compute-simplification-via-functionality-variable-map equivalence-classes)
                (list (clyc-whole-clause-subclause-spec contextualized-dnf-clause)))))))))
  nil)

(defun problem-is-a-topological-root? (problem)
  (do-problem-dependent-links (link problem)
    (when (or (residual-transformation-link-p link)
              ;; [Clyc] the transformation link that stands for a residual
              ;; transformation link here
              (clyc-residual-link-motivating-transformation-link link)
              (answer-link-p link)
              (and (split-link-p link)
                   (problem-is-a-topological-root? (problem-link-supported-problem link))))
      (return-from problem-is-a-topological-root? t)))
  nil)

;; [Clyc] RECONSTRUCTED 2026-12-28; the four functions had no bodies. What the
;; server does was read from its problem store: for
;; (#$and (#$arity ?P ?A) (#$arity ?P ?B) (#$genlPreds ?P #$biologicalRelatives))
;; the root problem has this module's tactic alone (cost 0, complete), and a
;; second problem holds (#$arity ?P ?A) and the #$genlPreds literal, with as
;; many proofs as the root (34: each predicate with A = B, not the 68 pairs
;; that two separate literals give, since #$arity has two values for these:
;; the number and an unnamed thing). Here the tactic makes a restriction link
;; that carries the module (SIMPLIFICATION-LINK-P), with the bindings that put
;; one variable of each class for the others.

(defun compute-simplification-via-functionality-variable-map (equivalence-classes)
  "[Clyc] The bindings that make the members of each class one: every variable
is bound to the one term of its class that is no variable, or else to the
first variable. NIL when nothing is to bind, or when a class has two terms
that are no variables (the literals then say two different things are one,
which is left to the ordinary tactics)."
  (let ((v-bindings nil))
    (dolist (class equivalence-classes)
      (when (cdr class)
        (let* ((variables (sort (remove-if-not #'hl-variable-p class) #'variable-<))
               (others (remove-if #'hl-variable-p class))
               (target (cond ((cdr others)
                              (return-from compute-simplification-via-functionality-variable-map nil))
                             (others (first others))
                             (t (first variables)))))
          (dolist (variable variables)
            (unless (equal variable target)
              (push (make-variable-binding variable target) v-bindings))))))
    (nreverse v-bindings)))

(defun problem-query-compute-simplification-via-functionality-variable-map (problem)
  (compute-simplification-via-functionality-variable-map
   (simplification-duplicate-literals-via-functionality-pos-lits-equivalence-classes
    (problem-query-sole-clause
     (supporting-residual-conjunction-problem-minimal-problem-query problem)))))

(defun simplification-duplicate-literals-via-functionality-expand (contextualized-dnf-clause)
  (declare (ignore contextualized-dnf-clause))
  (let* ((tactic *clyc-conjunctive-removal-tactic*)
         (problem (and tactic (tactic-problem tactic)))
         (v-bindings (and problem
                          (problem-query-compute-simplification-via-functionality-variable-map problem))))
    (when v-bindings
      (let ((restricted-mapped-problem (find-or-create-restricted-problem problem v-bindings)))
        (maybe-new-restriction-link problem restricted-mapped-problem v-bindings nil tactic))))
  nil)

;; [Clyc] RECONSTRUCTED: the positions in which PREDICATE is strictly
;; functional (was (missing-larkc 29770)). #$strictlyFunctionalInArgs only:
;; on the server two literals of a new predicate with that fact are made one
;; (two answers where the predicate has two values), and with
;; #$functionalInArgs, which says one value up to #$equals, they are not
;; (four answers); probed 2026-12-28, steps tests tnj1 to tnj4.
(defun clyc-functional-arg-positions (predicate)
  (when (fort-p predicate)
    (remove-duplicates
     (remove-if-not #'integerp
                    (pred-values-in-any-mt predicate #$strictlyFunctionalInArgs 1 2)))))

(defun-memoized asent-pred-inter-arg-dependent-cardinalities (pred) (:test eql :capacity 100)
  (let ((result nil))
    (dolist (tuple (pred-value-tuples-in-any-mt pred #$interArgDependentCardinality 1 '(2 3 4 5 6)))
      (push tuple result))
    result))

;; any-spec?-memoized is a state-dependent memoized function (defun-memoized pattern).
;; Both internal and wrapper bodies are stripped. Orphan $int12$1024 suggests capacity 1024.
;; (defun any-spec?-memoized-internal (spec genl &optional mt tv) ...) -- active declareFunction, no body
;; (defun any-spec?-memoized (spec genl &optional mt tv) ...) -- active declareFunction, no body

(defun simplification-duplicate-literals-via-functionality-pos-lits-equivalence-classes (contextualized-dnf-clause)
  (let ((possible-match-asents nil)
        (result nil))
    (let ((variable-constraint-tuples (dnf-variable-constraint-tuples contextualized-dnf-clause))
          (num 0))
      (declare (ignore variable-constraint-tuples))
      (dolist (lit (pos-lits contextualized-dnf-clause))
        (destructuring-bind (mt asent) lit
          (declare (ignore mt))
          (let ((asent-pred (sentence-arg0 asent)))
            (when (fort-p asent-pred)
              (let ((asent-pred-inter-arg-dependent-cardinalities
                      (asent-pred-inter-arg-dependent-cardinalities asent-pred)))
                (when asent-pred-inter-arg-dependent-cardinalities
                  (dolist (asent-pred-inter-arg-dependent-cardinality
                            asent-pred-inter-arg-dependent-cardinalities)
                    (destructuring-bind (m col1 n col2 card)
                        asent-pred-inter-arg-dependent-cardinality
                      (declare (ignore col2))
                      (when (and (eql card 1)
                                 (eq col1 #$Thing))
                        (let ((arg-from (atomic-sentence-arg asent m))
                              (arg-to (atomic-sentence-arg asent n)))
                          (when (if (fort-p arg-to)
                                    ;; Likely checks whether arg-to is a spec of some collection
                                    (missing-larkc 4983)
                                    ;; Likely checks variable constraint from variable-constraint-tuples
                                    (missing-larkc 32842))
                            (let ((fake-pred
                                    ;; Likely constructs a synthetic predicate symbol from the cardinality info
                                    (missing-larkc 7522)))
                              (push (list fake-pred arg-from arg-to) possible-match-asents)))))))))
              (when (functional-in-some-arg? asent-pred)
                (push asent possible-match-asents)))))
        (incf num)))
    (when (duplicates? possible-match-asents #'equal #'sentence-arg0)
      (let ((equivalence-map
              ;; [Clyc] was (missing-larkc 32853)
              (new-equivalence-map #'equal))
            (mapping-iteration-done? nil)
            (predicates (fast-delete-duplicates (mapcar #'sentence-arg0 possible-match-asents))))
        (loop until mapping-iteration-done?
              do (setf mapping-iteration-done? t)
                 (dolist (predicate predicates)
                   (let ((functional-arg-positions
                           (if (keywordp predicate)
                               '(2)
                               (clyc-functional-arg-positions predicate))))
                     (dolist (functional-position functional-arg-positions)
                       (dolist (possible-match-asent-1 possible-match-asents)
                         (when (equal predicate (sentence-arg0 possible-match-asent-1))
                           (dolist (possible-match-asent-2 possible-match-asents)
                             (when (and (equal predicate (sentence-arg0 possible-match-asent-2))
                                        (not (equal possible-match-asent-1 possible-match-asent-2)))
                               (let ((asent-1-func-arg (sentence-arg possible-match-asent-1 functional-position))
                                     (asent-2-func-arg (sentence-arg possible-match-asent-2 functional-position))
                                     (equivalence-found? t))
                                 (unless
                                     ;; [Clyc] was (missing-larkc 32848)
                                     (equivalence-map-equivalent? equivalence-map asent-1-func-arg asent-2-func-arg)
                                   (let ((argnum 0)
                                         (asent-1-arg possible-match-asent-1)
                                         (asent-2-arg possible-match-asent-2))
                                     (loop while (or asent-1-arg asent-2-arg)
                                           do (let ((asent-1-arg-8 (first asent-1-arg))
                                                    (asent-2-arg-9 (first asent-2-arg)))
                                                (unless (or (eql argnum 0)
                                                            (eql argnum functional-position))
                                                  (unless
                                                      ;; [Clyc] was (missing-larkc 32849)
                                                      (equivalence-map-equivalent? equivalence-map asent-1-arg-8 asent-2-arg-9)
                                                    (setf equivalence-found? nil))))
                                              (incf argnum)
                                              (setf asent-1-arg (rest asent-1-arg))
                                              (setf asent-2-arg (rest asent-2-arg))))
                                   (when equivalence-found?
                                     (setf equivalence-map
                                           ;; [Clyc] was (missing-larkc 32852)
                                           (equivalence-map-join equivalence-map asent-1-func-arg asent-2-func-arg))
                                     (setf mapping-iteration-done? nil))))))))))))
        (dolist (class-id
                  ;; [Clyc] was (missing-larkc 32846)
                  (equivalence-map-class-ids equivalence-map))
          (let ((class-list
                  ;; [Clyc] was (missing-larkc 32847)
                  (equivalence-map-class-list-by-id equivalence-map class-id)))
            (when
                ;; [Clyc] was (missing-larkc 9094)
                (cdr class-list)
              (push class-list result))))
        (dolist (other-variable (expression-gather contextualized-dnf-clause #'hl-variable-p))
          (unless
              ;; [Clyc] was (missing-larkc 32845)
              (equivalence-map-class-id-for-object equivalence-map other-variable)
            (push (list other-variable) result)))))
    result))

;; Orphan constants $sym16$CAR and $str17$_ are used in stripped function bodies above
;; (likely in compute-simplification-via-functionality-variable-map or problem-query-simplify-via-functionality)


;;; Setup

(inference-conjunctive-removal-module :removal-simplification-conjunction-duplicate-literals-via-functionality
  '(:direction :backward
    :every-predicates nil
    :applicability simplification-duplicate-literals-via-functionality-pos-lits-applicability
    :cost-expression 0
    :completeness :complete
    :exclusive t
    :expand simplification-duplicate-literals-via-functionality-expand
    :documentation "Simplification module to bind variables to forts or other variables when functional predicate can be used to prove equivalence."))

(note-funcall-helper-function 'simplification-duplicate-literals-via-functionality-pos-lits-applicability)
;; note-memoized-function for asent-pred-inter-arg-dependent-cardinalities is generated by defun-memoized
(note-memoized-function 'any-spec?-memoized)

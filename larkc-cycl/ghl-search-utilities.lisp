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

;; (defun ghl-table-p (v-object) ...) -- 1 req, 0 opt; present in original Cyc, not in LarKC

(defun ghl-goal-node? (v-search node &optional (test #'equal))
  (if (ghl-goal-fn v-search)
      (funcall (ghl-goal-fn v-search) v-search node)
      (if (listp (ghl-goal v-search))
          (member? node (ghl-goal v-search) test)
          (funcall test (ghl-goal v-search) node))))

;; (defun ghl-goal-or-marked-as-goal? (v-search node &optional test) ...) -- 2 req, 1 opt; present in original Cyc, not in LarKC
;; (defun ghl-node-satisfies-pred-arg-type? (v-search node) ...) -- 2 req, 0 opt; present in original Cyc, not in LarKC

;; [Clyc] The branch for a predicate that is no SBHL predicate was stripped
;; (3926, 3927). RECONSTRUCTED 2026-12-28 from the server's costs of
;; REMOVAL-TVA-UNIFY (tacs-sweep.sh tqm, tql; notes/planner.md): one for the
;; node itself and one for each fact that links it directly through the
;; predicate or one of its spec predicates. #$covering is transitive through
;; #$subsetOf in argument 1, and a collection with one #$genls fact costs 2;
;; (#$interArgDifferent #$genls ?X 2), through #$generalizations, costs 4
;; with three #$genlPreds facts of #$genls; #$quantitySubsumes of a
;; collection with no such fact adds 1. Before: the facts of the predicate
;; alone, so 0 for all of these.
(defparameter *clyc-subset-of-cardinality-of-individual-0?* t
  "[Clyc] 2026-12-28: #$subsetOf of a thing that is no collection counts
nothing (see the note on the cost of REMOVAL-TVA-UNIFY for #$broaderTerm).")

(defun clyc-gt-link-cardinality (pred node argnum)
  (if (and (fort-p pred) (indexed-term-p node)
           (not (and *clyc-subset-of-cardinality-of-individual-0?*
                     (eq pred #$subsetOf)
                     (fort-p node)
                     (not (collection? node)))))
      (let ((total 1))
        (dolist (spec-pred (or (ignore-errors (all-spec-preds pred)) (list pred)))
          (when (fort-p spec-pred)
            (incf total (num-gaf-arg-index node argnum spec-pred))))
        total)
      0))

(defun ghl-inverse-cardinality (pred node)
  (let ((kb-cardinality (if (sbhl-predicate-p pred)
                            (sbhl-inverse-cardinality (get-sbhl-module pred) node)
                            (clyc-gt-link-cardinality pred node 2)))
        (sksi-cardinality 0))
    (+ kb-cardinality sksi-cardinality)))

(defun ghl-predicate-cardinality (pred node)
  (let ((kb-cardinality (if (sbhl-predicate-p pred)
                            (sbhl-predicate-cardinality (get-sbhl-module pred) node)
                            (clyc-gt-link-cardinality pred node 1)))
        (sksi-cardinality 0))
    (+ kb-cardinality sksi-cardinality)))

(defun ghl-resolve-goal-found (v-search node)
  (unless (ghl-compute-justify? v-search)
    (ghl-set-result v-search node))
  (set-ghl-goal-found-p v-search t)
  (setf *graphl-finished?* t)
  nil)

;; (defun ghl-add-gt-assertion-to-result (v-search assertion) ...) -- 2 req, 0 opt; present in original Cyc, not in LarKC
;; (defun ghl-add-sbhl-assertion-to-result (v-search link-node mt tv pred sense) ...) -- 6 req, 0 opt; present in original Cyc, not in LarKC
;; (defun ghl-add-reflexivity-justification (v-search node pred) ...) -- 3 req, 0 opt; present in original Cyc, not in LarKC
;; (defun ghl-node-admitted-by-some-reflexive-gaf (v-search node) ...) -- 2 req, 0 opt; present in original Cyc, not in LarKC

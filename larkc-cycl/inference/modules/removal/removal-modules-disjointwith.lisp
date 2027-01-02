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

;;; [Clyc] LarKC did not ship this file. This module is NEW: a check of
;;; (#$disjointWith <fort> <fort>) against the SBHL, which includes
;;; sibling-disjointness, and the collections disjoint with a given one: those
;;; asserted disjoint with it or with one of its genls, in either argument
;;; place, and the sibling-disjoint ones; see ALL-DISJOINT-COLLECTIONS.

(defparameter *default-disjointwith-check-cost* *hl-module-check-cost*)

(defun removal-disjointwith-check-expand (asent &optional sense)
  (declare (ignore sense))
  ;; [Clyc] The server gives a :sibling-disjoint proof as well when the two
  ;; are sibling-disjoint, and writes the sentence in the order of terms
  ;; (supfam: #$Cat and #$Dog either way round).
  (let ((c1 (atomic-sentence-arg1 asent))
        (c2 (atomic-sentence-arg2 asent)))
    (when (disjoint-with? c1 c2)
      (let ((sentence (clyc-support-sentence-in-order :disjointwith asent)))
        ;; the :disjointwith proof first: it is the one the server keeps
        ;; where it keeps one proof for an answer (supd1)
        (removal-add-node (make-hl-support :disjointwith sentence))
        (when (ignore-errors (sdc? c1 c2))
          (removal-add-node (make-hl-support :sibling-disjoint sentence))))))
  nil)

(toplevel
  (inference-removal-module :removal-disjointwith-check
    (list :sense :pos
          :predicate #$disjointWith
          :required-pattern (list #$disjointWith :fort :fort)
          ;; [Clyc] the server gives no lookup or :tva proof beside this
          ;; one (sampsup3, a pair with an asserted fact)
          :exclusive 'removal-always-exclusive
          :supplants :all
          :cost-expression '*default-disjointwith-check-cost*
          :expand 'removal-disjointwith-check-expand
          :documentation "(#$disjointWith <fort> <fort>)"
          :example "(#$disjointWith #$Dog #$Cat)")))

;; [Clyc] The cost of enumerating. The server's own figure is not known; this
;; step function of the number of genls is fitted to where the server starts
;; a join from: 12 collections against 5 other literals (60 joins) showed
;; three groups. With up to 25 genls (#$Situation, #$Event, #$Collection) the
;; server enumerates here first; with 37 to 78 (#$Artifact, #$Animal) it does
;; so only when the other literal has well over 900 answers; with 113 or more
;; (#$Person, #$Dog, #$City) it binds from the other literal up to 2,700
;; answers at least. The figures must stay under the productivity limit.
(defparameter *default-disjointwith-unify-cost* 9000)

(defparameter *clyc-disjointwith-server-cost?* t)

(defun removal-disjointwith-unify-cost (asent &optional sense)
  (declare (ignore sense))
  (let* ((arg1 (atomic-sentence-arg1 asent))
         (col (if (fort-p arg1) arg1 (atomic-sentence-arg2 asent))))
    (if (fort-p col)
        (let ((genl-count (let ((*mt* #$EverythingPSC)
                                (*relevant-mt-function* #'relevant-mt-is-everything))
                            (length (adjoin col (all-genls col))))))
          ;; [Clyc] 2026-12-28: the server's costs, read from its tactics for
          ;; fifteen collections (tacs-sweep.sh tqt). Its REMOVAL-MAX-DISJOINTWITH
          ;; costs the number of the collection's genls, itself among them
          ;; (43 for #$BeingStill, 83 for a cell division type), and where the
          ;; collection has sibling-disjoint collections a second tactic,
          ;; REMOVAL-MAX-SIBLING-DISJOINT, costs a hundred times that. This
          ;; module does the work of both. Before, steps of 20, 100 and 3,300.
          ;; [Clyc] later the same day: the second tactic is made too
          ;; (:REMOVAL-MAX-SIBLING-DISJOINT below), so this one costs the
          ;; genls alone.
          (if *clyc-disjointwith-server-cost?*
              genl-count
              (cond ((< genl-count 6) 20)
                    ((< genl-count 30) 100)
                    ((< genl-count 100) 3300)
                    (t *default-disjointwith-unify-cost*))))
        *default-disjointwith-unify-cost*)))

;; (#$not (#$disjointWith A B)): the server says so when one is a genl of
;; the other ((#$not (#$disjointWith #$Dog #$Animal)) is true there).
(defun removal-not-disjointwith-check-expand (asent &optional sense)
  (declare (ignore sense))
  (let ((arg1 (atomic-sentence-arg1 asent))
        (arg2 (atomic-sentence-arg2 asent)))
    (when (and (collection? arg1) (collection? arg2)
               (or (genl? arg1 arg2) (genl? arg2 arg1))
               ;; [Clyc] not of #$Nothing, which is below everything and
               ;; disjoint with it
               (not (ignore-errors (disjoint-with? arg1 arg2))))
      (removal-add-node (make-hl-support :genls
                                         (if (genl? arg1 arg2)
                                             (list #$genls arg1 arg2)
                                             (list #$genls arg2 arg1))))))
  nil)

(toplevel
  (inference-removal-module :removal-not-disjointwith-check
    (list :sense :neg
          :predicate #$disjointWith
          :required-pattern (list #$disjointWith :fort :fort)
          :cost-expression '*default-disjointwith-check-cost*
          :expand 'removal-not-disjointwith-check-expand
          :documentation "(#$not (#$disjointWith <fort> <fort>)), when one is a genl of the other"
          :example "(#$not (#$disjointWith #$Dog #$Animal))")))

(defun asserted-disjoint-collections (col)
  ;; [Clyc] in the microtheory of the question: fewer assertions are seen
  ;; from a narrow one, and then other collections are the most general
  (let ((values nil))
    (dolist (genl (adjoin col (all-genls col)))
      (dolist (value (append (pred-values genl #$disjointWith 1 2)
                             (pred-values genl #$disjointWith 2 1)))
        (pushnew value values :test #'equal)))
    (nreverse values)))

;; Sibling disjointness: two instances of a #$SiblingDisjointCollectionType
;; are disjoint unless one is a genl of the other, so every other instance
;; of such a type that COL or one of its genls belongs to is disjoint with
;; COL. (#$Deer: the other animal taxa; #$Planet, a #$RoundObject: the
;; other shapes.)
(defun sibling-disjoint-collections (col)
  (let ((values nil)
        (seen-types nil))
    (dolist (genl (adjoin col (all-genls col)))
      (when (fort-p genl)
        ;; every type the genl belongs to, not only the asserted ones:
        ;; #$ElectricalResistance is a #$TotallyOrderedQuantityType through
        ;; #$DerivedMeasurableQuantityType, and the other quantity types
        ;; are its siblings there
        (dolist (type (all-isa genl))
          (when (and (fort-p type)
                     (not (member type seen-types))
                     (isa? type #$SiblingDisjointCollectionType))
            (push type seen-types)
            (dolist (sibling (all-instances type))
              (when (and (not (equal sibling genl))
                         (not (member sibling values :test #'equal))
                         (fort-p sibling)
                         ;; sibling-disjoint itself, not merely disjoint:
                         ;; #$GeometricFigure is disjoint with #$Planet through
                         ;; an assertion higher up, and the server does not
                         ;; list it here
                         (any-isa-common-sdct col sibling))
                (push sibling values)))))))
    (nreverse values)))

(defparameter *clyc-most-general-in-question-mt?* t)

(defun most-general-collections (cols)
  "COLS without those that have a proper genl among COLS."
  ;; [Clyc] 2026-12-30 (forms test postops2): the genls are those seen from
  ;; the microtheory of the question, as the asserted facts are. With every
  ;; microtheory #$Photon was dropped from what is disjoint with #$Electron
  ;; in #$SemiconductorManufacturingConceptsMt, being a kind of #$Event in a
  ;; physics microtheory not seen from there; the server lists it.
  (let ((*mt* (if *clyc-most-general-in-question-mt?* *mt* #$EverythingPSC))
        (*relevant-mt-function* (if *clyc-most-general-in-question-mt?*
                                    *relevant-mt-function*
                                    #'relevant-mt-is-everything))
        (present (make-hash-table :test #'equal)))
    (dolist (col cols)
      (setf (gethash col present) t))
    (remove-if (lambda (col)
                 (and (fort-p col)
                      (some (lambda (genl)
                              (and (not (equal genl col))
                                   (gethash genl present)
                                   ;; not a collection that is its genl's genl too
                                   (not (and (fort-p genl) (genl? genl col)))))
                            (all-genls col))))
               cols)))

;; What the server returns, found by trying the combinations against its
;; 245 answers for #$Deer, which this gives exactly: the most general of the
;; asserted ones, and the most general of the sibling-disjoint ones; a
;; collection of one kind is not dropped for having a genl of the other.
;; [Clyc] NEW 2027-01-02 (forms test djcnt). A collection that is a genl of a
;; listed sibling-disjoint collection and a spec of it too is listed with it:
;; the server gives #$SpheroidalSurface and (#$CollectionUnionFn (#$TheSet
;; #$SpheroidPatch #$Spheroid)), each asserted a genl of the other, for
;; #$PlaneFigure; only the first is an instance of the shape type.
(defun clyc-with-coextensional-collections (cols)
  (let ((result (copy-list cols)))
    (dolist (col cols)
      (when (fort-p col)
        (dolist (genl (ignore-errors (all-genls col)))
          (when (and (fort-p genl)
                     (not (equal genl col))
                     (not (member genl result :test #'equal))
                     (ignore-errors (genl? genl col)))
            (setf result (nconc result (list genl)))))))
    result))

(defun clyc-max-sibling-disjoint-collections (col)
  (clyc-with-coextensional-collections
   (most-general-collections (sibling-disjoint-collections col))))

(defun all-disjoint-collections (col)
  (remove-duplicates
   (append (most-general-collections (asserted-disjoint-collections col))
           (clyc-max-sibling-disjoint-collections col))
   :test #'equal :from-end t))

(defun removal-disjointwith-unify-expand (asent &optional sense)
  (declare (ignore sense))
  (let ((arg1 (atomic-sentence-arg1 asent))
        (arg2 (atomic-sentence-arg2 asent)))
    ;; [Clyc] a sibling-disjoint collection has a :sibling-disjoint support
    ;; (sampsup)
    (flet ((add (col argnum)
             (removal-unify-and-add asent (most-general-collections (asserted-disjoint-collections col))
                                    argnum :disjointwith)))
      (cond ((fort-p arg1) (add arg1 2))
            ((fort-p arg2) (add arg2 1)))))
  nil)

;; [Clyc] NEW 2026-12-28. The server has a second tactic for
;; (#$disjointWith <collection> ?X) where the collection has sibling-disjoint
;; collections, REMOVAL-MAX-SIBLING-DISJOINT, grossly incomplete, at a hundred
;; times the cost of the first (tacs-sweep.sh tqt, five questions). The
;; sibling-disjoint answers, which :REMOVAL-DISJOINTWITH-UNIFY gave as well
;; until now, are this module's.
(defun clyc-disjointwith-given-collection (asent)
  (let ((arg1 (atomic-sentence-arg1 asent)))
    (if (fort-p arg1) arg1 (atomic-sentence-arg2 asent))))

(defun removal-max-sibling-disjoint-required (asent &optional sense)
  (declare (ignore sense))
  (let ((col (clyc-disjointwith-given-collection asent)))
    (and (fort-p col)
         (ignore-errors (sibling-disjoint-collections col))
         t)))

(defun removal-max-sibling-disjoint-cost (asent &optional sense)
  (* 100 (removal-disjointwith-unify-cost asent sense)))

(defun removal-max-sibling-disjoint-expand (asent &optional sense)
  (declare (ignore sense))
  (let ((arg1 (atomic-sentence-arg1 asent))
        (arg2 (atomic-sentence-arg2 asent)))
    (flet ((add (col argnum)
             (removal-unify-and-add asent (clyc-max-sibling-disjoint-collections col)
                                    argnum :sibling-disjoint)))
      (cond ((fort-p arg1) (add arg1 2))
            ((fort-p arg2) (add arg2 1)))))
  nil)

(toplevel
  (inference-removal-module :removal-max-sibling-disjoint
    (list :sense :pos
          :predicate #$disjointWith
          :required-pattern (list :or
                                  (list #$disjointWith :fort :not-fully-bound)
                                  (list #$disjointWith :not-fully-bound :fort))
          :required 'removal-max-sibling-disjoint-required
          ;; (not exclusive itself: it stands beside the exclusive
          ;; :REMOVAL-DISJOINTWITH-UNIFY through *CLYC-EXCLUSIVE-COMPANIONS*)
          :cost 'removal-max-sibling-disjoint-cost
          :completeness :grossly-incomplete
          :expand 'removal-max-sibling-disjoint-expand
          :documentation "(#$disjointWith <fort> <variable>), either way round: the sibling-disjoint collections"
          :example "(#$disjointWith #$Deer ?X)")))

(toplevel
  (inference-removal-module :removal-disjointwith-unify
    (list :sense :pos
          :predicate #$disjointWith
          :required-pattern (list :or
                                  (list #$disjointWith :fort :not-fully-bound)
                                  (list #$disjointWith :not-fully-bound :fort))
          :exclusive 'removal-always-exclusive
          :supplants :all
          ;; The answers are only the most general disjoint collections, so
          ;; in a conjunction this literal should be a check, not the one
          ;; that binds: it costs more than a walk down a few genls.
          :cost 'removal-disjointwith-unify-cost
          ;; [Clyc] 2026-12-28: grossly incomplete, as the server's two
          ;; tactics for this literal are (tacs-sweep.sh tqt)
          :completeness :grossly-incomplete
          :expand 'removal-disjointwith-unify-expand
          :documentation "(#$disjointWith <fort> <variable>), either way round"
          :example "(#$disjointWith #$Deer ?X)")))

;; [Clyc] The enumeration is grossly incomplete (the most general collections
;; only), and the planner must know: joined with a literal that has 1,726 or
;; 2,725 answers the server binds from that literal and checks this one, and
;; with 11,188 it starts here. See REMOVAL-DISJOINTWITH-UNIFY-COST.
(toplevel
  (inference-preference-module :disjointwith-open-pos
    (list :sense :pos
          :predicate #$disjointWith
          :required-pattern (list :or
                                  (list #$disjointWith :not-fully-bound :anything)
                                  (list #$disjointWith :anything :not-fully-bound))
          :preference-level :grossly-dispreferred)))

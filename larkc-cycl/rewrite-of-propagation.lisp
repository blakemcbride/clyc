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

;; rewrite-of-after-adding (source target assertion) — commented, no body
;; rewrite-of-after-adding-internal (source target assertion) — commented, no body
;; propagate-rewrite-of-assertion (assertion) — commented, no body

(defparameter *enable-rewrite-of-propagation?* t
  "[Cyc] Enable assertion propagation across equal forts when this is non-nil.")

(defparameter *propagate-rewrite-of-source-term* nil)
(defparameter *propagate-rewrite-of-target-term* nil)
(defparameter *propagate-rewrite-of-assertion* nil)

;; [Clyc] The propagation was stripped (4713 and the bodiless functions listed
;; in this file). RECONSTRUCTED from its results in the OpenCyc 4.0 KB, which
;; holds 23,570 assertions deduced this way: for (#$rewriteOf A B) and a true
;; GAF about B, the same GAF about A is deduced, supported by the GAF and the
;; #$rewriteOf assertion, forward, in the microtheory a forward conclusion
;; from those two supports goes to (nearly always the GAF's own). B may be at
;; any argument place, and the GAF may itself have been deduced. No
;; #$termOfUnit, #$rewriteOf or #$comment is carried over (the KB has none),
;; nor a GAF that would relate A to itself.
;; [Clyc] 2026-12-25: nor #$quotedIsa, which is about the term and not about
;; what it denotes. Of the 8,091 deductions of the KB with a fact and a
;; #$rewriteOf assertion as their two supports none concludes #$quotedIsa
;; (3,776 conclude #$isa), and the server does not derive
;; (#$quotedIsa #$FemaleChild ...) when (#$rewriteOf #$FemaleChild
;; (#$FemaleFn #$HumanChild)) is asserted again (steps test sampcount3).
(defparameter *rewrite-of-unpropagated-predicates*
  (list #$termOfUnit #$rewriteOf #$comment #$quotedIsa))

(defun propagate-assertion-via-rewrite-of (source-term target-term assertion rewrite-of-assertion)
  (when (and (valid-assertion assertion)
             (gaf-assertion? assertion)
             (not (eq assertion rewrite-of-assertion))
             ;; [Clyc] 2026-12-28: a false fact is carried over as a true one
             ;; is: with (#$rewriteOf d g), asserting (#$not (p g)) makes
             ;; (#$not (p ?X)) answer d as well on the server (tnb3).
             (member (assertion-truth assertion) '(:true :false))
             (not (member (gaf-arg assertion 0) *rewrite-of-unpropagated-predicates*)))
    (let* ((formula (gaf-formula assertion))
           (new-formula (subst target-term source-term formula :test #'equal)))
      ;; [Clyc] 2026-12-28: a fact that comes to relate the term to itself is
      ;; carried over like any other. On the server (r g d) and
      ;; (#$rewriteOf d g) give a stored (r d d), and (r f f) with
      ;; (#$rewriteOf b f) gives (r b b) (steps test rwscen); such facts were
      ;; left out here before, on the ground that the KB has none.
      (unless (equal new-formula formula)
        (let ((supports (list assertion rewrite-of-assertion)))
          (dolist (mt (ignore-errors (compute-mts-from-supports supports)))
            (handler-case
                ;; as a forward conclusion is added: canonicalized, checked
                ;; and filed through the assertibles queue
                (let ((*forward-inference-assertibles-queue* (create-queue)))
                  ;; the variable is defined in a later file
                  (declare (special *forward-inference-assertibles-queue*))
                  (handle-forward-deduction-in-mt-as-assertible new-formula (assertion-truth assertion) mt supports)
                  (dolist (hl-assertible (do-queue-elements-queue-elements
                                          *forward-inference-assertibles-queue*))
                    (unless (tree-find-if #'invalid-assertion? (hl-assertible-argument-spec hl-assertible))
                      (hl-add-assertible hl-assertible))))
              (error (e)
                (when (symbol-value '*debug-after-addings?*) (error e)))))))))
  nil)

(defun source-rewrite-of-assertions (source-term)
  "[Clyc] The true (#$rewriteOf A SOURCE-TERM) assertions, in any microtheory."
  (let ((*mt* #$EverythingPSC)
        (*relevant-mt-function* #'relevant-mt-is-everything))
    (remove-if-not (lambda (a) (and (valid-assertion a) (eq :true (assertion-truth a))))
                   (gather-gaf-arg-index source-term 2 #$rewriteOf))))

(defun perform-rewrite-of-propagation (assertion)
  "[Cyc] Propagate ASSERTION across rewriteOf links."
  (when (and *enable-rewrite-of-propagation?*
             (valid-assertion assertion)
             (gaf-assertion? assertion))
    (let ((forts-with-rewrite-of (expression-gather (gaf-formula assertion)
                                                    #'fort-with-some-source-rewrite-of-assertions
                                                    t)))
      (dolist (source-term (remove-duplicates forts-with-rewrite-of))
        (dolist (rewrite-of-assertion (source-rewrite-of-assertions source-term))
          (propagate-assertion-via-rewrite-of source-term (gaf-arg rewrite-of-assertion 1)
                                              assertion rewrite-of-assertion)))))
  assertion)

(defun rewrite-of-after-adding (argument assertion)
  "[Cyc] The #$afterAdding of #$rewriteOf: what is known of the source term is
carried over to the target."
  (declare (ignore argument))
  (when (and *enable-rewrite-of-propagation?*
             (valid-assertion assertion)
             (gaf-assertion? assertion)
             (eq :true (assertion-truth assertion)))
    (let ((target-term (gaf-arg assertion 1))
          (source-term (gaf-arg assertion 2)))
      (when (fort-p source-term)
        (dolist (gaf (let ((*mt* #$EverythingPSC)
                           (*relevant-mt-function* #'relevant-mt-is-everything))
                       (gather-index source-term t)))
          (propagate-assertion-via-rewrite-of source-term target-term gaf assertion)))))
  nil)

(defun fort-with-some-source-rewrite-of-assertions (fort)
  (some-source-rewrite-of-assertions-somewhere? fort))

;; perform-rewrite-of-propagation-internal (source-term assertion) — commented, no body
;; propagate-assertion-via-rewrite-of (source-term target-term assertion mt) — commented, no body
;; should-propagate-rewrite-of-cnf (source-term target-term cnf) — commented, no body
;; note-should-propagate-rewrite-of-cnf () — commented, no body
;; propagate-rewrite-of-cnf (source-term target-term cnf) — commented, no body
;; propagate-rewrite-of-cnf-internal (source-term target-term cnf mt) — commented, no body
;; propagate-rewrite-of-atomic-sentence (source-term target-term atomic-sentence mt) — commented, no body
;; determine-propagate-rewrite-of-mt (assertion mt) — commented, no body

(toplevel
  (register-kb-function 'rewrite-of-after-adding))

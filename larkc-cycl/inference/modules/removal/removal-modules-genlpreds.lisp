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

(defparameter *default-genlpreds-check-cost* *hl-module-check-cost*)

;; [Clyc] The functions of these modules were stripped in LarKC.
;; RECONSTRUCTED after the #$genls modules in removal-modules-genls.lisp.
(defun removal-genlpreds-check-expand (asent &optional sense)
  (declare (ignore sense))
  (when (genl-predicate? (atomic-sentence-arg1 asent) (atomic-sentence-arg2 asent))
    (removal-add-node (make-hl-support :genlpreds asent)))
  nil)

(defun removal-all-genlpreds-cost (asent &optional sense)
  (declare (ignore sense))
  (length (all-genl-predicates (atomic-sentence-arg1 asent))))

(defun removal-all-genlpreds-iterator (spec-pred)
  (new-list-iterator (all-genl-predicates spec-pred)))

(defun removal-all-spec-preds-cost (asent &optional sense)
  (declare (ignore sense))
  ;; [Clyc] 2026-12-28: the cardinality table where it has the predicate, as
  ;; the server's costs are (nine literals of tacs-sweep.sh: 1,099 for one
  ;; with 841 spec predicates, 9 for one with 8; the table counts the inverse
  ;; ones too). The count of the spec predicates otherwise.
  (let* ((pred (atomic-sentence-arg2 asent))
         (cardinality (and (fort-p pred) (ignore-errors (spec-cardinality pred)))))
    (if (and cardinality (plusp cardinality))
        cardinality
        (length (all-spec-predicates pred)))))

(defun removal-all-spec-preds-iterator (genl-pred)
  (new-list-iterator (all-spec-predicates genl-pred)))

(defparameter *default-not-genlpreds-check-cost* 2)

;; [Clyc] RECONSTRUCTED; the body was stripped. Fitted to the server:
;; (#$not (#$genlPreds A B)) is true when B is a proper spec-pred of A
;; ((#$genlPreds #$linked #$acquaintedWith)) and not otherwise
;; ((#$genlPreds #$isa #$acquaintedWith), (#$genlPreds #$linked #$linked)).
;; [Clyc] Whether some spec-pred of UPPER is a negation predicate of LOWER or
;; below one.
(defun not-genlpreds-evidence? (upper lower)
  (let ((negations (remove-if-not #'fort-p
                                  (and (fboundp 'inherited-negation-preds)
                                       (ignore-errors (funcall 'inherited-negation-preds lower))))))
    (or (and negations
             (some (lambda (below)
                     (some (lambda (negation) (genl-predicate? below negation)) negations))
                   (ignore-errors (all-spec-predicates upper))))
        ;; or a spec-inverse of UPPER cannot hold the same way round as
        ;; LOWER: LOWER or a genl-pred of it is asymmetric and is itself an
        ;; inverse below UPPER (#$participatingProvider under the symmetric
        ;; #$affiliatedWith)
        (let ((inverses (ignore-errors (all-spec-inverses upper))))
          (and inverses
               (some (lambda (above)
                       (and (fort-p above)
                            (ignore-errors (asymmetric-binary-predicate-p above))
                            (member above inverses)))
                     (adjoin lower (ignore-errors (all-genl-predicates lower)))))))))

(defun removal-not-genlpreds-check-expand (asent &optional sense)
  (declare (ignore sense))
  (let ((spec (atomic-sentence-arg1 asent))
        (genl (atomic-sentence-arg2 asent)))
    (when (and (not (equal spec genl))
               (fort-p spec) (fort-p genl)
               (not (genl-predicate? spec genl))
               ;; [Clyc] and something below SPEC excludes GENL, as for
               ;; #$genls: of 60 sampled pairs with only the link the
               ;; server affirms 12 (answers-test.sh notgenlpreds).
               ;; GENL need not lie below SPEC: of the 264 predicates with
               ;; (#$openEntryFormatInArgs P 2) the server affirms
               ;; (#$not (#$genlPreds P #$subEvents)) for exactly those with
               ;; this evidence or a different arity (answers test sampandn).
               (ignore-errors (not-genlpreds-evidence? spec genl)))
      (removal-add-node (if (genl-predicate? genl spec)
                            (make-hl-support :genlpreds (list #$genlPreds genl spec))
                            (make-hl-support :genlpreds (make-negation asent)))))
    ;; [Clyc] or the two exclude each other: GENL is a negation predicate of
    ;; SPEC or of something above it (steps-test.sh negfam)
    (when (and (fort-p spec) (fort-p genl)
               (not (equal spec genl))
               (not (genl-predicate? spec genl))
               (fboundp 'inherited-negation-preds)
               (some (lambda (negation) (and (fort-p negation) (genl-predicate? genl negation)))
                     (ignore-errors (funcall 'inherited-negation-preds spec))))
      (removal-add-node (make-hl-support :opaque (make-negation asent)))))
  nil)

;; [Clyc] NEW: the same for #$genlInverse, which the server answers alike:
;; (#$not (#$genlInverse #$linked #$acquaintedWith)) is true there because
;; #$acquaintedWith is below #$linked, and the sentence the other way round
;; is not.
(defun removal-not-genlinverse-check-expand (asent &optional sense)
  (declare (ignore sense))
  (let ((spec (atomic-sentence-arg1 asent))
        (genl (atomic-sentence-arg2 asent)))
    (when (and (not (equal spec genl))
               ;; only a genl-pred link the other way counts: the server
               ;; denies (#$not (#$genlInverse #$responsibleFor
               ;; #$directingAgent)), where the inverse link runs back
               (genl-predicate? genl spec)
               (not (ignore-errors (genl-inverse? spec genl))))
      (removal-add-node (make-hl-support :genlpreds (list #$genlPreds genl spec)))))
  nil)

(toplevel
  (inference-removal-module :removal-not-genlinverse-check
    (list :sense :neg
          :predicate #$genlInverse
          :required-pattern (list #$genlInverse :predicate-fort :predicate-fort)
          :cost-expression '*default-not-genlpreds-check-cost*
          :expand 'removal-not-genlinverse-check-expand
          :documentation "(#$not (#$genlInverse <predicate> <predicate>)), when the second is below the first"
          :example "(#$not (#$genlInverse #$linked #$acquaintedWith))")))

(toplevel
  (inference-removal-module :removal-genlpreds-check
    (list :sense :pos
          :predicate #$genlPreds
          :required-pattern (list #$genlPreds :predicate-fort :predicate-fort)
          :cost-expression '*default-genlpreds-check-cost*
          :expand 'removal-genlpreds-check-expand)))

(toplevel
  (inference-removal-module :removal-all-genlpreds
    (list :sense :pos
          :predicate #$genlPreds
          :required-pattern (list #$genlPreds :predicate-fort :variable)
          :cost 'removal-all-genlpreds-cost
          :input-extract-pattern (list :template
                                       (list #$genlPreds (list :bind 'spec-pred) :anything)
                                       (list :value 'spec-pred))
          :output-generate-pattern (list :call 'removal-all-genlpreds-iterator :input)
          :output-construct-pattern (list #$genlPreds (list :value 'spec-pred) :input)
          :support-module :genlpreds
          :support-strength :default
          :documentation "(#$genlPreds <predicate-fort> <variable>)"
          :example "(#$genlPreds #$performedBy ?WHAT)")))

(toplevel
  (inference-removal-module :removal-all-spec-preds
    (list :sense :pos
          :predicate #$genlPreds
          :required-pattern (list #$genlPreds :variable :predicate-fort)
          :cost 'removal-all-spec-preds-cost
          :input-extract-pattern (list :template
                                       (list #$genlPreds :anything (list :bind 'genl-pred))
                                       (list :value 'genl-pred))
          :output-generate-pattern (list :call 'removal-all-spec-preds-iterator :input)
          :output-construct-pattern (list #$genlPreds :input (list :value 'genl-pred))
          :support-module :genlpreds
          :support-strength :default
          :documentation "(#$genlPreds <variable> <predicate-fort>"
          :example "(#$genlPreds ?WHAT #$performedBy)")))

(toplevel
  (inference-removal-module :removal-not-genlpreds-check
    (list :sense :neg
          :predicate #$genlPreds
          :required-pattern (list #$genlPreds :predicate-fort :predicate-fort)
          :cost-expression '*default-not-genlpreds-check-cost*
          :expand 'removal-not-genlpreds-check-expand)))

(toplevel
  (register-solely-specific-removal-module-predicate #$genlPreds))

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

;;; [Clyc] LarKC did not ship this file. These modules are NEW, written after
;;; the #$genls modules in removal-modules-genls.lisp: #$genlMt is answered from
;;; the SBHL graph, so answers include the transitive closure.

(defparameter *default-genlmt-check-cost* *hl-module-check-cost*)

(defun all-spec-mts (mt &optional (mt-mt *mt-mt*) tv)
  "[Cyc] Returns all specs of microtheory MT (descending transitive closure)."
  ;; [Clyc] 2026-12-29 (apifort): NIL for a term that is no microtheory, as
  ;; the server answers; the search gave back the term itself.
  (when (or (not (fort-p mt)) (ignore-errors (mt? mt)))
    (sbhl-all-backward-true-nodes (get-sbhl-module #$genlMt) mt mt-mt tv)))

(defun removal-genlmt-check-expand (asent &optional sense)
  (declare (ignore sense))
  ;; [Clyc] only of microtheories: (#$genlMt #$Dog #$Dog) is not true on the
  ;; server, and (#$genlMt #$Dog ?X) has no answer
  (when (and (mt? (atomic-sentence-arg1 asent))
             (mt? (atomic-sentence-arg2 asent))
             (genl-mt? (atomic-sentence-arg1 asent) (atomic-sentence-arg2 asent)))
    (removal-add-node (make-hl-support :genlmt asent)))
  nil)

;; [Clyc] The costs are the cardinality estimates the KB keeps, not the
;; actual counts: the estimate for the specs of #$BaseKB is 24,812 (there are
;; 8,644), which is over the removal cost cutoff, and the server answers
;; (#$genlMt ?X #$BaseKB) with nothing. The actual count is used for a
;; microtheory that has no estimate.
(defun removal-all-genlmts-cost (asent &optional sense)
  (declare (ignore sense))
  (let* ((mt (atomic-sentence-arg1 asent))
         (estimate (or (ignore-errors (genl-cardinality mt)) 0)))
    (if (plusp estimate)
        estimate
        (length (all-genl-mts mt)))))

(defun removal-all-genlmts-iterator (spec-mt)
  (new-list-iterator (and (mt? spec-mt) (all-genl-mts spec-mt))))

(defun removal-all-spec-mts-cost (asent &optional sense)
  (declare (ignore sense))
  (let* ((mt (atomic-sentence-arg2 asent))
         (estimate (or (ignore-errors (spec-cardinality mt)) 0)))
    (if (plusp estimate)
        estimate
        (length (all-spec-mts mt)))))

(defun removal-all-spec-mts-iterator (genl-mt)
  (new-list-iterator (and (mt? genl-mt) (all-spec-mts genl-mt))))

(toplevel
  (inference-removal-module :removal-genlmt-check
    (list :sense :pos
          :predicate #$genlMt
          :required-pattern (list #$genlMt :fort :fort)
          :cost-expression '*default-genlmt-check-cost*
          :expand 'removal-genlmt-check-expand
          :documentation "(#$genlMt <fort> <fort>)"
          :example "(#$genlMt #$UniverseDataMt #$BaseKB)")))

(toplevel
  (inference-removal-module :removal-all-genlmts
    (list :sense :pos
          :predicate #$genlMt
          :required-pattern (list #$genlMt :fort :variable)
          :cost 'removal-all-genlmts-cost
          :input-extract-pattern (list :template
                                       (list #$genlMt (list :bind 'spec-mt) :anything)
                                       (list :value 'spec-mt))
          :output-generate-pattern (list :call 'removal-all-genlmts-iterator :input)
          :output-construct-pattern (list #$genlMt (list :value 'spec-mt) :input)
          :support-module :genlmt
          :support-strength :default
          :documentation "(#$genlMt <fort> <variable>)"
          :example "(#$genlMt #$UniverseDataMt ?WHAT)")))

(toplevel
  (inference-removal-module :removal-all-spec-mts
    (list :sense :pos
          :predicate #$genlMt
          :required-pattern (list #$genlMt :variable :fort)
          :cost 'removal-all-spec-mts-cost
          :input-extract-pattern (list :template
                                       (list #$genlMt :anything (list :bind 'genl-mt))
                                       (list :value 'genl-mt))
          :output-generate-pattern (list :call 'removal-all-spec-mts-iterator :input)
          :output-construct-pattern (list #$genlMt :input (list :value 'genl-mt))
          :support-module :genlmt
          :support-strength :default
          :documentation "(#$genlMt <variable> <fort>)"
          :example "(#$genlMt ?WHAT #$BaseKB)")))

(toplevel
  (register-solely-specific-removal-module-predicate #$genlMt))

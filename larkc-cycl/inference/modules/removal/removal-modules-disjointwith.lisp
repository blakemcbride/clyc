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
;;; place. That is what the server gives; it does not go on down to the specs
;;; of each, nor add sibling-disjoint collections.

(defparameter *default-disjointwith-check-cost* *hl-module-check-cost*)

(defun removal-disjointwith-check-expand (asent &optional sense)
  (declare (ignore sense))
  (when (disjoint-with? (atomic-sentence-arg1 asent) (atomic-sentence-arg2 asent))
    (removal-add-node (make-hl-support :disjointwith asent)))
  nil)

(toplevel
  (inference-removal-module :removal-disjointwith-check
    (list :sense :pos
          :predicate #$disjointWith
          :required-pattern (list #$disjointWith :fort :fort)
          :cost-expression '*default-disjointwith-check-cost*
          :expand 'removal-disjointwith-check-expand
          :documentation "(#$disjointWith <fort> <fort>)"
          :example "(#$disjointWith #$Dog #$Cat)")))

(defun asserted-disjoint-collections (col)
  (let ((values nil)
        (*mt* #$EverythingPSC)
        (*relevant-mt-function* #'relevant-mt-is-everything))
    (dolist (genl (adjoin col (all-genls col)))
      (dolist (value (append (pred-values genl #$disjointWith 1 2)
                             (pred-values genl #$disjointWith 2 1)))
        (pushnew value values :test #'equal)))
    (nreverse values)))

(defun removal-disjointwith-unify-expand (asent &optional sense)
  (declare (ignore sense))
  (let ((arg1 (atomic-sentence-arg1 asent))
        (arg2 (atomic-sentence-arg2 asent)))
    (cond ((fort-p arg1)
           (removal-unify-and-add asent (asserted-disjoint-collections arg1) 2 :disjointwith))
          ((fort-p arg2)
           (removal-unify-and-add asent (asserted-disjoint-collections arg2) 1 :disjointwith))))
  nil)

(toplevel
  (inference-removal-module :removal-disjointwith-unify
    (list :sense :pos
          :predicate #$disjointWith
          :required-pattern (list :or
                                  (list #$disjointWith :fort :not-fully-bound)
                                  (list #$disjointWith :not-fully-bound :fort))
          :exclusive 'removal-always-exclusive
          :supplants :all
          :cost-expression '*clyc-core-module-cost*
          :expand 'removal-disjointwith-unify-expand
          :documentation "(#$disjointWith <fort> <variable>), either way round"
          :example "(#$disjointWith #$Deer ?X)")))

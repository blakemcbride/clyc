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

;;; [Clyc] Predicates that the port names in (satisfies ...) type declarations
;;; but whose bodies LarKC stripped. A type declaration calls its predicate, so
;;; each needs a definition. Where the meaning is plain it is written out;
;;; otherwise the predicate accepts everything, which turns the check off.

(defun truth-p (object)
  (and (member object '(:true :false :unknown)) t))

(defun valid-hash-test-p (object)
  (and (member object (list 'eq 'eql 'equal 'equalp #'eq #'eql #'equal #'equalp)) t))

(macrolet ((def-unchecked (&rest names)
             `(progn ,@(loop for name in names
                             collect `(defun ,name (object)
                                        (declare (ignore object))
                                        t)))))
  (def-unchecked argument-p
                 asserted-argument-spec-p
                 assert-properties-p
                 cyc-test-kb-p
                 deduction-spec-p
                 explanatory-subquery-spec-p
                 inference-status-p
                 new-constant-name-spec-p
                 problem-link-type-p
                 problem-link-with-single-supporting-problem-p
                 strategy-type-property-p
                 test-case-name-p
                 variable-map-p
                 wff-mode-p
                 wff-property-p
                 wff-violation-p))

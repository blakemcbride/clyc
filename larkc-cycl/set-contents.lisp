#|
  Copyright (c) 2019 White Flame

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



;; This seems to treat single values, lists, and hashtables as sets, transitioning between them as they grow & shrink
;; Has to do introspection and branching off returned keywords and stuff, probably faster just to hashtable it
;; Besides, this introspection is pretty dangerous if you're using lists as data elements
;; The modern rule of thumb is that at 10 or so elements, hash tables become cheaper.  This one keeps lists up to 128 elements, which is nuts.  If that's a common size range for this datastructure, then we're better off just sticking with hashtables.
;; Plus it's much faster to use the baked-in hashtable tests than manually funcalling test in lists and such

;; TODO - mark all functions as deprecated

;; TODO - if we're solely going to use hashtables, then wait on defining this and see where it's used
;; (defun set-contents-p (object)
;;   "[Cyc] Return T iff OBJECT can be interpreted as the contents of a set."
;;   ;; Degenerate, there's no wrapper
;;   (declare (ignore object))
;;   t)

(defun new-set-contents (&optional (size 0) (test #'eql))
  "[Cyc] Allocate a new set-contents. Assume that SIZE elements will likely be immediately added, with TEST as the assumed equality test."
  (make-hash-table :test test :size size))

;;; [Clyc] In Cyc an empty set-contents is NIL and a small one is a list; only a
;;; large one is a hash table. The port made new ones hash tables but did not
;;; allow for the other two, which still arrive: a struct slot that was never
;;; filled is NIL, and a KB dump can hold lists. So every function here takes
;;; NIL, a list or a hash table. Adding to NIL or a list makes a hash table,
;;; and callers store the returned value, as they already did. A set of one
;;; element can also be that element itself (the KB HL support index in the
;;; OpenCyc dump has such leaves), so any other atom is read as a singleton.

(defun set-contents-as-list (set-contents)
  (cond ((hash-table-p set-contents) (hash-table-keys set-contents))
        ((listp set-contents) set-contents)
        (t (list set-contents))))

(defun set-contents-as-table (set-contents &optional test)
  (cond ((hash-table-p set-contents) set-contents)
        (t (let ((table (make-hash-table :test (or test #'eql))))
             (dolist (element (set-contents-as-list set-contents))
               (setf (gethash element table) t))
             table))))

(defun copy-set-contents (set-contents)
  "[Cyc] Return a new copy of SET-CONTENTS. TEST is the assumed equality test."
  (if (hash-table-p set-contents)
      (let ((new-ht (make-hash-table :test (hash-table-test set-contents)
                                     :size (hash-table-size set-contents))))
        (maphash (lambda (key value)
                   (setf (gethash key new-ht) value))
                 set-contents)
        new-ht)
      (copy-list (set-contents-as-list set-contents))))

(defun set-contents-size (set-contents)
  "[Cyc] Return the number of items currently entered in SET."
  (if (hash-table-p set-contents)
      (hash-table-count set-contents)
      (length (set-contents-as-list set-contents))))

(defun set-contents-empty? (set-contents)
  "[Cyc] non-nil iff SET-CONTENTS is empty, NIL otherwise"
  (zerop (set-contents-size set-contents)))

(defun set-contents-singleton? (set-contents)
  "[Cyc] non-NIL iff SET-CONTENTS has exactly one element"
  (= 1 (set-contents-size set-contents)))

(defun set-contents-member? (element set-contents &optional test)
  "[Cyc] T iff ELEMENT is in SET-CONTENTS. TEST is the assumed equality test."
  (if (hash-table-p set-contents)
      (gethash element set-contents)
      (and (member element (set-contents-as-list set-contents) :test (or test #'eql)) t)))

(defun set-contents-add (element set-contents &optional test)
  "[Cyc] Add this ELEMENT into the SET-CONTENTS. TEST is the assumed equality test."
  (let ((table (set-contents-as-table set-contents test)))
    (setf (gethash element table) t)
    table))

(defun set-contents-delete (element set-contents &optional test)
  "[Cyc] If ELEMENT is present in SET-CONTENTS, then take it out of SET-CONTENTS. TEST is the assumed equality test."
  (cond ((hash-table-p set-contents)
         (remhash element set-contents)
         set-contents)
        (t (remove element (set-contents-as-list set-contents) :test (or test #'eql)))))

(defun clear-set-contents (set-contents)
  "[Cyc] Reset SET-CONTENTS to the status of being just allocated."
  (when (hash-table-p set-contents)
    (clrhash set-contents)))

(defun new-set-contents-iterator (set-contents)
  "[Cyc] Returns an iterator for the elements of SET-CONTENTS."
  (new-list-iterator (set-contents-element-list set-contents)))

(defvar *cfasl-set-input-last-first?* nil
  "[Clyc] T while a term's index is read from the dump: the elements of a
set then go in last one first.")

(defun cfasl-input-set-contents (stream set-contents size)
  ;; [Clyc] 2026-12-30 (forms tests fpv2, apipair): in a term's index the
  ;; elements go in last one first. An index leaf is visited newest element
  ;; first, so this makes a leaf read from the dump come out in the order
  ;; the dump has it, which is the order the server visits it in
  ;; (`fpred-value` of #$spouse and #$genlPreds gave the first fact of the
  ;; leaf where the server gives the last; nine of seventeen such questions
  ;; differed). Only there: the sets of the SBHL graphs were right as they
  ;; were (api6 lines 4 and 9, the first instances of #$GasGiant).
  (if *cfasl-set-input-last-first?*
      (let ((elements nil))
        (dotimes (i size)
          (push (cfasl-input stream) elements))
        (dolist (element elements)
          (setf set-contents (set-contents-add element set-contents))))
      (dotimes (i size)
        (setf set-contents (set-contents-add (cfasl-input stream) set-contents))))
  set-contents)

(defun set-contents-element-list (set-contents)
  "[Cyc] return a list of the elements of SET-CONTENTS."
  (if (hash-table-p set-contents)
      (hash-table-keys set-contents)
      (copy-list (set-contents-as-list set-contents))))

(defun set-contents-rebuild (set-contents)
  "[Cyc] Rehashes SET-CONTENTS if it's a keyhash style"
  ;; No, trust the implementation.
  set-contents)


;; [Clyc] The DO-SET-CONTENTS iteration protocol. Its expansions are still
;; written out in several inference files, but its functions had no definition.
;; A set-contents is a hash table of element -> T (or, defensively, a list), and
;; the iteration state is the list of elements still to visit.
(defun do-set-contents-basis-object (set-contents)
  (set-contents-as-list set-contents))

(defun do-set-contents-initial-state (basis-object set-contents)
  (declare (ignore set-contents))
  basis-object)

(defun do-set-contents-done? (basis-object state)
  (declare (ignore basis-object))
  (null state))

(defun do-set-contents-next (basis-object state)
  (declare (ignore basis-object))
  (car state))

(defun do-set-contents-element-valid? (state element)
  (declare (ignore state element))
  t)

(defun do-set-contents-update-state (state)
  (cdr state))

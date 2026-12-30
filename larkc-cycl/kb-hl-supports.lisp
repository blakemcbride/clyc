#|
  Copyright (c) 2019-2020 White Flame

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

;; TODO - Ugh, this file is quite important, but came with nearly zero comments.

;; kb-hl-support = simple id
;; hl-support
;; hl-support-content

(defun* find-kb-hl-support (hl-support) (:inline t)
  (or (find-kb-hl-support-during-creation hl-support)
      (lookup-kb-hl-support hl-support)))

(defun* find-kb-hl-support-by-id (id) (:inline t)
  (lookup-kb-hl-support-by-id id))

(defun* find-kb-hl-supports-mentioning-term (term) (:inline t)
  (lookup-kb-hl-supports-mentioning-term term))

(defun* kb-hl-support-count () (:inline t)
  (if *kb-hl-supports-from-ids*
      (id-index-count *kb-hl-supports-from-ids*)
      0))

(defun* kb-hl-support-id (kb-hl-support) (:inline t)
  (kb-hl-support-get-id kb-hl-support))

(defun* do-kb-hl-support-dependents-helper (kb-hl-support) (:inline t)
  (kb-hl-support-content-get-dependents (kb-hl-support-content kb-hl-support)))

(defun kb-hl-support-hl-support (kb-hl-support)
  (let* ((content (kb-hl-support-content kb-hl-support))
         (argument (kb-hl-support-content-get-argument content)))
    (cond
      ((deduction-p argument) (deduction-assertion argument))
      ((hl-support-p argument) argument))))

(defun kb-hl-support-sentence (kb-hl-support)
  (let ((hl-support (kb-hl-support-hl-support kb-hl-support)))
    (when (hl-support-p hl-support)
      (hl-support-sentence hl-support))))

(defun kb-hl-support-tv (kb-hl-support)
  (let ((hl-support (kb-hl-support-hl-support kb-hl-support)))
    (when (hl-support-p hl-support)
      (hl-support-tv hl-support))))

(defun* find-or-possibly-create-kb-hl-support (hl-support) (:inline t)
  (or (find-kb-hl-support hl-support)
      (possibly-create-kb-hl-support hl-support)))

(defun possibly-create-kb-hl-support (hl-support)
  (let ((justification (hl-justify-for-kb-hl-support hl-support))
        (kb-hl-support nil))
    (when (non-empty-hl-justification-p justification)
      (setf kb-hl-support (create-kb-hl-support hl-support justification)))
    kb-hl-support))

(defstruct (kb-hl-support (:conc-name "KB-HLS-"))
  id)

(defmethod sxhash ((object kb-hl-support))
  (or (kb-hls-id object)
      787))

(defun new-kb-hl-support (id)
  (make-kb-hl-support :id id))

(defun free-kb-hl-support (kb-hl-support)
  (setf (kb-hls-id kb-hl-support) nil))

(defstruct (kb-hl-support-content (:conc-name "KB-HLSC-"))
  argument
  dependents)

(defun new-kb-hl-support-content ()
  (make-kb-hl-support-content))

(defun free-kb-hl-support-content (kb-hl-support-content)
  (setf (kb-hlsc-argument kb-hl-support-content) nil)
  (setf (kb-hlsc-dependents kb-hl-support-content) nil))

;; TODO - spurious accessors?
(defun* kb-hl-support-content-get-argument (kb-hl-support-content) (:inline t)
  (kb-hlsc-argument kb-hl-support-content))

(defun* kb-hl-support-content-get-dependents (kb-hl-support-content) (:inline t)
  (kb-hlsc-dependents kb-hl-support-content))

(defun* kb-hl-support-content-set-argument (kb-hl-support-content deduction) (:inline t)
  (setf (kb-hlsc-argument kb-hl-support-content) deduction))

(defun* kb-hl-support-content-set-dependents (kb-hl-support-content dependents) (:inline t)
  (setf (kb-hlsc-dependents kb-hl-support-content) dependents))

(defun make-kb-hl-support-shell (id)
  (let ((kb-hl-support (new-kb-hl-support id)))
    (register-kb-hl-support-id id kb-hl-support)
    kb-hl-support))

(defun* kb-hl-support-content (kb-hl-support) (:inline t)
  (lookup-kb-hl-support-content (kb-hl-support-get-id kb-hl-support)))

(defun kb-hl-support-add-dependent (kb-hl-support deduction)
  (let* ((content (kb-hl-support-content kb-hl-support))
         (old-dependents (kb-hl-support-content-get-dependents content))
         (new-dependents (set-contents-add deduction old-dependents)))
    (kb-hl-support-content-set-dependents content new-dependents)
    (mark-kb-hl-support-content-as-muted (kb-hl-support-id kb-hl-support))))

(defun kb-hl-support-remove-dependent (kb-hl-support deduction)
  (let* ((content (kb-hl-support-content kb-hl-support))
         (old-dependents (kb-hl-support-content-get-dependents content))
         (new-dependents (set-contents-delete deduction old-dependents)))
    (kb-hl-support-content-set-dependents content new-dependents)
    (mark-kb-hl-support-content-as-muted (kb-hl-support-id kb-hl-support))))

(defun remove-kb-hl-support (kb-hl-support)
  (let* ((content (kb-hl-support-content kb-hl-support))
         (argument (kb-hl-support-content-get-argument content)))
    (when (valid-deduction? argument)
      (remove-deduction argument))
    (free-kb-hl-support kb-hl-support)
    (free-kb-hl-support-content content)))

(defun* hl-justify-for-kb-hl-support (hl-support) (:inline t)
  (remove hl-support (hl-support-justify hl-support) :test #'equal))

(defun valid-kb-hl-support? (object &optional robust?)
  (and (valid-kb-hl-support-handle? object)
       (or (not robust?)
           (missing-larkc 11080))))

(defun valid-kb-hl-support-handle? (object)
  (and (kb-hl-support-p object)
       (kb-hl-support-handle-valid? object)))

(defun* kb-hl-support-handle-valid? (kb-hl-support) (:inline t)
  ;; TODO - assuming the not-integerp is just integer or nil
  (kb-hl-support-get-id kb-hl-support))

(defun tms-remove-kb-hl-supports-mentioning-term (term)
  (let ((removed-count 0))
    (dolist (kb-hl-support (find-kb-hl-supports-mentioning-term term))
      (when (valid-support? kb-hl-support)
        (tms-remove-kb-hl-support kb-hl-support))
      (incf removed-count))
    removed-count))

(defun setup-kb-hl-support-tables (size exact?)
  (setup-kb-hl-support-id-tables size exact?)
  (setup-kb-hl-support-index-table))

(defun finalize-kb-hl-supports (&optional max-kb-hl-support-id)
  (set-next-kb-hl-support-id max-kb-hl-support-id)
  (unless max-kb-hl-support-id
    (missing-larkc 11056)))

(defglobal *kb-hl-supports-from-ids* nil)

(defun* do-kb-hl-supports-table () (:inline t)
  *kb-hl-supports-from-ids*)

(defun setup-kb-hl-support-id-tables (size exact?)
  (unless *kb-hl-supports-from-ids*
    (setf *kb-hl-supports-from-ids* (new-id-index size 0)))
  (setup-kb-hl-support-content-table size exact?))

(defun* lookup-kb-hl-support-by-id (id) (:inline t)
  (id-index-lookup *kb-hl-supports-from-ids* id))

(defun* next-kb-hl-support-id () (:inline t)
  (id-index-next-id *kb-hl-supports-from-ids*))

(defun* register-kb-hl-support-id (id kb-hl-support) (:inline t)
  (id-index-enter *kb-hl-supports-from-ids* id kb-hl-support))

(defun* deregister-kb-hl-support-id (id) (:inline t)
  (id-index-remove *kb-hl-supports-from-ids* id))

(defun set-next-kb-hl-support-id (&optional max-kb-hl-support-id)
  (let ((max -1))
    (if max-kb-hl-support-id
        (setf max max-kb-hl-support-id)
        (do-id-index (id kb-hl-support (do-kb-hl-supports-table)
                         :progress-message "Determining maximum KB HL support")
          (setf max (max max (kb-hl-support-id kb-hl-support)))))
    (let ((next-id (1+ max)))
      (set-id-index-next-id *kb-hl-supports-from-ids* next-id)
      next-id)))

(defun increment-next-kb-hl-support-id ()
  (let ((id (next-kb-hl-support-id)))
    (set-id-index-next-id *kb-hl-supports-from-ids* (1+ id))))

(defun clear-kb-hl-support-id-tables ()
  (clear-id-index *kb-hl-supports-from-ids*)
  (clear-kb-hl-support-content-table))

(defglobal *kb-hl-support-index* nil)
(deflexical *kb-hl-support-index-lock* (bt:make-recursive-lock "KB HL support indexing lock"))
(deflexical *kb-hl-support-index-unindexed-terms* (list #$isa
                                                        #$DefaultSemanticsForStringFn
                                                        #$evaluate
                                                        #$genlInverse
                                                        #$genlPreds
                                                        #$genls
                                                        #$ist
                                                        #$ist-Asserted
                                                        #$SubLStringConcatenationFn
                                                        #$TheList
                                                        #$TheSet))

(defun* kb-hl-support-index-unindexed-term? (term) (:inline t)
  (member term *kb-hl-support-index-unindexed-terms* :test #'equal))

(defun kb-hl-support-index-indexed-term-p (term)
  (and (indexed-term-p term)
       (not (kb-hl-support-index-unindexed-term? term))))

(defun kb-hl-support-index-indexed-terms (sentence)
  (let ((terms (expression-gather sentence #'indexed-term-p nil #'equal)))
    ;; TODO - weird logic between these 2 list searches; is it right?
    (if (find-if-not #'kb-hl-support-index-unindexed-term? terms)
        (remove-if #'kb-hl-support-index-unindexed-term? terms)
        terms)))

(defun setup-kb-hl-support-index-table ()
  (unless *kb-hl-support-index*
    (setf *kb-hl-support-index* (make-hash-table :test #'eq))
    t))

(defun lookup-kb-hl-support (hl-support)
  (let ((support-sets nil))
    (destructuring-bind (module sentence mt tv) hl-support
      (bt:with-recursive-lock-held (*kb-hl-support-index-lock*)
        (when-let* ((mt-index (gethash module *kb-hl-support-index*))
                    (tv-index (gethash mt mt-index))
                    (term-index (gethash tv tv-index)))
          (let ((indexed-terms (kb-hl-support-index-indexed-terms sentence))
                (done? nil))
            (csome (term indexed-terms done?)
              (let ((support-set (gethash term term-index)))
                (cond
                  ((or (null support-set) ; [Clyc] no set means no supports
                       (set-contents-empty? support-set))
                   (setf support-sets nil)
                   (setf done? t))

                  ((set-contents-singleton? support-set)
                   (setf support-sets (list support-set))
                   (setf done? t))

                  (t (push support-set support-sets)))))))
        (when support-sets
          ;; [Clyc] The sets can be in any of the set-contents forms, so the
          ;; intersection is taken over their element lists.
          (let ((candidate-kb-hl-supports
                  (reduce (lambda (a b) (intersection a b :test #'eq))
                          (mapcar #'set-contents-element-list support-sets)))
                (kb-hl-support nil))
            (do-set (candidate-kb-hl-support candidate-kb-hl-supports kb-hl-support)
              (let ((candidate-sentence (kb-hl-support-sentence candidate-kb-hl-support)))
                (when (equal candidate-sentence sentence)
                  (setf kb-hl-support candidate-kb-hl-support))))
            kb-hl-support))))))

(defun lookup-kb-hl-supports-mentioning-term (term)
  (let ((sentence-kb-hl-supports (lookup-kb-hl-supports-mentioning-term-in-sentence term))
        (mt-kb-hl-supports (lookup-kb-hl-supports-mentioning-term-in-mt term)))
    ;; [Clyc] both are lists now (see the two functions below)
    (union sentence-kb-hl-supports mt-kb-hl-supports :test #'eq)))

(defun lookup-kb-hl-supports-mentioning-term-in-sentence (term)
  (if (kb-hl-support-index-indexed-term-p term)
      (lookup-kb-hl-supports-mentioning-indexed-term-in-sentence term)
      (missing-larkc 11055)))

(defun lookup-kb-hl-supports-mentioning-indexed-term-in-sentence (term)
  (let ((support-sets nil))
    (bt:with-recursive-lock-held (*kb-hl-support-index-lock*)
      (dohash (key mt-index *kb-hl-support-index*)
        (dohash (key tv-index mt-index)
          (dohash (key term-index tv-index)
            ;; [Clyc] 2026-12-29 (killcount-test.sh killsweep2): the set is a
            ;; set-contents, which for one element is the element itself.
            ;; It was taken for a hash table, so killing a term that one
            ;; stored support mentions ended in a type error after the
            ;; term's assertions were gone, and the constant stayed.
            (when-let ((support-set (gethash term term-index)))
              (unless (set-contents-empty? support-set)
                (push (set-contents-element-list support-set) support-sets)))))))
    (remove-duplicates (apply #'append support-sets) :test #'eq)))

(defun lookup-kb-hl-supports-mentioning-term-in-mt (term)
  (let ((support-sets nil))
    (bt:with-recursive-lock-held (*kb-hl-support-index-lock*)
      (dohash (key mt-index *kb-hl-support-index*)
        (dohash (mt tv-index mt-index)
          (when (simple-tree-find-via-equal? term mt)
            (dohash (key term-index tv-index)
              (dohash (key support-set term-index)
                (push (set-contents-element-list support-set) support-sets)))))))
    (remove-duplicates (apply #'append support-sets) :test #'eq)))

(defun index-kb-hl-support (kb-hl-support hl-support)
  (destructuring-bind (module sentence mt tv) hl-support
    (bt:with-recursive-lock-held (*kb-hl-support-index-lock*)
      ;; TODO - original did dictionary-p in the UNLESS forms, I'm assuming it's dictionary-p or nil which will be faster
      (let ((mt-index (gethash module *kb-hl-support-index*)))
        (unless mt-index
          (setf mt-index (make-hash-table :test #'equal))
          (setf (gethash module *kb-hl-support-index*) mt-index))
        (let ((tv-index (gethash mt mt-index)))
          (unless tv-index
            (setf tv-index (make-hash-table :test #'eq))
            (setf (gethash mt mt-index) tv-index))
          (let ((term-index (gethash tv tv-index)))
            (unless term-index
              (setf term-index (make-hash-table :test #'equal))
              (setf (gethash tv tv-index) term-index))
            (let ((indexed-terms (kb-hl-support-index-indexed-terms sentence)))
              (dolist (term indexed-terms)
                ;; TODO - this probably can be optimized because the hashtable is edited in place and doesn't need to be setf'd back like alists do.
                ;; [Clyc] A term with no supports yet has no set; SET-ADD needs one.
                (setf (gethash term term-index)
                      (set-contents-add kb-hl-support (gethash term term-index) #'eq))))))))))

(defun unindex-kb-hl-support (kb-hl-support &optional robust?)
  (if robust?
      (missing-larkc 11077)
      (let ((hl-support (kb-hl-support-hl-support kb-hl-support)))
        (if (hl-support-p hl-support)
            (unindex-kb-hl-support-with-hl-support kb-hl-support hl-support)
            ;; [Clyc] was (missing-larkc 11078)
            (unindex-kb-hl-support-without-hl-support kb-hl-support)))))

;; [Clyc] RECONSTRUCTED 2026-12-29 (the name is among the functions without a
;; body; killcount-test.sh killsweep2). A stored support whose justifying
;; deduction has gone already no longer says what it supports, so it cannot be
;; found in the index by its sentence: the whole index is gone through. This
;; happens when a term is killed that such a support mentions, after the
;; term's assertions have been removed; the kill ended in an error there and
;; the constant stayed.
(defun unindex-kb-hl-support-without-hl-support (kb-hl-support)
  (bt:with-recursive-lock-held (*kb-hl-support-index-lock*)
    (let ((empty-modules nil))
      (maphash
       (lambda (module mt-index)
         (let ((empty-mts nil))
           (maphash
            (lambda (mt tv-index)
              (let ((empty-tvs nil))
                (maphash
                 (lambda (tv term-index)
                   (let ((changes nil))
                     (maphash (lambda (term support-set)
                                (when (member kb-hl-support (set-contents-element-list support-set)
                                              :test #'eq)
                                  (push term changes)))
                              term-index)
                     (dolist (term changes)
                       (let ((supports (set-contents-delete kb-hl-support (gethash term term-index) #'eq)))
                         (if (set-contents-empty? supports)
                             (remhash term term-index)
                             (setf (gethash term term-index) supports))))
                     (when (hash-table-empty-p term-index)
                       (push tv empty-tvs))))
                 tv-index)
                (dolist (tv empty-tvs) (remhash tv tv-index))
                (when (hash-table-empty-p tv-index)
                  (push mt empty-mts))))
            mt-index)
           (dolist (mt empty-mts) (remhash mt mt-index))
           (when (hash-table-empty-p mt-index)
             (push module empty-modules))))
       *kb-hl-support-index*)
      (dolist (module empty-modules) (remhash module *kb-hl-support-index*))))
  nil)

(defun unindex-kb-hl-support-with-hl-support (kb-hl-support hl-support)
  (destructuring-bind (module sentence mt tv) hl-support
    (bt:with-recursive-lock-held (*kb-hl-support-index-lock*)
      ;; TODO - assuming the java dictionary-p is testing for non-nil
      (when-let* ((mt-index (gethash module *kb-hl-support-index*))
                  (tv-index (gethash mt mt-index))
                  (term-index (gethash tv tv-index))
                  (indexed-terms (kb-hl-support-index-indexed-terms sentence)))
        (dolist (term indexed-terms)
          (let ((supports (set-contents-delete kb-hl-support (gethash term term-index) #'eq)))
            (setf (gethash term term-index) supports)
            ;; TODO - the ordering of this cleanup seems to be necessarily trickle-up, while the original did the testing unconditionally.
            (when (set-contents-empty? supports)
              (remhash term term-index)
              (when (hash-table-empty-p term-index)
                (remhash tv tv-index)
                (when (hash-table-empty-p tv-index)
                  (remhash mt mt-index)
                  (when (hash-table-empty-p mt-index)
                    (remhash module *kb-hl-support-index*)))))))))))

(defun* clear-kb-hl-support-index () (:inline t)
  (clrhash *kb-hl-support-index*))

(defglobal *kb-hl-supports-being-created* nil)

(defun note-kb-hl-support-creation-started (hl-support kb-hl-support)
  (unless *kb-hl-supports-being-created*
    (setf *kb-hl-supports-being-created* (make-hash-table :test #'equal)))
  (setf (gethash hl-support *kb-hl-supports-being-created*) kb-hl-support))

(defun note-kb-hl-support-creation-complete (hl-support)
  (when *kb-hl-supports-being-created*
    (remhash hl-support *kb-hl-supports-being-created*)))

(defun find-kb-hl-support-during-creation (hl-support)
  (when *kb-hl-supports-being-created*
    (gethash hl-support *kb-hl-supports-being-created*)))

(defun create-kb-hl-support (hl-support justification)
  (let* ((id (next-kb-hl-support-id))
         (kb-hl-support (new-kb-hl-support id))
         (kb-hl-support-content (new-kb-hl-support-content)))
    (note-kb-hl-support-creation-started hl-support kb-hl-support)
    (increment-next-kb-hl-support-id)
    (register-kb-hl-support-id id kb-hl-support)
    (register-kb-hl-support-content id kb-hl-support-content)
    (let* ((canon-just (canonicalize-supports justification t))
           (deduction (create-deduction-for-hl-support hl-support canon-just)))
      (kb-hl-support-content-set-argument kb-hl-support-content deduction))
    (index-kb-hl-support kb-hl-support hl-support)
    (note-kb-hl-support-creation-complete hl-support)
    kb-hl-support))

(defun destroy-kb-hl-support (kb-hl-support)
  (unindex-kb-hl-support kb-hl-support)
  (let ((id (kb-hl-support-id kb-hl-support)))
    (remove-kb-hl-support kb-hl-support)
    (deregister-kb-hl-support-id id)
    (deregister-kb-hl-support-content id)))

(defun free-all-kb-hl-support ()
  (clear-kb-hl-support-index)
  (do-id-index (id kb-hl-support (do-kb-hl-supports-table)
                   :progress-message "Freeing KB HL supports")
    (let ((content (kb-hl-support-content kb-hl-support)))
      (free-kb-hl-support kb-hl-support)
      (free-kb-hl-support-content content)))
  (clear-kb-hl-support-id-tables))

;; [Clyc] NEW, for KB-REMOVE-DEDUCTION: the deduction that justified
;; KB-HL-SUPPORT is being removed. The support is taken out of the index while
;; its sentence can still be read from that deduction; then the deduction is
;; detached, so that destroying the support does not remove it a second time;
;; then everything resting on the support is removed, and the support itself.
(defun remove-unjustified-kb-hl-support (kb-hl-support)
  (let ((id (kb-hl-support-id kb-hl-support))
        (content (kb-hl-support-content kb-hl-support))
        (dependents nil))
    (unindex-kb-hl-support kb-hl-support)
    (kb-hl-support-content-set-argument content nil)
    (mark-kb-hl-support-content-as-muted id) ; [Clyc] see TMS-REJUSTIFY-KB-HL-SUPPORT
    (do-set (deduction (do-kb-hl-support-dependents-helper kb-hl-support))
      (push deduction dependents))
    (dolist (deduction dependents)
      (when (valid-deduction? deduction)
        (tms-remove-argument deduction (deduction-assertion deduction))))
    (when (kb-hl-support-id kb-hl-support)
      (remove-kb-hl-support kb-hl-support)
      (deregister-kb-hl-support-id id)
      (deregister-kb-hl-support-content id)))
  nil)

(defparameter *unreify-kb-hl-supports?* nil)

(defun possibly-unreify-kb-hl-supports (justification)
  (if *unreify-kb-hl-supports?*
      (missing-larkc 11079)
      justification))

(defparameter *tms-kb-hl-support-queue* nil)

(defun* enqueueing-kb-hl-supports-for-tms? () (:inline t)
  (queue-p *tms-kb-hl-support-queue*))

;; [Clyc] The call in the loop was stripped (11060). RECONSTRUCTED from the
;; name of the macro that runs this (WITH-KB-HL-SUPPORT-REJUSTIFICATION) and
;; from the server: removing (#$genlFunctions #$ThePartition #$TheCovering)
;; withdraws nothing that rests on the stored :tva support for
;; (#$resultIsa #$ThePartition #$SetOrCollectionType), which still holds by
;; another route, where Clyc withdrew 81 facts and did not derive them again
;; (steps tests sampcount2, sampcount3). A queued support whose justifying
;; deduction is gone is justified anew when its HL module still can; if not
;; it is removed with what rests on it.
(defun tms-rejustify-kb-hl-support (kb-hl-support)
  (let* ((content (kb-hl-support-content kb-hl-support))
         (hl-support (and content (kb-hl-support-content-get-argument content))))
    (when (hl-support-p hl-support)
      (let ((justification (ignore-errors (hl-justify-for-kb-hl-support hl-support))))
        (if (and (non-empty-hl-justification-p justification)
                 (every (lambda (support)
                          (or (not (assertion-p support)) (valid-assertion support)))
                        justification)
                 ;; [Clyc] 2026-12-29 (countforms-test.sh unrule1; the names
                 ;; KB-HL-SUPPORT-USELESS? and POSSIBLY-DESTROY-KB-HL-SUPPORT
                 ;; have no body). A queued support that nothing rests on
                 ;; any more is not justified anew: it is dropped. The
                 ;; server's deduction count shows it, lower by one for each
                 ;; such support than with a new justification made.
                 (not (set-contents-empty?
                       (do-kb-hl-support-dependents-helper kb-hl-support))))
            ;; [Clyc] 2026-12-29 (steps test sampcount2, line F92): no new
            ;; stored support is made here. On the server the new
            ;; justification of (:tva (#$resultIsa #$ThePartition
            ;; #$SetOrCollectionType)) is the fact, the #$transitiveViaArg
            ;; assertion and (:genls (#$genls #$DisjointSetOrCollectionType
            ;; #$SetOrCollectionType)) as a plain HL support, with no
            ;; deduction of its own; one that is stored already is used.
            (let ((deduction (create-deduction-for-hl-support
                              hl-support (canonicalize-supports justification nil))))
              (kb-hl-support-content-set-argument content deduction)
              ;; [Clyc] 2026-12-29 (killcount-test.sh killfam): the content
              ;; is paged in from the KB file, and a change that is not
              ;; marked is lost at the next page-in. Killing
              ;; #$TransitiveBinaryPredicate left 1,400 stored #$genls
              ;; supports with the freed deduction they had in the file.
              (mark-kb-hl-support-content-as-muted (kb-hl-support-id kb-hl-support)))
            (remove-unjustified-kb-hl-support kb-hl-support)))))
  nil)

(defun process-tms-kb-hl-support-queue ()
  (until (queue-empty-p *tms-kb-hl-support-queue*)
    (let ((kb-hl-support (dequeue *tms-kb-hl-support-queue*)))
      (when (kb-hl-support-id kb-hl-support)
        (tms-rejustify-kb-hl-support kb-hl-support)))))

;; [Clyc] The body of the loop was stripped (12446). RECONSTRUCTED: a stored
;; support that is going away takes with it every deduction that rests on it,
;; each removed as an argument of what it concludes. The deductions are
;; listed first because removing one edits the set being walked.
(defun tms-remove-kb-hl-support (kb-hl-support)
  (let ((dependents nil))
    (do-set (deduction (do-kb-hl-support-dependents-helper kb-hl-support))
      (push deduction dependents))
    (dolist (deduction dependents)
      (when (valid-deduction? deduction)
        (tms-remove-argument deduction (deduction-assertion deduction)))))
  (when (kb-hl-support-id kb-hl-support)
    (destroy-kb-hl-support kb-hl-support)))

(defun create-sample-invalid-kb-hl-support ()
  "[Cyc] Create a sample invalid KB HL support."
  (make-kb-hl-support))

(defparameter *kb-hl-support-dump-id-table* nil)

(defun* find-kb-hl-support-by-dump-id (dump-id) (:inline t)
  (find-kb-hl-support-by-id dump-id))

(defun load-kb-hl-support-content (kb-hl-support stream)
  (let* ((id (kb-hl-support-id kb-hl-support))
         (argument (cfasl-input stream nil))
         (dependents (cfasl-input stream nil))
         ;; TODO - no path to directly pass in slot values on construction through this
         (content (new-kb-hl-support-content)))
    (kb-hl-support-content-set-argument content argument)
    (kb-hl-support-content-set-dependents content dependents)
    (register-kb-hl-support-content id content)
    id))

(defun* kb-hl-support-get-id (kb-hl-support) (:inline t)
  (kb-hls-id kb-hl-support))

(defun load-kb-hl-support-indexing-int (filename)
  (setf *kb-hl-support-index* (cfasl-load filename)))

;; TODO: The file ordering does not follow the Java declare section order.
;; Functions and stubs need to be interleaved per declare_kb_hl_supports_file().

;; Reconstructed macros (all commented declareMacro)

;; Reconstructed from: $list0 arglist, $sym4$DO_LIST, $sym5$KB_HL_SUPPORT_ARGUMENTS
(defmacro do-kb-hl-support-arguments ((argument-var kb-hl-support &key done) &body body)
  `(do-list (,argument-var (kb-hl-support-arguments ,kb-hl-support) :done ,done)
     ,@body))

;; Reconstructed from: $list6 arglist, $sym7$DO_SET_CONTENTS, $sym8$DO_KB_HL_SUPPORT_DEPENDENTS_HELPER
(defmacro do-kb-hl-support-dependents ((dependent-var kb-hl-support &key done) &body body)
  `(do-set-contents (,dependent-var (do-kb-hl-support-dependents-helper ,kb-hl-support) :done ,done)
     ,@body))

;; Reconstructed from: $list10 arglist, $sym4$DO_LIST, $sym11$KB_HL_SUPPORT_JUSTIFICATION
(defmacro do-kb-hl-support-supports ((support-var kb-hl-support &key done) &body body)
  `(do-list (,support-var (kb-hl-support-justification ,kb-hl-support) :done ,done)
     ,@body))

;; Reconstructed from: $list44 arglist, $sym48$DO_KB_SUID_TABLE, $list49=(DO-KB-HL-SUPPORTS-TABLE)
(defmacro do-kb-hl-supports ((var &key (progress-message "mapping Cyc KB HL supports") done)
                             &body body)
  `(do-kb-suid-table (,var (do-kb-hl-supports-table)
                      :progress-message ,progress-message :done ,done)
     ,@body))

;; Reconstructed from: $list50 arglist, $sym51$DO_KB_SUID_TABLE_OLD_OBJECTS
(defmacro do-old-kb-hl-supports ((var &key progress-message done) &body body)
  `(do-kb-suid-table-old-objects (,var (do-kb-hl-supports-table)
                                  :progress-message ,progress-message :done ,done)
     ,@body))

;; Reconstructed from: $list50 arglist, $sym52$DO_KB_SUID_TABLE_NEW_OBJECTS
(defmacro do-new-kb-hl-supports ((var &key progress-message done) &body body)
  `(do-kb-suid-table-new-objects (,var (do-kb-hl-supports-table)
                                  :progress-message ,progress-message :done ,done)
     ,@body))

;; Reconstructed from: $sym69$PIF, $list70=(ENQUEUEING-KB-HL-SUPPORTS-FOR-TMS?),
;; $sym72$CLET, $list73=((*TMS-KB-HL-SUPPORT-QUEUE* (CREATE-QUEUE))),
;; $list74=((PROCESS-TMS-KB-HL-SUPPORT-QUEUE))
;; Pattern: if already enqueueing, just run body; else bind new queue, run body, process queue
(defmacro with-kb-hl-support-rejustification (&body body)
  `(if (enqueueing-kb-hl-supports-for-tms?)
       (progn ,@body)
       (let ((*tms-kb-hl-support-queue* (create-queue)))
         ,@body
         (process-tms-kb-hl-support-queue))))

;; Reconstructed from: $list77=((*KB-HL-SUPPORT-DUMP-ID-TABLE* (CREATE-KB-HL-SUPPORT-DUMP-ID-TABLE))
;;                               (*CFASL-KB-HL-SUPPORT-HANDLE-FUNC* 'KB-HL-SUPPORT-DUMP-ID))
(defmacro with-kb-hl-support-dump-id-table (&body body)
  `(let ((*kb-hl-support-dump-id-table* (create-kb-hl-support-dump-id-table))
         (*cfasl-kb-hl-support-handle-func* 'kb-hl-support-dump-id))
     ,@body))

;; Missing commented-declareFunction stubs (79 total):
;; (defun old-kb-hl-support-count () ...) -- no body, commented declareFunction
;; (defun new-kb-hl-support-count () ...) -- no body, commented declareFunction
;; (defun kb-hl-support-arguments (kb-hl-support) ...) -- no body, commented declareFunction
;; (defun kb-hl-support-dependents (kb-hl-support) ...) -- no body, commented declareFunction
;; (defun kb-hl-support-justification (kb-hl-support) ...) -- no body, commented declareFunction
;; (defun kb-hl-support-module (kb-hl-support) ...) -- no body, commented declareFunction
;; (defun kb-hl-support-mt (kb-hl-support) ...) -- no body, commented declareFunction
;; (defun kb-hl-support-el-sentence (kb-hl-support) ...) -- no body, commented declareFunction
;; (defun kb-hl-support-ist-sentence (kb-hl-support) ...) -- no body, commented declareFunction
;; (defun kb-hl-support-el-ist-sentence (kb-hl-support) ...) -- no body, commented declareFunction
;; (defun kb-hl-support-elmt (kb-hl-support) ...) -- no body, commented declareFunction
;; (defun kb-hl-support-cons (kb-hl-support) ...) -- no body, commented declareFunction
;; (defun print-kb-hl-support (kb-hl-support stream depth) ...) -- no body, commented declareFunction
;; (defun kb-hl-support-clear-dependents (kb-hl-support) ...) -- no body, commented declareFunction
;; (defun kb-hl-support-remove-argument (kb-hl-support) ...) -- no body, commented declareFunction
;; (defun kb-hl-support-reset-argument (kb-hl-support argument) ...) -- no body, commented declareFunction
;; (defun kb-hl-support-reset-justification (kb-hl-support justification) ...) -- no body, commented declareFunction
;; (defun rejustify-kb-hl-support (kb-hl-support) ...) -- no body, commented declareFunction
;; (defun valid-kb-hl-support-content? (object &optional robust?) ...) -- no body, commented declareFunction
;; (defun kb-hl-support-content-valid? (kb-hl-support-content &optional robust?) ...) -- no body, commented declareFunction
;; (defun kb-hl-support-useless? (kb-hl-support) ...) -- no body, commented declareFunction
;; (defun kb-hl-support-unjustified? (kb-hl-support) ...) -- no body, commented declareFunction
;; (defun possibly-destroy-kb-hl-support (kb-hl-support) ...) -- no body, commented declareFunction
;; (defun optimize-kb-hl-support-id-tables () ...) -- no body, commented declareFunction
;; (defun lookup-kb-hl-supports-mentioning-unindexed-term-in-sentence (term) ...) -- no body, commented declareFunction
;; (defun unindex-kb-hl-support-without-hl-support (kb-hl-support) ...) -- no body, commented declareFunction
;; (defun reindex-all-kb-hl-supports () ...) -- no body, commented declareFunction
;; (defun find-or-create-kb-hl-support (hl-support justification) ...) -- no body, commented declareFunction
;; (defun possibly-reify-hl-supports (justification) ...) -- no body, commented declareFunction
;; (defun possibly-reify-hl-support (hl-support) ...) -- no body, commented declareFunction
;; (defun unreify-kb-hl-supports (justification) ...) -- no body, commented declareFunction
;; (defun unreify-kb-hl-support (kb-hl-support) ...) -- no body, commented declareFunction
;; (defun rejustify-or-remove-kb-hl-support (kb-hl-support) ...) -- no body, commented declareFunction
;; (defun tms-possibly-rejustify-kb-hl-support (kb-hl-support) ...) -- no body, commented declareFunction
;; (defun enqueue-kb-hl-support-for-tms (kb-hl-support) ...) -- no body, commented declareFunction
;; (defun possibly-rejustify-kb-hl-support (kb-hl-support) ...) -- no body, commented declareFunction
;; (defun verify-kb-hl-support (kb-hl-support) ...) -- no body, commented declareFunction
;; (defun handle-unverifiable-kb-hl-support (kb-hl-support) ...) -- no body, commented declareFunction
;; (defun partition-create-invalid-kb-hl-support () ...) -- no body, commented declareFunction
;; (defun kb-hl-support-dump-id (kb-hl-support) ...) -- no body, commented declareFunction
;; (defun create-kb-hl-support-dump-id-table () ...) -- no body, commented declareFunction
;; (defun dump-kb-hl-support-content (kb-hl-support stream) ...) -- no body, commented declareFunction
;; (defun dump-kb-hl-support-indexing-int (filename) ...) -- no body, commented declareFunction
;; (defun kb-hl-support-not-findable-by-hl-support? (kb-hl-support) ...) -- no body, commented declareFunction
;; (defun kb-hl-support-circular? (kb-hl-support) ...) -- no body, commented declareFunction
;; (defun kb-hl-support-circular?-int (kb-hl-support seen) ...) -- no body, commented declareFunction
;; (defun kb-hl-support-has-invalid-dependent? (kb-hl-support &optional robust?) ...) -- no body, commented declareFunction
;; (defun kb-hl-support-has-invalid-argument? (kb-hl-support &optional robust?) ...) -- no body, commented declareFunction
;; (defun kb-hl-support-has-invalid-hl-support? (kb-hl-support) ...) -- no body, commented declareFunction
;; (defun kb-hl-support-has-missing-backpointer? (kb-hl-support) ...) -- no body, commented declareFunction
;; (defun kb-hl-supports-not-findable-by-hl-support () ...) -- no body, commented declareFunction
;; (defun circular-kb-hl-supports () ...) -- no body, commented declareFunction
;; (defun duplicate-kb-hl-supports () ...) -- no body, commented declareFunction
;; (defun kb-hl-supports-with-invalid-dependents (&optional robust?) ...) -- no body, commented declareFunction
;; (defun kb-hl-supports-with-invalid-arguments (&optional robust?) ...) -- no body, commented declareFunction
;; (defun kb-hl-supports-with-invalid-hl-supports () ...) -- no body, commented declareFunction
;; (defun kb-hl-supports-with-missing-backpointers () ...) -- no body, commented declareFunction
;; (defun verify-kb-hl-supports (&optional stream detail-level) ...) -- no body, commented declareFunction
;; (defun verify-kb-hl-support-indexing (&optional stream) ...) -- no body, commented declareFunction
;; (defun report-kb-hl-support-indexing-failures (failures stream &optional detail-level) ...) -- no body, commented declareFunction
;; (defun verify-kb-hl-supports-non-circular (&optional stream) ...) -- no body, commented declareFunction
;; (defun report-circular-kb-hl-supports (circulars stream &optional detail-level) ...) -- no body, commented declareFunction
;; (defun verify-kb-hl-support-uniqueness (&optional stream) ...) -- no body, commented declareFunction
;; (defun report-duplicate-kb-hl-supports (duplicates stream &optional detail-level) ...) -- no body, commented declareFunction
;; (defun verify-kb-hl-support-dependents (&optional stream) ...) -- no body, commented declareFunction
;; (defun report-kb-hl-supports-with-invalid-dependents (invalids stream &optional detail-level) ...) -- no body, commented declareFunction
;; (defun verify-kb-hl-support-arguments (&optional stream) ...) -- no body, commented declareFunction
;; (defun report-kb-hl-supports-with-invalid-arguments (invalids stream &optional detail-level) ...) -- no body, commented declareFunction
;; (defun verify-kb-hl-support-hl-supports (&optional stream) ...) -- no body, commented declareFunction
;; (defun report-kb-hl-supports-with-invalid-hl-supports (invalids stream &optional detail-level) ...) -- no body, commented declareFunction
;; (defun verify-kb-hl-support-backpointers (&optional stream) ...) -- no body, commented declareFunction
;; (defun report-kb-hl-supports-with-missing-backpointers (invalids stream &optional detail-level) ...) -- no body, commented declareFunction
;; (defun destroy-duplicate-kb-hl-supports () ...) -- no body, commented declareFunction
;; (defun destroy-duplicate-kb-hl-support (kb-hl-support) ...) -- no body, commented declareFunction
;; (defun eliminate-kb-hl-supports-invalid-dependents () ...) -- no body, commented declareFunction
;; (defun eliminate-kb-hl-support-invalid-dependents (kb-hl-support) ...) -- no body, commented declareFunction
;; (defun destroy-kb-hl-supports-with-invalid-hl-supports () ...) -- no body, commented declareFunction
;; (defun bootstrap-kb-hl-supports () ...) -- no body, commented declareFunction
;; (defun bootstrap-kb-hl-supports-for-deduction (deduction) ...) -- no body, commented declareFunction

;;; Setup

(toplevel
  (register-macro-helper 'do-kb-hl-support-dependents-helper 'do-kb-hl-support-dependents)
  (register-macro-helper 'do-kb-hl-supports-table 'do-kb-hl-supports)
  (declare-defglobal '*kb-hl-supports-from-ids*)
  (declare-defglobal '*kb-hl-support-index*)
  (declare-defglobal '*kb-hl-supports-being-created*)
  (register-macro-helper 'process-tms-kb-hl-support-queue 'with-kb-hl-support-rejustification)
  (register-macro-helper 'create-kb-hl-support-dump-id-table 'with-kb-hl-support-dump-id-table))

#|
  Copyright (c) 2026 Clyc contributors

  This file is part of Clyc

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

;;; [Clyc] EXTENSION (group :qualitative). NEW; nothing here is ported, and
;;; nothing here answers unless the group is on (clyc-extensions.lisp).
;;;
;;; Time relations worked out from other time relations. The engine is
;;; qualitative-network.lisp; this file ties it to the knowledge base.
;;;
;;; Each of Cyc's time predicates between two things says that one of some
;;; of Allen's thirteen relations holds between them: #$startsAfterEndingOf
;;; is "after or met by", #$temporallySubsumes "equal, contains, started by
;;; or finished by", #$temporallyIntersects all but four. The sets are not
;;; typed in: each predicate has its condition on the ends of the two things
;;; (the same conditions the calendar modules and the event-dates extension
;;; use), and the set is every base relation for which the condition holds.
;;;
;;; For a question about two things a network is collected: the facts with
;;; those predicates (and their spec-predicates) on the two things, then on
;;; the things those facts mention, and so on outwards, up to a cap. Dates
;;; and other calendar intervals in it are related to each other by the
;;; calendar; nothing is collected from a date onwards, or every event of a
;;; year would be drawn in. The network is narrowed, and the question is
;;; answered when the set left for the two things lies inside the
;;; predicate's set (true) or outside it (false); otherwise there is no
;;; answer. The answer rests on the facts that narrowed the pair.

(defparameter *clyc-qualitative-term-cap* 200
  "The most things a network may have; a question whose network would be larger gets no answer.")

(defparameter *clyc-qualitative-module-cost* 3
  "Above the lookups and the calendar modules, so that those are tried first.")

;;; Predicates and their sets of base relations

(defun clyc-allen-mask-for-condition (condition)
  "The mask of Allen's relations between two intervals for which CONDITION on
their ends (S1 E1 S2 E2) holds. A condition that is true for some intervals
in a base relation and false for others in it is an error."
  (let* ((calculus (allen-calculus))
         (intervals (loop for start from 0 below 6
                          nconc (loop for end from (1+ start) below 6 collect (cons start end))))
         (yes 0)
         (no 0))
    (dolist (a intervals)
      (dolist (b intervals)
        (let ((bit (ash 1 (qcalc-relation-number calculus (allen-relation a b))))
              (value (clyc-range-condition-value
                      condition
                      (list 's1 (cons (car a) (car a)) 'e1 (cons (cdr a) (cdr a))
                            's2 (cons (car b) (car b)) 'e2 (cons (cdr b) (cdr b))))))
          (ecase value
            (:true (setf yes (logior yes bit)))
            (:false (setf no (logior no bit)))))))
    (when (logtest yes no)
      (error "The condition ~s does not follow Allen's relations" condition))
    yes))

(defparameter *clyc-qualitative-date-conditions*
  (list (list #$startingDate '(and (<= s2 s1) (< s1 e2)))
        (list #$endingDate '(and (< s2 e1) (<= e1 e2))))
  "The predicates that place an end of a thing in a date, with their
conditions as TIME-INTERVAL-RELATIONS has them.")

(defvar *clyc-qualitative-predicate-masks* nil
  "Predicate -> mask, for every predicate with a condition and every spec-predicate of one.")

(defun clyc-qualitative-own-masks ()
  "An alist of (PREDICATE . MASK) for the predicates that have a condition of their own."
  (append (loop for (predicate condition) in *clyc-event-date-relation-specs*
                collect (cons predicate (clyc-allen-mask-for-condition condition)))
          (loop for (predicate condition) in *clyc-qualitative-date-conditions*
                collect (cons predicate (clyc-allen-mask-for-condition condition)))))

(defun clyc-qualitative-predicate-masks ()
  "The table of predicate masks, made on first use (it needs the KB)."
  (or *clyc-qualitative-predicate-masks*
      (let ((table (make-hash-table :test #'eq))
            (own (clyc-qualitative-own-masks))
            (date-predicates (mapcar #'first *clyc-qualitative-date-conditions*))
            (universal (qcalc-universal (allen-calculus))))
        ;; a spec-predicate says at least what each predicate above it says
        (loop for (predicate . mask) in own
              do (dolist (spec (cons predicate
                                     (ignore-errors (all-spec-predicates predicate #$EverythingPSC))))
                   (when (fort-p spec)
                     (setf (gethash spec table)
                           (logand (gethash spec table universal) mask)))))
        ;; a predicate with a condition of its own has exactly that. The
        ;; date predicates and what is below them have the date conditions
        ;; alone: the KB also puts #$startingDate under #$startsDuring, whose
        ;; condition leaves out a thing that starts with the date's first
        ;; second.
        (loop for (predicate . mask) in own
              do (setf (gethash predicate table) mask))
        (let ((date-masks (make-hash-table :test #'eq)))
          (dolist (date-predicate date-predicates)
            (let ((mask (cdr (assoc date-predicate own))))
              (dolist (spec (cons date-predicate
                                  (ignore-errors (all-spec-predicates date-predicate #$EverythingPSC))))
                (when (fort-p spec)
                  (setf (gethash spec date-masks)
                        (logand (gethash spec date-masks universal) mask))))))
          (maphash (lambda (spec mask) (setf (gethash spec table) mask)) date-masks))
        (setf *clyc-qualitative-predicate-masks* table))))

(defun clyc-qualitative-predicate-mask (predicate)
  (and (fort-p predicate)
       (gethash predicate (clyc-qualitative-predicate-masks))))

;;; Collecting the network

(defun clyc-qualitative-calendar-term? (thing)
  (and (ignore-errors (time-interval-bounds thing)) t))

(defun clyc-qualitative-facts (thing)
  "The time facts of the relevant microtheories that have THING as first or
second argument: a list of (ASSERTION ARG1 ARG2 MASK)."
  (let ((result nil)
        (term (or (and (consp thing) (find-nart thing)) thing)))
    (when (indexed-term-p term)
      (dolist (argnum '(1 2))
        (dolist (predicate (ignore-errors (key-gaf-arg-index term argnum)))
          (let ((mask (clyc-qualitative-predicate-mask predicate)))
            (when mask
              (dolist (assertion (ignore-errors (gather-gaf-arg-index term argnum predicate)))
                (when (and (gaf-assertion? assertion)
                           (= 2 (length (gaf-args assertion))))
                  (push (list assertion
                              (nart-expand (gaf-arg1 assertion))
                              (nart-expand (gaf-arg2 assertion))
                              mask)
                        result))))))))
    result))

(defun clyc-qualitative-collect (thing-1 thing-2)
  "The narrowed network around THING-1 and THING-2 from the facts of the
relevant microtheories, or NIL when it would pass the cap."
  (let* ((calculus (allen-calculus))
         (network (new-qualitative-network calculus))
         (seen (make-hash-table :test #'equal))
         (frontier (list thing-1 thing-2))
         (calendar-terms nil)
         (count 0))
    (setf (gethash thing-1 seen) t (gethash thing-2 seen) t)
    (qnet-thing-number network thing-1)
    (qnet-thing-number network thing-2)
    (loop while frontier
          do (let ((thing (pop frontier)))
               (incf count)
               (when (> count *clyc-qualitative-term-cap*)
                 (return-from clyc-qualitative-collect nil))
               (if (clyc-qualitative-calendar-term? thing)
                   ;; a date is tied to the other dates and is not gone on from
                   (push thing calendar-terms)
                   (loop for (assertion arg1 arg2 mask) in (clyc-qualitative-facts thing)
                         do (unless (equal arg1 arg2)
                              (let ((i (qnet-thing-number network arg1))
                                    (j (qnet-thing-number network arg2)))
                                (qnet-narrow network i j mask (list assertion)))
                              (dolist (other (list arg1 arg2))
                                (unless (gethash other seen)
                                  (setf (gethash other seen) t)
                                  (push other frontier))))))))
    ;; the calendar relates the dates to each other
    (loop for (first-date . others) on calendar-terms
          do (multiple-value-bind (s1 e1) (time-interval-bounds first-date)
               (dolist (other others)
                 (multiple-value-bind (s2 e2) (time-interval-bounds other)
                   (qnet-narrow network
                                (qnet-thing-number network first-date)
                                (qnet-thing-number network other)
                                (qcalc-mask calculus (allen-relation (cons s1 e1) (cons s2 e2)))
                                nil)))))
    (qnet-propagate network)
    network))

(defvar *clyc-qualitative-answers* (make-hash-table :test #'eq :weakness :key)
  "Problem store -> table of (THING-1 THING-2 MT) -> (MASK . SUPPORTS) or :NONE.")

(defun clyc-qualitative-relation (thing-1 thing-2 &optional (mt *mt*))
  "Two values: the mask of Allen's relations still possible between THING-1
and THING-2, and the facts that narrowed it. NIL when there is no network
for them (too large, or contradictory facts) or nothing is known."
  (let* ((store (ignore-errors (currently-active-problem-store)))
         (table (and store
                     (or (gethash store *clyc-qualitative-answers*)
                         (setf (gethash store *clyc-qualitative-answers*)
                               (make-hash-table :test #'equal)))))
         (key (list thing-1 thing-2 mt))
         (known (and table (gethash key table))))
    (cond ((eq known :none) nil)
          (known (values (car known) (cdr known)))
          (t
           (let* ((network (clyc-qualitative-collect thing-1 thing-2))
                  (result
                    (and network
                         (qnet-consistent? network)
                         (multiple-value-bind (mask supports) (qnet-ask network thing-1 thing-2)
                           (and (/= mask (qcalc-universal (allen-calculus)))
                                (cons mask supports))))))
             (when table
               (setf (gethash key table) (or result :none)))
             (and result (values (car result) (cdr result))))))))

(defun clyc-qualitative-relation-value (asent &optional (mt *mt*))
  "Two values: :TRUE, :FALSE or :UNKNOWN for the time relation ASENT, and the
facts that say so. NIL when the question is not of this kind."
  (let ((condition (clyc-event-date-condition (atomic-sentence-predicate asent))))
    (when (and condition (= 2 (length (atomic-sentence-args asent))))
      (let ((thing-1 (nart-expand (atomic-sentence-arg1 asent)))
            (thing-2 (nart-expand (atomic-sentence-arg2 asent))))
        (unless (or (equal thing-1 thing-2)
                    (and (clyc-qualitative-calendar-term? thing-1)
                         (clyc-qualitative-calendar-term? thing-2)))
          (multiple-value-bind (mask supports) (clyc-qualitative-relation thing-1 thing-2 mt)
            (when mask
              (let ((wanted (clyc-qualitative-predicate-mask (atomic-sentence-predicate asent))))
                (values (cond ((null wanted) :unknown)
                              ((zerop (logandc2 mask wanted)) :true)
                              ((not (logtest mask wanted)) :false)
                              (t :unknown))
                        supports)))))))))

;;; The modules

(defun removal-clyc-qualitative-time-required (asent &optional sense)
  (and (clyc-extension-enabled? :qualitative)
       (fully-bound-p asent)
       (eq (clyc-qualitative-relation-value asent)
           (if (eq sense :neg) :false :true))))

(defun removal-clyc-qualitative-time-pos-required (asent &optional sense)
  (declare (ignore sense))
  (removal-clyc-qualitative-time-required asent :pos))

(defun removal-clyc-qualitative-time-neg-required (asent &optional sense)
  (declare (ignore sense))
  (removal-clyc-qualitative-time-required asent :neg))

(defun clyc-qualitative-supports-but (supports asent)
  "SUPPORTS without the stored fact that is ASENT itself: an answer that is
simply looked up is the lookup's, not this module's."
  (remove-if (lambda (support)
               (and (assertion-p support)
                    (equal (nart-expand (gaf-formula support)) (nart-expand asent))))
             supports))

(defun removal-clyc-qualitative-time-pos-expand (asent &optional sense)
  (declare (ignore sense))
  (multiple-value-bind (value supports) (clyc-qualitative-relation-value asent)
    (when (and (eq value :true)
               ;; not what the lookup finds by itself
               (equal supports (clyc-qualitative-supports-but supports asent)))
      (removal-add-node (make-hl-support :opaque asent) nil supports)))
  nil)

(defun removal-clyc-qualitative-time-neg-expand (asent &optional sense)
  (declare (ignore sense))
  (multiple-value-bind (value supports) (clyc-qualitative-relation-value asent)
    (when (eq value :false)
      (removal-add-node (make-hl-support :opaque (list #$not asent)) nil supports)))
  nil)

(toplevel
  (dolist (spec *clyc-event-date-relation-specs*)
    (let ((predicate (first spec)))
      (inference-removal-module
       (intern (format nil "REMOVAL-CLYC-QUALITATIVE-~a-POS" (string-upcase (constant-name predicate))) :keyword)
       (list :sense :pos :predicate predicate
             :required-pattern (list predicate :fully-bound :fully-bound)
             :required 'removal-clyc-qualitative-time-pos-required
             :cost-expression '*clyc-qualitative-module-cost*
             :completeness :grossly-incomplete
             :expand 'removal-clyc-qualitative-time-pos-expand
             :documentation "[Clyc] EXTENSION :qualitative. (<time relation> <thing> <thing>), from the other time relations of the two and of what they are related to"
             :example "(#$startsAfterEndingOf C A), given (#$startsAfterEndingOf B A) and (#$startsAfterEndingOf C B)"))
      (inference-removal-module
       (intern (format nil "REMOVAL-CLYC-QUALITATIVE-~a-NEG" (string-upcase (constant-name predicate))) :keyword)
       (list :sense :neg :predicate predicate
             :required-pattern (list predicate :fully-bound :fully-bound)
             :required 'removal-clyc-qualitative-time-neg-required
             :cost-expression '*clyc-qualitative-module-cost*
             :completeness :grossly-incomplete
             :expand 'removal-clyc-qualitative-time-neg-expand
             :documentation "[Clyc] EXTENSION :qualitative. (#$not (<time relation> <thing> <thing>)), from the other time relations"
             :example "(#$not (#$temporallyIntersects C A)), given (#$startsAfterEndingOf B A) and (#$startsAfterEndingOf C B)")))))

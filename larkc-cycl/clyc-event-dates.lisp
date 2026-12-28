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

;;; [Clyc] EXTENSION (group :event-dates). NEW; nothing here is ported, and
;;; nothing here answers unless the group is on (clyc-extensions.lisp).
;;;
;;; The order of events worked out from their dates. Two calendar intervals
;;; are compared by the modules of removal-modules-clyc-core.lisp, as on the
;;; server. Here an argument may be anything with #$startingDate and
;;; #$endingDate facts (and their spec-predicates: #$dateOfEvent, #$birthDate,
;;; #$dateOfDeath and the rest).
;;;
;;; A date says where an end of the thing lies, not what the thing fills:
;;; (#$startingDate E D) puts the start of E somewhere in D, (#$endingDate E D)
;;; its end somewhere in D, and (#$dateOfEvent E D), a spec of both, the whole
;;; of E within D. So each end of a thing is known as a range of seconds, and
;;; a relation between two things is
;;;   true    when it holds wherever in their ranges the four ends lie,
;;;   false   when it holds nowhere,
;;;   unknown otherwise, and then there is no answer either way.
;;; An event of 1999 ends before one of 2005 starts; of two events of 1999
;;; nothing is known; that one event contains another never follows from two
;;; dates of events, and does follow from a starting and an ending date
;;; around the other's date.
;;;
;;; The answer rests on the date facts used, so that it is explained by them
;;; and a forward conclusion drawn from it goes when a date is withdrawn.

(defparameter *clyc-event-date-relation-specs*
  (list (list #$temporallySubsumes '(and (<= s1 s2) (<= e2 e1)))
    (list #$startsAfterEndingOf '(>= s1 e2))
    (list #$endsAfterEndingOf '(> e1 e2))
    (list #$startsAfterStartingOf '(> s1 s2))
    (list #$endsAfterStartingOf '(> e1 s2))
    (list #$startsDuring '(and (< s2 s1) (< s1 e2)))
    (list #$endsDuring '(and (< s2 e1) (< e1 e2)))
    (list #$temporallyIntersects '(and (< s1 e2) (< s2 e1)))
    (list #$temporalBoundsIntersect '(and (< s1 e2) (< s2 e1)))
    (list #$temporallyDisjoint '(not (and (< s1 e2) (< s2 e1))))
    (list #$temporalBoundsContain '(and (< s1 s2) (< e2 e1)))
    (list #$temporalBoundsIdentical '(and (= s1 s2) (= e1 e2)))
    (list #$cotemporal '(and (= s1 s2) (= e1 e2)))
    (list #$contiguousAfter '(= s1 e2))
    (list #$temporallyCoterminal '(= e1 e2))
    (list #$temporallyCooriginating '(= s1 s2))
    (list #$temporallyFinishedBy '(and (= e1 e2) (< s1 s2)))
    (list #$temporallyStartedBy '(and (= s1 s2) (< e2 e1)))
    (list #$overlapsStart '(and (< s1 s2) (< s2 e1) (< e1 e2))))
  "The time relations as conditions on the first second of each of two things
(S1, S2) and the first second after each (E1, E2): the same conditions as
TIME-INTERVAL-RELATIONS has for two calendar intervals.")

(defun clyc-event-date-condition (predicate)
  (second (assoc predicate *clyc-event-date-relation-specs*)))

;;; Three truth values over ranges. A range is (LOW . HIGH), both ends counted.

(defun clyc-range-compare (operator a b)
  "Whether A OPERATOR B holds for every pair of points of the ranges (:TRUE),
for none (:FALSE), or for some (:UNKNOWN)."
  (let ((a-low (car a)) (a-high (cdr a))
        (b-low (car b)) (b-high (cdr b)))
    (ecase operator
      (< (cond ((< a-high b-low) :true) ((>= a-low b-high) :false) (t :unknown)))
      (<= (cond ((<= a-high b-low) :true) ((> a-low b-high) :false) (t :unknown)))
      (> (clyc-range-compare '< b a))
      (>= (clyc-range-compare '<= b a))
      (= (cond ((= a-low a-high b-low b-high) :true)
               ((or (< a-high b-low) (< b-high a-low)) :false)
               (t :unknown))))))

(defun clyc-range-condition-value (condition ranges)
  "The truth value of CONDITION, RANGES being a plist of S1 E1 S2 E2."
  (ecase (car condition)
    (and (let ((result :true))
           (dolist (part (cdr condition) result)
             (ecase (clyc-range-condition-value part ranges)
               (:false (return :false))
               (:unknown (setf result :unknown))
               (:true)))))
    (not (ecase (clyc-range-condition-value (second condition) ranges)
           (:true :false) (:false :true) (:unknown :unknown)))
    ((< <= > >= =)
     (clyc-range-compare (car condition)
                         (getf ranges (second condition))
                         (getf ranges (third condition))))))

;;; What the dates say about a thing

(defun clyc-dated-thing-facts (thing predicate mt)
  "A list of (START END SUPPORTS) for each calendar interval D with
(PREDICATE THING D) in MT, spec-predicates included."
  (let ((variable (find-variable-by-id 91))
        (result nil))
    (dolist (answer (ignore-errors (removal-ask (list predicate thing variable) mt)))
      (destructuring-bind (v-bindings supports) answer
        (let ((date (cdr (assoc variable v-bindings))))
          (multiple-value-bind (start end) (ignore-errors (time-interval-bounds date))
            (when (and start end)
              (push (list start end supports) result))))))
    result))

(defun clyc-thing-time-ranges (thing mt)
  "Three values for THING: the range of its first second, the range of the
first second after it, and the supports for them (none for a calendar
interval, whose ranges are single points). NIL when nothing is known."
  (multiple-value-bind (start end) (ignore-errors (time-interval-bounds thing))
    (if (and start end)
        (values (cons start start) (cons end end) nil)
        (when (or (fort-p thing) (and (consp thing) (fully-bound-p thing)))
          (let ((start-low (- *time-interval-infinity*))
                (start-high *time-interval-infinity*)
                (end-low (- *time-interval-infinity*))
                (end-high *time-interval-infinity*)
                (supports nil)
                (known? nil))
            ;; the start lies in the date: from its first second to its last
            (loop for (date-start date-end fact-supports) in (clyc-dated-thing-facts thing #$startingDate mt)
                  do (setf known? t
                           start-low (max start-low date-start)
                           start-high (min start-high (1- date-end))
                           supports (append supports fact-supports)))
            ;; the first second after the thing lies after the date's first
            ;; second and not after the date's end
            (loop for (date-start date-end fact-supports) in (clyc-dated-thing-facts thing #$endingDate mt)
                  do (setf known? t
                           end-low (max end-low (1+ date-start))
                           end-high (min end-high date-end)
                           supports (append supports fact-supports)))
            (when known?
              ;; a thing lasts a second at least
              (setf end-low (max end-low (1+ start-low))
                    start-high (min start-high (1- end-high)))
              (when (and (<= start-low start-high) (<= end-low end-high))
                (values (cons start-low start-high) (cons end-low end-high)
                        (remove-duplicates supports :test #'equal)))))))))

(defun clyc-event-date-relation-value (asent &optional (mt *mt*))
  "Two values: :TRUE, :FALSE or :UNKNOWN for the time relation ASENT of two
things of which one at least is no calendar interval, and the date facts
that says so. NIL when the question is not of that kind."
  (let ((condition (clyc-event-date-condition (atomic-sentence-predicate asent))))
    (when (and condition (= 2 (length (atomic-sentence-args asent))))
      (let ((thing-1 (atomic-sentence-arg1 asent))
            (thing-2 (atomic-sentence-arg2 asent)))
        (unless (or (equal thing-1 thing-2)
                    ;; two calendar intervals are the other modules' work
                    (and (ignore-errors (time-interval-bounds thing-1))
                         (ignore-errors (time-interval-bounds thing-2))))
          (multiple-value-bind (s1 e1 supports-1) (clyc-thing-time-ranges thing-1 mt)
            (when s1
              (multiple-value-bind (s2 e2 supports-2) (clyc-thing-time-ranges thing-2 mt)
                (when s2
                  (values (clyc-range-condition-value condition (list 's1 s1 'e1 e1 's2 s2 'e2 e2))
                          (remove-duplicates (append supports-1 supports-2) :test #'equal)))))))))))

;;; The modules

(defun removal-clyc-event-date-relation-required (asent &optional sense)
  (declare (ignore sense))
  (and (clyc-extension-enabled? :event-dates)
       (fully-bound-p asent)
       (member (clyc-event-date-relation-value asent) '(:true :false))
       t))

(defun removal-clyc-event-date-relation-pos-expand (asent &optional sense)
  (declare (ignore sense))
  (multiple-value-bind (value supports) (clyc-event-date-relation-value asent)
    (when (eq value :true)
      (removal-add-node (make-hl-support :opaque asent) nil supports)))
  nil)

(defun removal-clyc-event-date-relation-neg-expand (asent &optional sense)
  (declare (ignore sense))
  (multiple-value-bind (value supports) (clyc-event-date-relation-value asent)
    (when (eq value :false)
      (removal-add-node (make-hl-support :opaque (list #$not asent)) nil supports)))
  nil)

(toplevel
  (dolist (spec *clyc-event-date-relation-specs*)
    (let ((predicate (first spec)))
      (progn
        (inference-removal-module
         (intern (format nil "REMOVAL-CLYC-EVENT-DATE-~a-POS" (string-upcase (constant-name (first spec)))) :keyword)
         (list :sense :pos :predicate predicate
               :required-pattern (list predicate :fully-bound :fully-bound)
               :required 'removal-clyc-event-date-relation-required
               :cost-expression '*clyc-core-module-cost*
               :completeness :grossly-incomplete
               :expand 'removal-clyc-event-date-relation-pos-expand
               :documentation "[Clyc] EXTENSION :event-dates. (<time relation> <thing> <thing>), from the dates of the two"
               :example "(#$startsAfterEndingOf <an event dated 2005> <an event dated 1999>)"))
        (inference-removal-module
         (intern (format nil "REMOVAL-CLYC-EVENT-DATE-~a-NEG" (string-upcase (constant-name (first spec)))) :keyword)
         (list :sense :neg :predicate predicate
               :required-pattern (list predicate :fully-bound :fully-bound)
               :required 'removal-clyc-event-date-relation-required
               :cost-expression '*clyc-core-module-cost*
               :completeness :grossly-incomplete
               :expand 'removal-clyc-event-date-relation-neg-expand
               :documentation "[Clyc] EXTENSION :event-dates. (#$not (<time relation> <thing> <thing>)), from the dates of the two"
               :example "(#$not (#$startsAfterEndingOf <an event dated 1999> <an event dated 2005>))"))))))

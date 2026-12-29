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
;;; Relations of time worked out from other relations of time, and relations
;;; of place from other relations of place. The engine is
;;; qualitative-network.lisp; this file ties it to the knowledge base. There
;;; is a domain for each calculus: time with Allen's intervals, space with
;;; the regions of RCC-8. What follows describes time; space is the same with
;;; other predicates and no calendar.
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

(defparameter *clyc-qualitative-open-cost* 5
  "The cost of the module for one open argument.")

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

;; What each predicate of place says, in RCC-8, read from its #$comment:
;;   #$spatiallySubsumes SUPER SUB: the extent of SUB lies within that of SUPER
;;   #$spatiallyDisjoint: no region that both subsume (they may touch)
;;   #$spatiallyIntersects: the extents overlap; the KB makes it the negation
;;     of #$spatiallyDisjoint
;;   #$cospatial: exactly the same extent
;;   #$touches-Externally: directly touching, no spatial part in common
;;     (#$bordersOn is below it)
;;   #$properGeographicalSubRegions SUPER SUB: SUB wholly within SUPER and
;;     different from it. Not affirmed from a network: it also says that both
;;     are geographical regions.
;; #$touches is left out: it takes in contact through something thin and the
;; KB calls it reflexive, so it is no relation of RCC-8.
(defparameter *clyc-qualitative-region-specs*
  (list (list #$spatiallySubsumes '(:eq :tppi :ntppi) t)
        (list #$spatiallyDisjoint '(:dc :ec) t)
        (list #$spatiallyIntersects '(:po :tpp :ntpp :tppi :ntppi :eq) t)
        (list #$cospatial '(:eq) t)
        (list #$touches-Externally '(:ec) t)
        (list #$properGeographicalSubRegions '(:tppi :ntppi) nil))
  "Predicate, the RCC-8 relations of its first argument to its second, and
whether the predicate may be affirmed when the network leaves only those.")

;; Compass directions, on two axes (see qualitative-network.lisp): north of
;; is due north, northeast of anywhere in the quarter between north and east.
;; South, west, southeast and southwest are the converses; the links that say
;; so are facts of this group (kb-extensions/qualitative.lisp).
;; #$fartherNorthThan is "farther north", whatever the place east-west.
(defparameter *clyc-qualitative-compass-specs*
  (list (list #$northOf '(:n) t)
        (list #$southOf '(:s) t)
        (list #$eastOf '(:e) t)
        (list #$westOf '(:w) t)
        (list #$northeastOf '(:ne) t)
        (list #$northwestOf '(:nw) t)
        (list #$southeastOf '(:se) t)
        (list #$southwestOf '(:sw) t)
        (list #$fartherNorthThan '(:n :ne :nw) t))
  "Predicate, the compass relations of its first argument as seen from its
second, and whether it may be affirmed when the network leaves only those.")

(defstruct (clyc-qualitative-domain (:conc-name cqd-))
  name
  calculus-function        ; gives the calculus
  own-function             ; gives a list of (PREDICATE MASK AFFIRM?)
  alone-function           ; gives the predicates whose specs have their mask alone
  calendar?                ; calendar intervals are related by the calendar
  (masks nil)              ; predicate -> mask, specs included; made on first use
  (own nil))               ; predicate -> (MASK AFFIRM?) for those with a set of their own

(defun clyc-qualitative-time-own ()
  (append (loop for (predicate condition) in *clyc-event-date-relation-specs*
                collect (list predicate (clyc-allen-mask-for-condition condition) t))
          (loop for (predicate condition) in *clyc-qualitative-date-conditions*
                collect (list predicate (clyc-allen-mask-for-condition condition) nil))))

(defun clyc-qualitative-region-own ()
  (loop for (predicate names affirm?) in *clyc-qualitative-region-specs*
        collect (list predicate (qcalc-mask (rcc8-calculus) names) affirm?)))

(defun clyc-qualitative-compass-own ()
  (loop for (predicate names affirm?) in *clyc-qualitative-compass-specs*
        collect (list predicate (qcalc-mask (compass-calculus) names) affirm?)))

(defparameter *clyc-qualitative-domains*
  (list (make-clyc-qualitative-domain
         :name :time :calculus-function 'allen-calculus
         :own-function 'clyc-qualitative-time-own
         ;; the date predicates and what is below them have the date
         ;; conditions alone: the KB also puts #$startingDate under
         ;; #$startsDuring, whose condition leaves out a thing that starts
         ;; with the date's first second
         :alone-function (lambda () (mapcar #'first *clyc-qualitative-date-conditions*))
         :calendar? t)
        (make-clyc-qualitative-domain
         :name :space :calculus-function 'rcc8-calculus
         :own-function 'clyc-qualitative-region-own
         :alone-function (constantly nil)
         :calendar? nil)
        (make-clyc-qualitative-domain
         :name :compass :calculus-function 'compass-calculus
         :own-function 'clyc-qualitative-compass-own
         :alone-function (constantly nil)
         :calendar? nil)))

(defun cqd-calculus (domain)
  (funcall (cqd-calculus-function domain)))

(defun clyc-qualitative-spread (calculus table predicate mask)
  "Into TABLE: MASK for PREDICATE and every spec-predicate, its converse for every spec-inverse."
  (let ((universal (qcalc-universal calculus))
        (converse (qcalc-inverse calculus mask)))
    (dolist (spec (cons predicate (ignore-errors (all-spec-predicates predicate #$EverythingPSC))))
      (when (fort-p spec)
        (setf (gethash spec table) (logand (gethash spec table universal) mask))))
    (dolist (spec (ignore-errors (all-spec-inverses predicate #$EverythingPSC)))
      (when (fort-p spec)
        (setf (gethash spec table) (logand (gethash spec table universal) converse))))))

(defun cqd-ensure-tables (domain)
  "Make the tables of DOMAIN on first use (they need the KB)."
  (unless (cqd-masks domain)
    (let* ((calculus (cqd-calculus domain))
           (table (make-hash-table :test #'eq))
           (own-table (make-hash-table :test #'eq))
           (own (funcall (cqd-own-function domain)))
           (alone (funcall (cqd-alone-function domain))))
      ;; a spec-predicate says at least what each predicate above it says
      (loop for (predicate mask) in own
            do (clyc-qualitative-spread calculus table predicate mask))
      ;; a predicate with a set of its own has exactly that
      (loop for (predicate mask affirm?) in own
            do (setf (gethash predicate table) mask
                     (gethash predicate own-table) (list mask affirm?)))
      ;; and the specs of some have that predicate's set alone
      (let ((alone-table (make-hash-table :test #'eq)))
        (dolist (predicate alone)
          (clyc-qualitative-spread calculus alone-table predicate (second (assoc predicate own))))
        (maphash (lambda (spec mask) (setf (gethash spec table) mask)) alone-table))
      (setf (cqd-own domain) own-table
            (cqd-masks domain) table)))
  domain)

(defun clyc-qualitative-predicate-mask (domain predicate)
  (and (fort-p predicate)
       (gethash predicate (cqd-masks (cqd-ensure-tables domain)))))

(defun clyc-qualitative-question-domain (predicate)
  "Three values for a predicate that can be asked about: its domain, its set
of base relations, and whether it may be affirmed. NIL for any other."
  (dolist (domain *clyc-qualitative-domains*)
    (let ((entry (gethash predicate (cqd-own (cqd-ensure-tables domain)))))
      (when entry
        (return (values domain (first entry) (second entry)))))))

;;; Collecting the network

(defun clyc-qualitative-calendar-term? (thing)
  (and (ignore-errors (time-interval-bounds thing)) t))

(defun clyc-qualitative-facts (domain thing)
  "The facts of DOMAIN in the relevant microtheories that have THING as first
or second argument: a list of (ASSERTION ARG1 ARG2 MASK)."
  (let ((result nil)
        (term (or (and (consp thing) (find-nart thing)) thing)))
    (when (indexed-term-p term)
      (dolist (argnum '(1 2))
        (dolist (predicate (ignore-errors (key-gaf-arg-index term argnum)))
          (let ((mask (clyc-qualitative-predicate-mask domain predicate)))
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

(defun clyc-qualitative-collect (domain thing-1 thing-2)
  "The narrowed network of DOMAIN around THING-1 and THING-2 from the facts of
the relevant microtheories, or NIL when it would pass the cap."
  (let* ((calculus (cqd-calculus domain))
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
               (if (and (cqd-calendar? domain) (clyc-qualitative-calendar-term? thing))
                   ;; a date is tied to the other dates and is not gone on from
                   (push thing calendar-terms)
                   (loop for (assertion arg1 arg2 mask) in (clyc-qualitative-facts domain thing)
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
  "Problem store -> table of (DOMAIN-NAME THING-1 THING-2 MT) -> (MASK . SUPPORTS) or :NONE.")

(defun clyc-qualitative-relation (domain thing-1 thing-2 &optional (mt *mt*))
  "Two values: the mask of the base relations of DOMAIN still possible between
THING-1 and THING-2, and the facts that narrowed it. NIL when there is no
network for them (too large, or contradictory facts) or nothing is known."
  (let* ((store (ignore-errors (currently-active-problem-store)))
         (table (and store
                     (or (gethash store *clyc-qualitative-answers*)
                         (setf (gethash store *clyc-qualitative-answers*)
                               (make-hash-table :test #'equal)))))
         (key (list (cqd-name domain) thing-1 thing-2 mt))
         (known (and table (gethash key table))))
    (cond ((eq known :none) nil)
          (known (values (car known) (cdr known)))
          (t
           (let* ((network (clyc-qualitative-collect domain thing-1 thing-2))
                  (result
                    (and network
                         (qnet-consistent? network)
                         (multiple-value-bind (mask supports) (qnet-ask network thing-1 thing-2)
                           (and (/= mask (qcalc-universal (cqd-calculus domain)))
                                (cons mask supports))))))
             (when table
               (setf (gethash key table) (or result :none)))
             (and result (values (car result) (cdr result))))))))

(defun clyc-qualitative-relation-value (asent &optional (mt *mt*))
  "Two values: :TRUE, :FALSE or :UNKNOWN for the relation ASENT, and the facts
that say so. NIL when the question is not of this kind."
  (multiple-value-bind (domain wanted affirm?)
      (clyc-qualitative-question-domain (atomic-sentence-predicate asent))
    (when (and domain (= 2 (length (atomic-sentence-args asent))))
      (let ((thing-1 (nart-expand (atomic-sentence-arg1 asent)))
            (thing-2 (nart-expand (atomic-sentence-arg2 asent))))
        (unless (or (equal thing-1 thing-2)
                    (and (cqd-calendar? domain)
                         (clyc-qualitative-calendar-term? thing-1)
                         (clyc-qualitative-calendar-term? thing-2)))
          (multiple-value-bind (mask supports) (clyc-qualitative-relation domain thing-1 thing-2 mt)
            (when mask
              (values (cond ((and affirm? (zerop (logandc2 mask wanted))) :true)
                            ((not (logtest mask wanted)) :false)
                            (t :unknown))
                      supports))))))))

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

;;; One open argument: (<relation> ?X THING) or (<relation> THING ?X). The
;;; network around THING is collected, and every other thing in it whose
;;; relation to THING is left inside the predicate's set is an answer. Things
;;; that have no path of facts to THING are not in the network and are not
;;; answers; nothing is known of them.

(defun clyc-qualitative-open-answers (asent &optional (mt *mt*))
  "A list of (BINDINGS SUPPORTS) for ASENT, which has a variable as one
argument and a closed term as the other."
  (declare (ignorable mt))
  (multiple-value-bind (domain wanted affirm?)
      (clyc-qualitative-question-domain (atomic-sentence-predicate asent))
    (when (and domain affirm? (= 2 (length (atomic-sentence-args asent))))
      (let* ((arg1 (atomic-sentence-arg1 asent))
             (arg2 (atomic-sentence-arg2 asent))
             (variable-first? (variable-p arg1))
             (variable (if variable-first? arg1 arg2))
             (bound (nart-expand (if variable-first? arg2 arg1))))
        (when (and (variable-p variable)
                   (fully-bound-p bound)
                   (not (variable-p bound)))
          (let ((network (clyc-qualitative-collect domain bound bound))
                (result nil))
            (when (and network (qnet-consistent? network))
              (loop for thing across (qnet-things network)
                    do (unless (equal thing bound)
                         (multiple-value-bind (mask supports)
                             (if variable-first?
                                 (qnet-ask network thing bound)
                                 (qnet-ask network bound thing))
                           (when (and (plusp mask) (zerop (logandc2 mask wanted)))
                             (let* ((term (or (and (consp thing) (find-nart thing)) thing))
                                    (closed (if variable-first?
                                                (list (atomic-sentence-predicate asent) thing bound)
                                                (list (atomic-sentence-predicate asent) bound thing))))
                               ;; not what the lookup finds by itself
                               (when (equal supports (clyc-qualitative-supports-but supports closed))
                                 (push (list (list (cons variable term)) supports closed) result))))))))
            (nreverse result)))))))

(defun removal-clyc-qualitative-open-required (asent &optional sense)
  (declare (ignore sense))
  (and (clyc-extension-enabled? :qualitative)
       (let ((arg1 (atomic-sentence-arg1 asent))
             (arg2 (atomic-sentence-arg2 asent)))
         (or (and (variable-p arg1) (fully-bound-p arg2))
             (and (variable-p arg2) (fully-bound-p arg1))))
       t))

(defun removal-clyc-qualitative-open-expand (asent &optional sense)
  (declare (ignore sense))
  (loop for (v-bindings supports closed) in (clyc-qualitative-open-answers asent)
        do (removal-add-node (make-hl-support :opaque closed) v-bindings supports))
  nil)

(toplevel
  (dolist (predicate (append (mapcar #'first *clyc-event-date-relation-specs*)
                             (mapcar #'first (remove-if-not #'third *clyc-qualitative-region-specs*))
                             (mapcar #'first *clyc-qualitative-compass-specs*)))
    (inference-removal-module
     (intern (format nil "REMOVAL-CLYC-QUALITATIVE-~a-UNIFY" (string-upcase (constant-name predicate))) :keyword)
     (list :sense :pos :predicate predicate
           :required-pattern (list :or
                                   (list predicate :not-fully-bound :fully-bound)
                                   (list predicate :fully-bound :not-fully-bound))
           :required 'removal-clyc-qualitative-open-required
           :cost-expression '*clyc-qualitative-open-cost*
           :completeness :grossly-incomplete
           :expand 'removal-clyc-qualitative-open-expand
           :documentation "[Clyc] EXTENSION :qualitative. (<relation of time or place> <variable> <thing>) or the other way round: the things that the facts connect with the thing and that stand in the relation to it"
           :example "(#$startsAfterEndingOf ?X A), given (#$startsAfterEndingOf B A) and (#$temporallySubsumes B C): B by lookup, and C"))))

(toplevel
  (dolist (predicate (append (mapcar #'first *clyc-event-date-relation-specs*)
                             (mapcar #'first *clyc-qualitative-region-specs*)
                             (mapcar #'first *clyc-qualitative-compass-specs*)))
    (progn
      (inference-removal-module
       (intern (format nil "REMOVAL-CLYC-QUALITATIVE-~a-POS" (string-upcase (constant-name predicate))) :keyword)
       (list :sense :pos :predicate predicate
             :required-pattern (list predicate :fully-bound :fully-bound)
             :required 'removal-clyc-qualitative-time-pos-required
             :cost-expression '*clyc-qualitative-module-cost*
             :completeness :grossly-incomplete
             :expand 'removal-clyc-qualitative-time-pos-expand
             :documentation "[Clyc] EXTENSION :qualitative. (<relation of time or place> <thing> <thing>), from the other such relations of the two and of what they are related to"
             :example "(#$startsAfterEndingOf C A), given (#$startsAfterEndingOf B A) and (#$startsAfterEndingOf C B)"))
      (inference-removal-module
       (intern (format nil "REMOVAL-CLYC-QUALITATIVE-~a-NEG" (string-upcase (constant-name predicate))) :keyword)
       (list :sense :neg :predicate predicate
             :required-pattern (list predicate :fully-bound :fully-bound)
             :required 'removal-clyc-qualitative-time-neg-required
             :cost-expression '*clyc-qualitative-module-cost*
             :completeness :grossly-incomplete
             :expand 'removal-clyc-qualitative-time-neg-expand
             :documentation "[Clyc] EXTENSION :qualitative. (#$not (<relation of time or place> <thing> <thing>)), from the other such relations"
             :example "(#$not (#$temporallyIntersects C A)), given (#$startsAfterEndingOf B A) and (#$startsAfterEndingOf C B)")))))

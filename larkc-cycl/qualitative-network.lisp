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

;;; [Clyc] EXTENSION (group :qualitative). NEW; nothing here is ported.
;;;
;;; Qualitative constraint networks: the engine alone. It knows nothing of the
;;; knowledge base; clyc-qualitative.lisp ties it to Cyc's predicates.
;;;
;;; A calculus has a handful of base relations of which exactly one holds
;;; between any two things: Allen's thirteen between two intervals of time
;;; (Allen, "Maintaining knowledge about temporal intervals", 1983), the
;;; eight of RCC-8 between two regions (Randell, Cui and Cohn, 1992). What is
;;; known about a pair is the set of base relations still possible, held as
;;; a bit mask in a fixnum. A network keeps such a set for every pair of its
;;; things and narrows them by composing neighbours until nothing changes
;;; (path consistency): if A stands to B in one of R1 and B to C in one of
;;; R2, then A stands to C in one of the compositions.
;;;
;;; What comes out is sound: a base relation is struck out only when it
;;; cannot hold. For Allen's full algebra it is not complete (some networks
;;; are left with a relation that no placing of all the intervals allows), so
;;; a set is an upper bound: "the relation is one of these" can be trusted,
;;; and so can "it is none of the others".
;;;
;;; The interval table is not typed in. It is worked out from the definition
;;; of the relations by the ends of the intervals, over every placing of
;;; three intervals on a small grid, and checked against the laws a
;;; composition table must obey.

(defstruct (qualitative-calculus (:conc-name qcalc-))
  name
  (relations #() :type simple-vector)   ; names of the base relations, by number
  (identity 0 :type fixnum)             ; the number of the relation of a thing to itself
  (inverses #() :type simple-vector)    ; number -> number of the converse
  (compositions nil)                    ; (aref c i j): mask of what i then j allows
  (universal 0 :type fixnum))

(defun qcalc-size (calculus)
  (length (qcalc-relations calculus)))

(defun qcalc-relation-number (calculus name)
  (or (position name (qcalc-relations calculus))
      (error "~a is no base relation of ~a" name (qcalc-name calculus))))

(defun qcalc-mask (calculus names)
  "The mask of the base relations named in NAMES (one name or a list)."
  (let ((mask 0))
    (dolist (name (if (listp names) names (list names)) mask)
      (setf mask (logior mask (ash 1 (qcalc-relation-number calculus name)))))))

(defun qcalc-names (calculus mask)
  "The names of the base relations in MASK."
  (loop for number from 0 below (qcalc-size calculus)
        when (logbitp number mask)
          collect (svref (qcalc-relations calculus) number)))

(defun qcalc-inverse (calculus mask)
  "The set of converses of the relations in MASK."
  (let ((result 0)
        (inverses (qcalc-inverses calculus)))
    (dotimes (number (qcalc-size calculus) result)
      (when (logbitp number mask)
        (setf result (logior result (ash 1 (svref inverses number))))))))

(defun qcalc-compose (calculus mask-1 mask-2)
  "What can hold between A and C when one of MASK-1 holds between A and B and
one of MASK-2 between B and C."
  (let ((universal (qcalc-universal calculus)))
    (if (or (= mask-1 universal) (= mask-2 universal))
        (if (or (zerop mask-1) (zerop mask-2)) 0 universal)
        (let ((result 0)
              (table (qcalc-compositions calculus))
              (size (qcalc-size calculus)))
          (dotimes (i size result)
            (when (logbitp i mask-1)
              (dotimes (j size)
                (when (logbitp j mask-2)
                  (setf result (logior result (aref table i j)))))))))))

(defun make-calculus-from-model (name relations things classify)
  "A calculus worked out from a model: THINGS is a list of concrete things and
CLASSIFY a function of two of them that gives the name of the base relation
between them. The table holds, for each pair of relations, every relation
seen between A and C over all A, B, C of THINGS; so THINGS must be rich
enough to show every case."
  (let* ((relations (coerce relations 'simple-vector))
         (size (length relations))
         (table (make-array (list size size) :element-type 'fixnum :initial-element 0))
         (inverses (make-array size :initial-element nil))
         (things (coerce things 'simple-vector))
         (count (length things))
         (between (make-array (list count count) :element-type 'fixnum))
         (identity nil))
    (dotimes (a count)
      (dotimes (b count)
        (let ((number (position (funcall classify (svref things a) (svref things b)) relations)))
          (unless number
            (error "~a: no base relation for ~s and ~s" name (svref things a) (svref things b)))
          (setf (aref between a b) number))))
    (dotimes (a count)
      (let ((self (aref between a a)))
        (when (and identity (/= identity self))
          (error "~a: two relations of a thing to itself" name))
        (setf identity self))
      (dotimes (b count)
        (let ((there (aref between a b))
              (back (aref between b a)))
          (when (and (svref inverses there) (/= (svref inverses there) back))
            (error "~a: ~a has two converses" name (svref relations there)))
          (setf (svref inverses there) back))))
    (dotimes (a count)
      (dotimes (b count)
        (let ((first-step (aref between a b)))
          (dotimes (c count)
            (let ((second-step (aref between b c)))
              (setf (aref table first-step second-step)
                    (logior (aref table first-step second-step)
                            (ash 1 (aref between a c)))))))))
    (when (position nil inverses)
      (error "~a: the model does not show ~a" name
             (svref relations (position nil inverses))))
    (make-qualitative-calculus :name name :relations relations :identity identity
                               :inverses inverses :compositions table
                               :universal (1- (ash 1 size)))))

(defun check-calculus (calculus)
  "The laws a composition table must obey; a list of what fails, NIL when all
hold: the identity composed with R, either side, is R; the converse of the
converse is R; the converse of R1 then R2 is the converse of R2 then that of
R1; and no composition is empty."
  (let ((failures nil)
        (size (qcalc-size calculus))
        (identity (ash 1 (qcalc-identity calculus))))
    (dotimes (i size)
      (let ((r (ash 1 i)))
        (unless (= r (qcalc-compose calculus identity r))
          (push (list :identity-left (qcalc-names calculus r)) failures))
        (unless (= r (qcalc-compose calculus r identity))
          (push (list :identity-right (qcalc-names calculus r)) failures))
        (unless (= r (qcalc-inverse calculus (qcalc-inverse calculus r)))
          (push (list :converse-twice (qcalc-names calculus r)) failures))
        ;; R then its converse allows the identity
        (unless (logtest identity (qcalc-compose calculus r (qcalc-inverse calculus r)))
          (push (list :no-return (qcalc-names calculus r)) failures))
        (dotimes (j size)
          (let* ((s (ash 1 j))
                 (there (qcalc-compose calculus r s)))
            (when (zerop there)
              (push (list :empty (qcalc-names calculus r) (qcalc-names calculus s)) failures))
            (unless (= (qcalc-inverse calculus there)
                       (qcalc-compose calculus (qcalc-inverse calculus s) (qcalc-inverse calculus r)))
              (push (list :converse-of-composition (qcalc-names calculus r) (qcalc-names calculus s))
                    failures))))))
    (nreverse failures)))

;;; Allen's interval calculus. An interval is (START . END) with START < END.

(defparameter *allen-relation-names*
  '(:before :meets :overlaps :starts :during :finishes :equal
    :finished-by :contains :started-by :overlapped-by :met-by :after))

(defun allen-relation (a b)
  "The base relation of the interval A to the interval B, by their ends."
  (let ((s1 (car a)) (e1 (cdr a)) (s2 (car b)) (e2 (cdr b)))
    (cond ((< e1 s2) :before)
          ((= e1 s2) :meets)
          ((> s1 e2) :after)
          ((= s1 e2) :met-by)
          ((and (= s1 s2) (= e1 e2)) :equal)
          ((= s1 s2) (if (< e1 e2) :starts :started-by))
          ((= e1 e2) (if (> s1 s2) :finishes :finished-by))
          ((and (> s1 s2) (< e1 e2)) :during)
          ((and (< s1 s2) (> e1 e2)) :contains)
          ((< s1 s2) :overlaps)
          (t :overlapped-by))))

(defun make-allen-calculus ()
  ;; three intervals have six ends: a grid of six points shows every case
  (make-calculus-from-model
   :allen *allen-relation-names*
   (loop for start from 0 below 6
         nconc (loop for end from (1+ start) below 6 collect (cons start end)))
   #'allen-relation))

(defvar *allen-calculus* nil)

(defun allen-calculus ()
  (or *allen-calculus* (setf *allen-calculus* (make-allen-calculus))))

;;; RCC-8, the eight relations between two regions (Randell, Cui and Cohn,
;;; "A spatial logic based on regions and connection", 1992):
;;;   :dc    apart                         :ec    touching from outside
;;;   :po    overlapping, neither in the other
;;;   :tpp   inside, reaching the edge     :ntpp  inside, away from the edge
;;;   :tppi, :ntppi  the converses         :eq    the same extent
;;; The model the table is worked out from: a region is a set of cells of a
;;; row of cells, closed, so that two regions with neighbouring cells touch.
;;; A set of cells need not be in one piece, and that matters: with single
;;; stretches only, two regions that each touch a third could never touch
;;; each other, and the table would wrongly strike that out. The table that
;;; comes out is compared with the published one in qualnet-test.lisp.
;;; A region is an integer, bit I for cell I.

(defparameter *rcc8-relation-names* '(:dc :ec :po :tpp :ntpp :tppi :ntppi :eq))

(defun rcc8-reaches-edge? (inner outer)
  "INNER being within OUTER: does a cell of INNER have a neighbour outside OUTER?"
  (or (logbitp 0 inner)
      (logtest (logior (ash inner 1) (ash inner -1)) (lognot outer))))

(defun rcc8-relation (a b)
  "The base relation of region A to region B."
  (cond ((= a b) :eq)
        ((not (logtest a b))
         (if (logtest a (logior (ash b 1) (ash b -1))) :ec :dc))
        ((zerop (logandc2 a b)) (if (rcc8-reaches-edge? a b) :tpp :ntpp))
        ((zerop (logandc2 b a)) (if (rcc8-reaches-edge? b a) :tppi :ntppi))
        (t :po)))

(defun make-rcc8-calculus (&optional (cells 6))
  (make-calculus-from-model
   :rcc8 *rcc8-relation-names*
   (loop for region from 1 below (ash 1 cells) collect region)
   #'rcc8-relation))

(defvar *rcc8-calculus* nil)

(defun rcc8-calculus ()
  (or *rcc8-calculus* (setf *rcc8-calculus* (make-rcc8-calculus))))

;;; Compass directions between two points, worked out on two axes (the
;;; projection-based directions of Frank, "Qualitative spatial reasoning
;;; about cardinal directions", 1991): north is "the same place east-west and
;;; farther north", northeast "farther north and farther east", and so on;
;;; nine relations with :eq. A point is (X . Y), X growing eastwards and Y
;;; northwards. It is an idealization: the frame is flat, so nothing is known
;;; here of going east around the globe and arriving from the west.

(defparameter *compass-relation-names* '(:n :ne :e :se :s :sw :w :nw :eq))

(defun compass-relation (a b)
  "Where the point A lies as seen from the point B."
  (let ((dx (- (car a) (car b)))
        (dy (- (cdr a) (cdr b))))
    (cond ((and (zerop dx) (zerop dy)) :eq)
          ((zerop dx) (if (plusp dy) :n :s))
          ((zerop dy) (if (plusp dx) :e :w))
          ((plusp dy) (if (plusp dx) :ne :nw))
          (t (if (plusp dx) :se :sw)))))

(defun make-compass-calculus ()
  ;; three points have three places on each axis: a grid of four by four
  (make-calculus-from-model
   :compass *compass-relation-names*
   (loop for x from 0 below 4 nconc (loop for y from 0 below 4 collect (cons x y)))
   #'compass-relation))

(defvar *compass-calculus* nil)

(defun compass-calculus ()
  (or *compass-calculus* (setf *compass-calculus* (make-compass-calculus))))

;;; Networks

(defstruct (qualitative-network (:conc-name qnet-))
  calculus
  (things (make-array 8 :adjustable t :fill-pointer 0))   ; number -> the thing
  (numbers (make-hash-table :test #'equal))               ; the thing -> number
  (relation-table (make-hash-table :test #'eql))          ; pair key -> mask (absent: universal)
  (support-table (make-hash-table :test #'eql))           ; pair key -> list of what narrowed it
  (consistent? t))

(defconstant +qnet-key-shift+ 20)

(declaim (inline qnet-key))
(defun qnet-key (i j)
  (logior (ash i +qnet-key-shift+) j))

(defun new-qualitative-network (calculus)
  (make-qualitative-network :calculus calculus))

(defun qnet-size (network)
  (length (qnet-things network)))

(defun qnet-thing-number (network thing &optional (add? t))
  "The number of THING in NETWORK; added when it is new and ADD? is true."
  (or (gethash thing (qnet-numbers network))
      (and add?
           (let ((number (vector-push-extend thing (qnet-things network))))
             (setf (gethash thing (qnet-numbers network)) number)
             number))))

(defun qnet-relation (network i j)
  "The mask of what is still possible between things number I and J."
  (cond ((= i j) (ash 1 (qcalc-identity (qnet-calculus network))))
        ((gethash (qnet-key i j) (qnet-relation-table network)))
        (t (qcalc-universal (qnet-calculus network)))))

(defun qnet-supports (network i j)
  (if (< i j)
      (gethash (qnet-key i j) (qnet-support-table network))
      (gethash (qnet-key j i) (qnet-support-table network))))

(defun qnet-set (network i j mask supports)
  "Store MASK for I and J, and its converse for J and I."
  (let ((calculus (qnet-calculus network)))
    (setf (gethash (qnet-key i j) (qnet-relation-table network)) mask
          (gethash (qnet-key j i) (qnet-relation-table network)) (qcalc-inverse calculus mask))
    (setf (gethash (if (< i j) (qnet-key i j) (qnet-key j i)) (qnet-support-table network)) supports)
    (when (zerop mask)
      (setf (qnet-consistent? network) nil))
    mask))

(defun qnet-narrow (network i j mask supports)
  "Intersect what is known of I and J with MASK. T when that changed it."
  (let* ((old (qnet-relation network i j))
         (new (logand old mask)))
    (unless (or (= new old) (= i j))
      (qnet-set network i j new
                (union (qnet-supports network i j) supports :test #'equal))
      t)))

(defun qnet-propagate (network &optional pairs)
  "Narrow the network until nothing changes, starting from PAIRS, a list of
(I . J) that have changed (all pairs when NIL). Returns T when the network is
still consistent, NIL when some pair has no relation left."
  (let ((calculus (qnet-calculus network))
        (size (qnet-size network))
        (queue pairs))
    (unless queue
      (dotimes (i size)
        (loop for j from (1+ i) below size
              do (when (gethash (qnet-key i j) (qnet-relation-table network))
                   (push (cons i j) queue)))))
    (loop while (and queue (qnet-consistent? network))
          do (destructuring-bind (i . j) (pop queue)
               (let ((between (qnet-relation network i j)))
                 (dotimes (k size)
                   (unless (or (= k i) (= k j))
                     ;; I to K by way of J
                     (let ((onward (qnet-relation network j k)))
                       (when (qnet-narrow network i k
                                          (qcalc-compose calculus between onward)
                                          (union (qnet-supports network i j)
                                                 (qnet-supports network j k) :test #'equal))
                         (push (cons i k) queue)))
                     ;; K to J by way of I
                     (let ((before (qnet-relation network k i)))
                       (when (qnet-narrow network k j
                                          (qcalc-compose calculus before between)
                                          (union (qnet-supports network k i)
                                                 (qnet-supports network i j) :test #'equal))
                         (push (cons k j) queue))))))))
    (qnet-consistent? network)))

(defun qnet-assert (network thing-1 thing-2 mask &optional support)
  "State that one of MASK holds between THING-1 and THING-2, and narrow the
network. Returns T when the network is still consistent."
  (let ((i (qnet-thing-number network thing-1))
        (j (qnet-thing-number network thing-2)))
    (if (= i j)
        (progn
          (unless (logbitp (qcalc-identity (qnet-calculus network)) mask)
            (setf (qnet-consistent? network) nil))
          (qnet-consistent? network))
        (if (qnet-narrow network i j mask (and support (list support)))
            (qnet-propagate network (list (cons i j)))
            (qnet-consistent? network)))))

(defun qnet-ask (network thing-1 thing-2)
  "Two values: the mask of what is still possible between THING-1 and THING-2
(the universal one when either is not in the network), and what narrowed it."
  (let ((i (qnet-thing-number network thing-1 nil))
        (j (qnet-thing-number network thing-2 nil)))
    (if (and i j)
        (values (qnet-relation network i j) (qnet-supports network i j))
        (values (qcalc-universal (qnet-calculus network)) nil))))

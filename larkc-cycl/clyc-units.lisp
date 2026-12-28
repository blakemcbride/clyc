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

;;; [Clyc] EXTENSION (group :units). NEW; nothing here is ported, and nothing
;;; here answers unless the group is on (clyc-extensions.lisp).
;;;
;;; Cyc converts between two units when #$unitMultiplicationFactor facts
;;; connect them, and OpenCyc has such facts for durations and percent only.
;;; The group adds two things. The facts for length, mass, area, volume,
;;; speed, energy, pressure and more are in kb-extensions/units.lisp. This
;;; file adds what follows from the way a unit is written, so that it need
;;; not be listed for every unit:
;;;
;;;   (#$Kilo U), (#$Milli U) and the other metric prefixes: a power of ten
;;;     times U;
;;;   (#$PerFn A B) against (#$PerFn C D): the factor from A to C divided by
;;;     the factor from B to D;
;;;   (#$UnitProductFn A B) against (#$UnitProductFn C D): the product.
;;;
;;; A factor is found from FROM to TO when some unit the facts connect FROM
;;; with and some unit they connect TO with are related in one of those ways.
;;; Factors are exact rationals all the way; unlike units (metres and grams)
;;; have no factor.

(defparameter *clyc-unit-prefix-exponents*
  '(("Yotta" . 24) ("Zetta" . 21) ("Exa" . 18) ("Peta" . 15) ("Tera" . 12)
    ("Giga" . 9) ("Mega" . 6) ("Kilo" . 3) ("Hecto" . 2) ("Deka" . 1)
    ("Deci" . -1) ("Centi" . -2) ("Milli" . -3) ("Micro" . -6) ("Nano" . -9)
    ("Pico" . -12) ("Femto" . -15) ("Atto" . -18) ("Zepto" . -21) ("Yocto" . -24))
  "The metric prefixes of the KB (the instances of #$MetricUnitPrefix) by name, each with its power of ten.")

(defun clyc-unit-prefix-exponent (object)
  "The power of ten of the metric prefix OBJECT, or NIL."
  (and (constant-p object)
       (cdr (assoc (constant-name object) *clyc-unit-prefix-exponents* :test #'string=))))

(defun clyc-prefixed-unit-p (unit)
  (and (consp unit) (consp (cdr unit)) (null (cddr unit))
       (clyc-unit-prefix-exponent (car unit))
       t))

(defun clyc-compound-unit-p (unit)
  "T for a unit written with a prefix or as a product: (#$Kilo #$Meter)."
  (and (consp unit)
       (or (and (clyc-prefixed-unit-p unit)
                (or (clyc-compound-unit-p (second unit))
                    (and (fort-p (second unit))
                         (isa-in-any-mt? (second unit) #$UnitOfMeasure))))
           (and (eq (car unit) #$UnitProductFn) (= (length unit) 3)))
       t))

(defvar *clyc-unit-factor-cache* nil
  "While a factor is worked out: (FROM . TO) to its factor, :NONE, or :WORKING.")

(defun clyc-unit-structural-step (unit other)
  "The number of OTHER in one UNIT as far as the way the two are written says, or NIL."
  (cond ((equal unit other) 1)
        ((clyc-prefixed-unit-p unit)
         (let ((factor (clyc-unit-factor (second unit) other)))
           (and factor (* (expt 10 (clyc-unit-prefix-exponent (car unit))) factor))))
        ((clyc-prefixed-unit-p other)
         (let ((factor (clyc-unit-factor unit (second other))))
           (and factor (/ factor (expt 10 (clyc-unit-prefix-exponent (car other)))))))
        ((and (consp unit) (consp other)
              (eq (car unit) #$PerFn) (eq (car other) #$PerFn)
              (= (length unit) 3) (= (length other) 3))
         (let ((above (clyc-unit-factor (second unit) (second other)))
               (below (and (not (equal (third unit) (third other)))
                           (clyc-unit-factor (third unit) (third other)))))
           (cond ((null above) nil)
                 ((equal (third unit) (third other)) above)
                 (below (/ above below)))))
        ((and (consp unit) (consp other)
              (eq (car unit) #$UnitProductFn) (eq (car other) #$UnitProductFn)
              (= (length unit) 3) (= (length other) 3))
         (flet ((both (a b c d)
                  (let ((first-factor (clyc-unit-factor a c)))
                    (and first-factor
                         (let ((second-factor (clyc-unit-factor b d)))
                           (and second-factor (* first-factor second-factor)))))))
           (or (both (second unit) (third unit) (second other) (third other))
               (both (second unit) (third unit) (third other) (second other)))))))

(defun clyc-unit-factor (from to)
  "The number of TO in one FROM, from the facts and the way units are written;
NIL when there is none. Called while *CLYC-UNIT-FACTOR-CACHE* is bound."
  (let ((from (nart-expand from))
        (to (nart-expand to)))
    (if (equal from to)
        1
        (let* ((key (cons from to))
               (known (gethash key *clyc-unit-factor-cache*)))
          (cond ((eq known :none) nil)
                ((eq known :working) nil)
                (known known)
                (t
                 (setf (gethash key *clyc-unit-factor-cache*) :working)
                 (let ((result nil)
                       (near (unit-conversion-reachable from))
                       (far (unit-conversion-reachable to)))
                   (loop for (unit . factor) in near
                         until result
                         do (loop for (other . back) in far
                                  until result
                                  ;; one FROM is FACTOR UNITs, one TO is BACK OTHERs
                                  do (let ((step (clyc-unit-structural-step unit other)))
                                       (when step
                                         (setf result (/ (* factor step) back))))))
                   (setf (gethash key *clyc-unit-factor-cache*) (or result :none))
                   result)))))))

(defun clyc-unit-structural-factor (from to)
  "The number of TO in one FROM where the facts alone do not connect them."
  (if *clyc-unit-factor-cache*
      (clyc-unit-factor from to)
      (let ((*clyc-unit-factor-cache* (make-hash-table :test #'equal)))
        (clyc-unit-factor from to))))

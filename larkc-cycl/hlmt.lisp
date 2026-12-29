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

(defvar *hlmts-supported?* t
  "[Cyc] Whether we allow non-atomic unreified MTs.")

(defun* hlmts-supported? () (:inline t)
  *hlmts-supported?*)

(defun disable-hlmts ()
  (setf *hlmts-supported?* nil))

(deflexical *default-monad-mt* #$UniversalVocabularyMt)
(deflexical *default-temporal-mt-time-parameter* #$Null-TimeParameter)
(deflexical *default-atemporal-time-parameter* #$Null-TimeParameter)
(deflexical *default-atemporal-genlmt-time-parameter* #$TimePoint)
(deflexical *default-atemporal-specmt-time-parameter* #$Null-TimeParameter)
(deflexical *default-mt-time-interval* #$Always-TimeInterval)
(deflexical *default-mt-time-parameter* #$Null-TimeParameter)
(deflexical *mt-space-function* #$MtSpace)
(deflexical *temporal-dimension-functions* (list #$MtTimeWithGranularityDimFn
                                                 #$MtTimeDimFn))
(deflexical *mt-dimension-types* (list :monad
                                       :time)
  "[Cyc] The identifiers used to specify different types of slices of MT space. This is an ordered list, and describes the canonical ordering of dimensions.")

(deflexical *mt-dimension-functions* (list #$MtDim
                                           #$MtTimeDimFn
                                           #$MtTimeWithGranularityDimFn)
  "[Cyc] The functions which carve out slices of MT space.")
  
(deflexical *context-space-functions* (cons *mt-space-function*
                                            *mt-dimension-functions*)
  "[Cyc] The functions which are valid arg0s for a HLMT.")

(deflexical *anytime-psc* #$AnytimePSC)
(deflexical *anytime-during-psc-fn* #$AnytimeDuringPSCFn)

(deflexical *unindexed-hlmt-syntax-constants* (list #$MtSpace
                                                    #$MtDim
                                                    #$MtTimeDimFn
                                                    #$MtTimeWithGranularityDimFn
                                                    #$mtTimeIndex
                                                    #$mtTimeParameter
                                                    #$mtMonad
                                                    #$Always-TimeInterval
                                                    #$Null-TimeParameter
                                                    #$TimePoint)
  "[Cyc] Constants which are part of HLMT syntax and which therefore are not fully indexed, for pragmatic reasons.")

(defun* possibly-mt-p (object) (:inline t)
  (possibly-hlmt-p object))

(defun* possibly-hlmt-p (object) (:inline t)
  (or (possibly-fo-naut-p object)
      (hlmt-p object)))

(defun* fort-or-chlmt-p (object) (:inline t)
  "[Cyc] Whether OBJECT is a fort-p or closed-hlmt-p."
  (or (fort-p object)
      (closed-hlmt-p object)))

(defun* chlmt-p (object) (:inline t)
  "[Cyc] Shorthand for closed-hlmt-p."
  (closed-hlmt-p object))

(defun* closed-hlmt-p (object) (:inline t)
  "[Cyc] Return T iff OBJECT is an HLMT, and is closed."
  (ret (cand (hlmt-p object)
             (cycl-ground-expression-p object))))

(defun hlmt-p (object)
  "[Cyc] Returns T if OBJECT might be an HLMT, that is, an HL representation of a microtheory. Hence it must be closed.
NOTE: Returns true iff OBJECT actually is an HLMT."
  (if *hlmts-supported?*
      (hlmt-p-time object)
      (hlmt-p-no-time object)))

;; [Clyc] Called above and never defined. RECONSTRUCTED: a microtheory
;; constant or reified term, or a closed microtheory expression.
(defun hlmt-p-time (object)
  (or (valid-fort? object)
      (and (consp object)
           (hlmt-naut-p object)
           (closed? object)
           t)))

(defun hlmt-p-no-time (object)
  (or (valid-fort? object)
      (mt-union-naut-p object)))

(defun possibly-hlmt-naut-p (object)
  (when (possibly-naut-p object)
    (let ((functor (naut-functor object)))
      ;; [Clyc] the two stripped tests (12260, 12249)
      (or (eq functor *mt-space-function*)
          (mt-union-function-p functor)
          (mt-dimension-function-p functor)))))

;; [Clyc] Helpers for the stripped dimension code below: the kind of HLMT
;; dimension a term is, and the test for a dimension function.
(defun mt-dimension-function-p (object)
  (and (or (member object *mt-dimension-functions*)
           (member object *temporal-dimension-functions*))
       t))

(defun mt-dimension-naut-p (object)
  (and (possibly-naut-p object)
       (mt-dimension-function-p (naut-functor object))))

(defun hlmt-dimension-type (object)
  "One of :MONAD, :TIME or :UNKNOWN for a term that is one dimension of an HLMT."
  (cond ((monad-mt-p object) :monad)
        ((and (possibly-naut-p object)
              (member (naut-functor object) *temporal-dimension-functions*))
         :time)
        ((or (anytime-psc-p object) (anytime-during-psc-fn-naut-p object)) :time)
        (t :unknown)))

(defun hlmt-naut-p (object)
  (and (possibly-hlmt-naut-p object)
       (or (mt-space-naut-p object)
           (mt-dimension-naut-p object) ; [Clyc] was stripped (12292)
           (mt-union-naut-p object)
           (anytime-during-psc-fn-naut-p object))))

(defun mt-space-naut-p (object)
  (and (possibly-naut-p object)
       (eq (naut-functor object) *mt-space-function*))) ; [Clyc] was stripped (12303)

(defun mt-union-naut-p (object)
  (and (possibly-naut-p object)
       (mt-union-function-p (naut-functor object))))

(defun* mt-union-function-p (object) (:inline t)
  (eq object #$MtUnionFn))

(defun hlmt? (object)
  "[Cyc] Like HLMT-P but also does fort-types checks that the relevant bits have fort-types of microtheories, and arity checks on all the dimensions."
  (and (cycl-represented-term-p object)
       (hlmt?-int object)))

(defun hlmt?-int (object)
  (if *hlmts-supported?*
      ;; [Clyc] was (missing-larkc 12280). RECONSTRUCTED after the no-time
      ;; version below: the microtheory proper must be one.
      (and (hlmt-p object)
           (or (fort-p object)
               (let ((monad (ignore-errors (hlmt-monad-mt object))))
                 (or (not (fort-p monad)) (and (monad-mt? monad) t)))))
      (hlmt?-no-time object)))

(defun hlmt?-no-time (object)
  (and (hlmt-p object)
       (or (monad-mt? object)
           (mt-union-naut? object))))

;; [Clyc] NEW: the microtheories of an (#$MtUnionFn MT1 MT2 ...) term. It
;; stands for eight stripped calls (12311, 12313, 12315 to 12319, 12338),
;; without which no question could be asked in a union of microtheories;
;; the server answers such a question with what any of them sees.
(defun mt-union-mts (mt-union-naut)
  (rest mt-union-naut))

(defun mt-union-naut? (object)
  (and (possibly-naut-p object)
       (mt-union-function-p (naut-functor object))
       (every #'monad-mt? (mt-union-mts object))
       t))

(defun hlmt-equal (object0 object1)
  "[Cyc] Return whether OBJECT0 is equal to OBJECT1."
  (if *hlmts-supported?*
      (equal object0 object1)
      (eq object0 object1)))

(defun hlmt-equal? (object0 object1)
  "[Cyc] Return whether OBJECT0 is equal to OBJECT1 insofar as all of their dimensions are equal.  What constitutes equality for a given dimension is dependent on that dimension."
  (cond
    ((hlmt-equal object0 object1) t)
    ((and (monad-mt-p object0)
          (monad-mt-p object1))
     nil)
    ;; [Clyc] was (missing-larkc 12276): at least one of the two has
    ;; dimensions beyond its microtheory, as (#$MtSpace M (#$MtTimeDimFn ...))
    ;; has. RECONSTRUCTED from the docstring: the microtheories are the same
    ;; and so are the other dimensions, in any order. Listing the assertions
    ;; of a term that has one in such a microtheory failed here.
    (t (flet ((other-dimensions (object)
                (if (and (consp object) (listp (cdr (last object))))
                    (remove (ignore-errors (hlmt-monad-mt object)) (rest object) :test #'equal)
                    nil)))
         (and (equal (ignore-errors (hlmt-monad-mt object0))
                     (ignore-errors (hlmt-monad-mt object1)))
              (null (set-exclusive-or (other-dimensions object0) (other-dimensions object1)
                                      :test #'equal)))))))

(defun get-hlmt-dimension (dim hlmt)
  "[Cyc] Returns the dimension of HLMT specified by DIM."
  (let ((mt nil)
        (found? nil))
    (cond
      ((monad-mt-p hlmt)
       (unless found?
         (let ((dim-var :monad)
               (mt-var hlmt))
           (when (eq dim dim-var)
             (setf mt mt-var)
             (setf found? t)))))
      ((mt-dimension-naut-p hlmt) ; [Clyc] was stripped (12293, 12289)
       (unless found?
         (let ((dim-var (hlmt-dimension-type hlmt))
               (mt-var hlmt))
           (when (eq dim dim-var)
             (setf mt mt-var)
             (setf found? t)))))
      ((mt-space-naut-p hlmt)
       (let ((args (nat-args hlmt))) ; [Clyc] was stripped (29822)
         (unless found?
           (dolist (arg args)
             (when found? (return))
             (let ((dim-var (hlmt-dimension-type arg)) ; [Clyc] was stripped (12297)
                   (mt-var arg))
               (when (eq dim dim-var)
                 (setf mt mt-var)
                 (setf found? t)))))))
      ((or (anytime-psc-p hlmt) (anytime-during-psc-fn-naut-p hlmt))
       (unless found?
         (let ((dim-var :time)
               (mt-var hlmt))
           (when (eq dim dim-var)
             (setf mt mt-var)
             (setf found? t)))))
      ;; [Clyc] was (missing-larkc 12255), a test for a monad microtheory;
      ;; a term or function term left at this point is taken for one
      ((or (fort-p hlmt) (consp hlmt))
       (unless found?
         (let ((dim-var :monad)
               (mt-var hlmt))
           (when (eq dim dim-var)
             (setf mt mt-var)
             (setf found? t)))))
      (t
       (unless found?
         (let ((dim-var :unknown)
               (mt-var hlmt))
           (when (eq dim dim-var)
             (setf mt mt-var)
             (setf found? t))))))
    mt))

(defun reduce-hlmt (hlmt &optional (minimize-mt-union-mts? t))
  "[Cyc] Removes default values from HLMT, for more compact storage.
NOTE: Result is destructible."
  (block nil
    (setf hlmt (transform-mt-union-nauts hlmt minimize-mt-union-mts?))
    (let ((monad (hlmt-monad-mt hlmt)))
      (when (any-or-all-mts-relevant-to-mt? monad)
        (return monad))
      (when (eq monad hlmt)
        (return hlmt)))
    ;; [Clyc] The rest of this function, which dropped the dimensions of
    ;; HLMT that have their default values, was stripped (missing-larkc
    ;; 12270 to 12337). Left stripped, nothing could be asserted in such a
    ;; microtheory. RECONSTRUCTED 2026-12-29 from what the server stores
    ;; (steps test mtforms): see CLYC-REDUCE-MT-SPACE.
    (if (and (consp hlmt) (proper-list-p hlmt) (eq (first hlmt) #$MtSpace))
        (clyc-reduce-mt-space hlmt)
        hlmt)))

;; [Clyc] What the server makes of an (#$MtSpace ...) term, asked by asserting
;; in ten spellings and reading back where the fact is (steps test mtforms):
;; an #$MtSpace inside another is opened up; a time given with the
;; granularity #$Null-TimeParameter is the plain (#$MtTimeDimFn T); a part
;; given twice counts once; the plain time dimension of
;; #$Always-TimeInterval says nothing and is dropped (a fact asserted there
;; is seen as one of the plain microtheory: steps test timevis); and when one
;; part is left, the microtheory is that part ((#$MtSpace M) is M). The
;; microtheory proper comes first.
(defun clyc-reduce-mt-space (hlmt)
  (let ((parts nil))
    (labels ((dimension? (part)
               (and (consp part) (proper-list-p part)
                    (member (first part) (list #$MtTimeDimFn #$MtTimeWithGranularityDimFn))))
             (collect (term)
               (dolist (part (rest term))
                 (cond ((and (consp part) (proper-list-p part) (eq (first part) #$MtSpace))
                        (collect part))
                       ((and (dimension? part) (= 3 (length part))
                             (eq (first part) #$MtTimeWithGranularityDimFn)
                             (eq (third part) #$Null-TimeParameter))
                        (push (list #$MtTimeDimFn (second part)) parts))
                       (t (push part parts))))))
      (collect hlmt)
      (setf parts (remove-if (lambda (part)
                               (and (dimension? part) (= 2 (length part))
                                    (eq (first part) #$MtTimeDimFn)
                                    (eq (second part) #$Always-TimeInterval)))
                             (nreverse parts)))
      (setf parts (remove-duplicates parts :test #'equal :from-end t))
      (setf parts (stable-sort parts (lambda (part1 part2)
                                       (and (not (dimension? part1)) (dimension? part2)))))
      (cond ((null parts) hlmt)
            ((null (rest parts)) (first parts))
            (t (cons #$MtSpace parts))))))

(defun transform-mt-union-nauts (hlmt minimize-mt-union-mts?)
  (cond
    ((mt-union-naut-p hlmt)
     ;; [Clyc] was (missing-larkc 12338): a union of one is that
     ;; microtheory; repeats are dropped; nothing is minimized
     (let ((mts (remove-duplicates (mt-union-mts hlmt) :test #'equal :from-end t)))
       (if (and mts (null (rest mts)))
           (first mts)
           (cons (naut-functor hlmt) mts))))
    ((consp hlmt) (cons (transform-mt-union-nauts (car hlmt) minimize-mt-union-mts?)
                        (transform-mt-union-nauts (cdr hlmt) minimize-mt-union-mts?)))
    (t hlmt)))

;; (defun reduce-mt-union-hlmt (hlmt minimize-mt-union-mts?) ...) -- commented declaration, no body
;; (defun reduce-mt-union-hlmt-int (hlmt) ...) -- commented declaration, no body, memoized
;; (defun new-reduced-hlmt (hlmt) ...) -- commented declaration, no body
;; (defun combine-hlmts (hlmt1 hlmt2) ...) -- commented declaration, no body

(defun valid-hlmt-p (hlmt &optional robust)
  (when (hlmt-p hlmt)
    (if robust
        (let ((invalid? nil))
          (cond
            ((monad-mt-p hlmt)
             (unless invalid?
               (unless (missing-larkc 12345)
                 (setf invalid? t))))
            ((missing-larkc 12295)
             (unless invalid?
               (unless (missing-larkc 12346)
                 (setf invalid? t))))
            ((mt-space-naut-p hlmt)
             (let ((args (missing-larkc 29824)))
               (unless invalid?
                 (dolist (arg args)
                   (when invalid? (return))
                   (unless (missing-larkc 12347)
                     (setf invalid? t))))))
            ((or (anytime-psc-p hlmt) (anytime-during-psc-fn-naut-p hlmt))
             (unless invalid?
               (unless (missing-larkc 12348)
                 (setf invalid? t))))
            ((missing-larkc 12259)
             (unless invalid?
               (unless (missing-larkc 12349)
                 (setf invalid? t))))
            (t
             (unless invalid?
               (unless (missing-larkc 12350)
                 (setf invalid? t)))))
          (not invalid?))
        (valid-monad-mt-p (hlmt-monad-mt hlmt)))))

(defun monad-mt-p (object)
  (or (and (fort-p object)
           (not (anytime-psc-p object)))
      (and (mt-union-naut-p object)
           (every-in-list #'monad-mt-p (mt-union-mts object)))))

(defun valid-monad-mt-p (mt)
  (or (not mt)
      (and (valid-fort? mt)
           (mt? mt))))

(defun monad-mt? (object)
  (or (and (fort-p object)
           (mt? object))
      (and (mt-union-naut-p object)
           (every-in-list #'monad-mt? (mt-union-mts object)))))

(defun hlmt-monad-mt (hlmt)
  (or (hlmt-monad-mt-without-default hlmt)
      *default-monad-mt*))

(defun hlmt-monad-mt-without-default (hlmt)
  "[Cyc] Returns nil or monad-mt-p"
  (if (hlmt-naut-p hlmt)
      (get-hlmt-dimension :monad hlmt)
      hlmt))

(deflexical *temporal-dimension-predicates* (list #$mtTimeIndex
                                                  #$mtTimeParameter))

(defun* anytime-psc-p (object) (:inline t)
  (eq object *anytime-psc*))

(defun anytime-during-psc-fn-naut-p (object)
  (and (possibly-naut-p object)
       (eq (naut-functor object) *anytime-during-psc-fn*))) ; [Clyc] was stripped (12250)

(defun hlmt-with-anytime-psc-p (hlmt)
  (let ((time-mt (hlmt-temporal-mt hlmt)))
    (or (anytime-psc-p time-mt)
        (anytime-during-psc-fn-naut-p time-mt))))

(defun* hlmt-temporal-mt (hlmt) (:inline t)
  (get-hlmt-dimension :time hlmt))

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

;;; [Clyc] A third file of Cyc API functions that were registered and had no
;;; body: predicate-value lookups by microtheory, the general-transitivity
;;; (gt-) family, the older functional interface (fi-), editing, assertions,
;;; constant names and small utilities. NEW, written from their docstrings
;;; (kept, marked [Cyc]).

;;; Predicate values in given microtheories

(defmacro with-just-mt-relevant ((mt) &body body)
  "Only MT itself is relevant, not its genl microtheories."
  `(let ((*mt* ,mt)
         (*relevant-mt-function* #'relevant-mt-is-eq))
     ,@body))

(defun assertion-in-one-of-mts? (assertion mts)
  (and (member (assertion-mt assertion) mts :test #'equal) t))

(defun pred-value-gafs-in-mts (term pred index-arg truth mts)
  "The gafs with PRED and TERM in INDEX-ARG, in any of MTS."
  (with-every-mt-relevant
    (remove-if-not (lambda (assertion) (assertion-in-one-of-mts? assertion mts))
                   (gather-gaf-arg-index term index-arg pred nil truth))))

(defun pred-values-in-mt (term pred mt &optional (index-arg 1) (gather-arg 2) (truth :true))
  "[Cyc] Find all gaf assertions such that: (a) the assertion is in microtheory MT ... return the GATHER-ARG values"
  (with-just-mt-relevant (mt)
    (pred-values term pred index-arg gather-arg truth)))

(defun pred-values-in-mts (term pred mts &optional (index-arg 1) (gather-arg 2) (truth :true))
  "[Cyc] Find all gaf assertions such that: (a) the assertion is in one of the microtheories in MTS ..."
  (remove-duplicates
   (mapcar (lambda (assertion) (gaf-arg assertion gather-arg))
           (pred-value-gafs-in-mts term pred index-arg truth mts))
   :test #'equal))

(defun fpred-value-in-mt (term pred mt &optional (index-arg 1) (gather-arg 2) (truth :true))
  "[Cyc] Find the first gaf assertion such that: (a) the assertion is in microtheory MT ..."
  ;; [Clyc] 2027-01-01 (random accessor scenarios uz3, uz4, uz5, uz7, uz17,
  ;; uz20): the first in the order of the index, which is the newest of
  ;; several facts, as on the server and as FPRED-VALUE-IN-ANY-MT gives;
  ;; the first of PRED-VALUES-IN-MT was the oldest.
  (with-just-mt-relevant (mt)
    (fpred-value term pred index-arg gather-arg truth)))

(defun fpred-value-in-mts (term pred mts &optional (index-arg 1) (gather-arg 2) (truth :true))
  "[Cyc] Find the first gaf assertion such that: (a) the assertion is in one of the microtheories in MTS ..."
  ;; [Clyc] 2027-01-01 (uz6, uz7, uz13, uz19): the first in the order of the
  ;; index, as FPRED-VALUE-IN-MT above.
  (let ((*relevant-mts* mts)
        (*relevant-mt-function* #'relevant-mt-is-in-list))
    (fpred-value term pred index-arg gather-arg truth)))

(defun some-pred-value-in-mt (term pred mt &optional (index-arg 1) (truth :true))
  "[Cyc] Find the first gaf assertion such that: (a) the assertion is in microtheory MT ... Return T if there is one."
  (with-just-mt-relevant (mt)
    (and (some-pred-value term pred index-arg truth) t)))

(defun some-pred-value-in-mts (term pred mts &optional (index-arg 1) (truth :true))
  "[Cyc] Find the first gaf assertion such that: (a) the assertion is in one of the microtheories in MTS ..."
  (and (pred-value-gafs-in-mts term pred index-arg truth mts) t))

(defun pred-value-tuples-in-mt (term pred index-arg gather-args mt &optional (truth :true))
  "[Cyc] Find all gaf assertions such that: (a) the assertion is microtheory MT ... return the tuples of GATHER-ARGS"
  (with-just-mt-relevant (mt)
    (pred-value-tuples term pred index-arg gather-args truth)))

(defun pred-value-tuples-in-mts (term pred index-arg gather-args mts &optional (truth :true))
  "[Cyc] Find all gaf assertions such that: (a) the assertion is in one of the microtheories in MTS ..."
  (remove-duplicates
   (mapcar (lambda (assertion)
             (mapcar (lambda (argnum) (gaf-arg assertion argnum)) gather-args))
           (pred-value-gafs-in-mts term pred index-arg truth mts))
   :test #'equal))

(defun pred-value-tuples-in-relevant-mts (term pred index-arg gather-args &optional mt (truth :true))
  "[Cyc] If MT is NIL, behaves like PRED-VALUE-TUPLES. Otherwise, behaves like PRED-VALUE-TUPLES-IN-MT"
  (with-optional-mt-relevance (mt)
    (pred-value-tuples term pred index-arg gather-args truth)))

(defun pred-refs (pred &optional (gather-arg 1) (truth :true))
  "[Cyc] Find all gaf assertions such that: (a) the assertion is in a relevant microtheory (b) if TRUTH is non-nil, the assertion has TRUTH as its truth value (c) PRED is the predicate. Return the GATHER-ARG values."
  (remove-duplicates
   (mapcar (lambda (assertion) (gaf-arg assertion gather-arg))
           (gather-predicate-extent-index pred nil truth))
   :test #'equal))

(defun pred-refs-in-any-mt (pred &optional (gather-arg 1) (truth :true))
  "[Cyc] As PRED-REFS, with the assertion allowed to be in any microtheory"
  (with-every-mt-relevant (pred-refs pred gather-arg truth)))

(defun pred-refs-in-mt (pred mt &optional (gather-arg 1) (truth :true))
  "[Cyc] As PRED-REFS, with the assertion in microtheory MT"
  (with-just-mt-relevant (mt) (pred-refs pred gather-arg truth)))

(defun pred-refs-in-mts (pred mts &optional (gather-arg 1) (truth :true))
  "[Cyc] As PRED-REFS, with the assertion in one of the microtheories in MTS"
  (remove-duplicates
   (mapcar (lambda (assertion) (gaf-arg assertion gather-arg))
           (with-every-mt-relevant
             (remove-if-not (lambda (assertion) (assertion-in-one-of-mts? assertion mts))
                            (gather-predicate-extent-index pred nil truth))))
   :test #'equal))

(defun pred-refs-in-relevant-mts (pred &optional mt (gather-arg 1) (truth :true))
  "[Cyc] If MT is NIL, behaves like PRED-REFS. Otherwise, behaves like PRED-REFS-IN-MT"
  (with-optional-mt-relevance (mt) (pred-refs pred gather-arg truth)))

(defun pred-u-v-holds-in-mt (pred u v mt &optional (u-arg 1) (v-arg 2) (truth :true))
  "[Cyc] Find the first gaf assertion such that: (a) the assertion is in microtheory MT ... (d) U is in U-ARG and V in V-ARG. Return T if there is one."
  (with-just-mt-relevant (mt)
    (and (pred-u-v-holds pred u v u-arg v-arg truth) t)))

(defun pred-u-v-holds-in-mts (pred u v mts &optional (u-arg 1) (v-arg 2) (truth :true))
  "[Cyc] As PRED-U-V-HOLDS-IN-MT, for one of the microtheories in MTS"
  (and (some (lambda (assertion) (equal v (gaf-arg assertion v-arg)))
             (pred-value-gafs-in-mts u pred u-arg truth mts))
       t))

(defun pred-u-v-holds-in-relevant-mts (pred u v &optional mt (u-arg 1) (v-arg 2) (truth :true))
  "[Cyc] If MT is NIL, behaves like PRED-U-V-HOLDS. Otherwise, behaves like PRED-U-V-HOLDS-IN-MT"
  (with-optional-mt-relevance (mt)
    (and (pred-u-v-holds pred u v u-arg v-arg truth) t)))

;;; General transitivity: the hierarchy of any transitive predicate, read
;;; from its assertions and those of its spec-preds. A superior of X is a
;;; value V with (PRED X V); an inferior is a V with (PRED V X).

(defun gt-step (predicate fort direction)
  "The terms one PREDICATE link above FORT (:UP) or below it (:DOWN)."
  (let ((result nil))
    (when (indexed-term-p fort)
      (dolist (pred (adjoin predicate (ignore-errors (all-spec-predicates predicate))))
        (dolist (value (if (eq direction :up)
                           (pred-values fort pred 1 2)
                           (pred-values fort pred 2 1)))
          (pushnew value result :test #'equal))))
    (nreverse result)))

(defun gt-closure (predicate fort direction)
  "Every term above or below FORT by PREDICATE, without FORT unless it is on a cycle."
  (let ((seen nil) (frontier (gt-step predicate fort direction)))
    (loop while frontier
          do (let ((next nil))
               (dolist (node frontier)
                 (unless (member node seen :test #'equal)
                   (push node seen)
                   (dolist (further (gt-step predicate node direction))
                     (unless (member further seen :test #'equal)
                       (push further next)))))
               (setf frontier next)))
    (nreverse seen)))

(defun gt-superiors (predicate fort &optional mt)
  "[Cyc] Returns direct superiors of FORT via transitive PREDICATE"
  (with-optional-mt-relevance (mt) (gt-step predicate fort :up)))

(defun gt-inferiors (predicate fort &optional mt)
  "[Cyc] Returns direct inferiors of FORT via transitive PREDICATE"
  (with-optional-mt-relevance (mt) (gt-step predicate fort :down)))

;; [Clyc] 2026-12-29 (forms test apigt): with a reflexive predicate
;; (#$genlFuncs, #$geographicalSubRegions) the node itself is among its
;; superiors and inferiors on the server, and is its own root or leaf when
;; it has none; with #$superTaxons, which is not reflexive, it is not.
(defun clyc-gt-reflexive? (predicate)
  (and (fort-p predicate)
       (ignore-errors (isa? predicate #$ReflexiveBinaryPredicate #$EverythingPSC))
       t))

(defun clyc-gt-closure (predicate fort direction)
  (let ((closure (gt-closure predicate fort direction)))
    (if (and (clyc-gt-reflexive? predicate)
             (not (member fort closure :test #'equal)))
        (cons fort closure)
        closure)))

(defun gt-all-superiors (predicate fort &optional mt)
  "[Cyc] Returns all superiors of FORT via PREDICATE"
  (with-optional-mt-relevance (mt) (clyc-gt-closure predicate fort :up)))

(defun gt-all-inferiors (predicate fort &optional mt)
  "[Cyc] Returns all inferiors of FORT via PREDICATE"
  (with-optional-mt-relevance (mt) (clyc-gt-closure predicate fort :down)))

(defun gt-all-accessible (predicate fort &optional mt)
  "[Cyc] Returns all superiors and all inferiors of FORT via PREDICATE"
  (remove-duplicates (append (gt-all-superiors predicate fort mt) (gt-all-inferiors predicate fort mt))
                     :test #'equal))

(defun gt-has-superior? (predicate inferior superior &optional mt)
  "[Cyc] Returns whether fort INFERIOR is hierarchically lower (wrt transitive PREDICATE) to fort SUPERIOR?"
  (and (member superior (gt-all-superiors predicate inferior mt) :test #'equal) t))

(defun gt-has-inferior? (predicate superior inferior &optional mt)
  "[Cyc] Returns whether fort SUPERIOR is hierarchically higher (wrt transitive PREDICATE) to fort INFERIOR?"
  (gt-has-superior? predicate inferior superior mt))

(defun gt-cycles? (predicate fort &optional mt)
  "[Cyc] Returns whether FORT is accessible from itself by one or more PREDICATE gafs?"
  ;; [Clyc] 2026-12-29: by the links alone. Since GT-ALL-SUPERIORS has the
  ;; node itself for a reflexive predicate this said T for every node of
  ;; one (apipair lost three lines for a few hours).
  (with-optional-mt-relevance (mt)
    (and (member fort (gt-closure predicate fort :up) :test #'equal) t)))

(defun gt-completes-cycle? (predicate fort1 fort2 &optional mt)
  "[Cyc] Returns whether a transitive path connect FORT2 to FORT1"
  (gt-has-superior? predicate fort2 fort1 mt))

(defun gt-nodes-without (nodes below?)
  "The members of NODES that have none of the others BELOW? them."
  (remove-if (lambda (node)
               (some (lambda (other)
                       (and (not (equal other node)) (funcall below? other node)))
                     nodes))
             nodes))

(defun gt-min-nodes (predicate forts &optional mt)
  "[Cyc] Returns returns the most-subordinate elements of FORTS"
  ;; [Clyc] 2027-01-01 (typed API sweep): nothing for a predicate that is not
  ;; transitive, as on the server (the nodes came back as they were).
  (when (ignore-errors (isa-in-any-mt? predicate #$TransitiveBinaryPredicate))
    (gt-nodes-without forts (lambda (other node) (gt-has-superior? predicate other node mt)))))

(defun gt-min-superiors (predicate fort &optional mt)
  "[Cyc] Returns minimal superiors of FORT via transitive PREDICATE"
  (gt-min-nodes predicate (gt-superiors predicate fort mt) mt))

(defun gt-max-inferiors (predicate fort &optional mt)
  "[Cyc] Returns maximal inferiors of FORT via transitive PREDICATE"
  (gt-nodes-without (gt-inferiors predicate fort mt)
                    (lambda (other node) (gt-has-superior? predicate node other mt))))

(defun gt-roots (predicate fort &optional mt)
  "[Cyc] Returns maximal superiors (i.e., roots) of FORT via PREDICATE"
  (with-optional-mt-relevance (mt)
    (remove-if (lambda (node) (gt-step predicate node :up)) (clyc-gt-closure predicate fort :up))))

(defun gt-leaves (predicate fort &optional mt)
  "[Cyc] Returns minimal inferiors (i.e., leaves) of FORT via PREDICATE"
  (with-optional-mt-relevance (mt)
    (remove-if (lambda (node) (gt-step predicate node :down)) (clyc-gt-closure predicate fort :down))))

(defun gt-co-superiors (predicate fort &optional mt)
  "[Cyc] Returns sibling direct-superiors of direct-inferiors of FORT via PREDICATE, excluding FORT itself"
  (with-optional-mt-relevance (mt)
    (remove fort (remove-duplicates (loop for inferior in (gt-step predicate fort :down)
                                          append (gt-step predicate inferior :up))
                                    :test #'equal)
            :test #'equal)))

(defun gt-co-inferiors (predicate fort &optional mt)
  "[Cyc] Returns sibling direct-inferiors of direct-superiors of FORT via PREDICATE, excluding FORT itself"
  (with-optional-mt-relevance (mt)
    (remove fort (remove-duplicates (loop for superior in (gt-step predicate fort :up)
                                          append (gt-step predicate superior :down))
                                    :test #'equal)
            :test #'equal)))

(defun gt-redundant-superiors (predicate fort &optional mt)
  "[Cyc] Returns direct-superiors of FORT via PREDICATE that are subsumed by other superiors"
  (let ((superiors (gt-superiors predicate fort mt)))
    (set-difference superiors (gt-min-nodes predicate superiors mt) :test #'equal)))

(defun gt-redundant-inferiors (predicate fort &optional mt)
  "[Cyc] Returns direct-inferiors of FORT via PREDICATE that subsumed other inferiors"
  (let ((inferiors (gt-inferiors predicate fort mt)))
    (set-difference inferiors (gt-max-inferiors predicate fort mt) :test #'equal)))

(defun gt-min-ceilings (predicate forts &optional candidates mt)
  "[Cyc] Returns the most-subordinate common superiors of FORTS (when CANDIDATES is non-nil, the result must subset it)"
  (let ((common (and forts ; [Clyc] 2027-01-01: no nodes, no ceilings (was an error)
                     (reduce (lambda (a b) (intersection a b :test #'equal))
                             (mapcar (lambda (fort) (cons fort (gt-all-superiors predicate fort mt))) forts)))))
    (when candidates (setf common (intersection common candidates :test #'equal)))
    (gt-min-nodes predicate common mt)))

(defun gt-max-floors (predicate forts &optional candidates mt)
  "[Cyc] Returns the least-subordinate elements or common inferiors of FORTS (when CANDIDATES is non-nil, the result must subset it)"
  (let ((common (and forts
                     (reduce (lambda (a b) (intersection a b :test #'equal))
                             (mapcar (lambda (fort) (cons fort (gt-all-inferiors predicate fort mt))) forts)))))
    (when candidates (setf common (intersection common candidates :test #'equal)))
    (gt-nodes-without common (lambda (other node) (gt-has-superior? predicate node other mt)))))

(defun gt-any-superior-path (predicate inferior superior &optional mt)
  "[Cyc] Returns list of nodes connecting INFERIOR with SUPERIOR"
  (with-optional-mt-relevance (mt)
    (let ((previous (list (cons inferior inferior)))
          (frontier (list inferior)))
      (loop while (and frontier (not (assoc superior previous :test #'equal)))
            do (let ((next nil))
                 (dolist (node frontier)
                   (dolist (up (gt-step predicate node :up))
                     (unless (assoc up previous :test #'equal)
                       (push (cons up node) previous)
                       (push up next))))
                 (setf frontier (nreverse next))))
      (when (and (assoc superior previous :test #'equal) (not (equal inferior superior)))
        (let ((path (list superior)))
          (loop until (equal (first path) inferior)
                do (push (cdr (assoc (first path) previous :test #'equal)) path))
          ;; the server leaves the starting point out
          (rest path))))))

(defun gt-why-superior? (predicate superior inferior &optional mt)
  "[Cyc] Returns justification of why SUPERIOR is superior to (i.e., hierarchically higher than) INFERIOR"
  (with-optional-mt-relevance (mt)
    (let ((path (gt-any-superior-path predicate inferior superior)))
      (when path
        (loop for (lower upper) on (cons inferior path)
              while upper
              collect (gt-link-assertion predicate lower upper))))))

(defun gt-link-assertion (predicate lower upper)
  "The assertion of (PRED LOWER UPPER) for PREDICATE or one of its spec-preds."
  (dolist (pred (adjoin predicate (ignore-errors (all-spec-predicates predicate))))
    (let ((assertion (find-if (lambda (assertion) (equal upper (gaf-arg2 assertion)))
                              (gather-gaf-arg-index lower 1 pred))))
      (when assertion (return assertion)))))

(defun gt-why-completes-cycle? (predicate fort1 fort2 &optional mt)
  "[Cyc] Returns justification that a transitive path connects FORT2 to FORT1"
  (gt-why-superior? predicate fort1 fort2 mt))

(defun gt-all-dependent-inferiors (predicate fort &optional mt)
  "[Cyc] Returns all inferiors i of FORT s.t. every path connecting i to any superior of FORT must pass through FORT"
  (with-optional-mt-relevance (mt)
    (let ((superiors (gt-closure predicate fort :up)))
      (remove-if-not
       (lambda (inferior)
         (labels ((only-through-fort? (node seen)
                    (cond ((equal node fort) t)
                          ((member node superiors :test #'equal) nil)
                          ((member node seen :test #'equal) t)
                          (t (let ((ups (gt-step predicate node :up)))
                               (and ups (every (lambda (up) (only-through-fort? up (cons node seen))) ups)))))))
           (only-through-fort? inferior nil)))
       (clyc-gt-closure predicate fort :down)))))

;; [Clyc] 2026-12-30 (apizero1): the first takes the superior before the
;; inferior (the reference's signature; the two were the other way round),
;; and both work over everything below or above, not the direct links only:
;; (gt-min-superiors-excluding #$genls #$Dog #$CanisGenus) is
;; (#$CanineAnimal) on the server.
(defun gt-max-inferiors-excluding (predicate superior inferior &optional mt)
  "[Cyc] Returns most-general inferiors of SUPERIOR ignoring INFERIOR"
  (gt-nodes-without (remove superior
                            (remove inferior (gt-all-inferiors predicate superior mt) :test #'equal)
                            :test #'equal)
                    (lambda (other node) (gt-has-superior? predicate node other mt))))

(defun gt-min-superiors-excluding (predicate inferior superior &optional mt)
  "[Cyc] Returns least-general superiors of INFERIOR ignoring SUPERIOR"
  (gt-min-nodes predicate
                (remove inferior
                        (remove superior (gt-all-superiors predicate inferior mt) :test #'equal)
                        :test #'equal)
                mt))

(defun gt-compose-fn-all-superiors (predicate fort fn &optional (combine-fn #'cons) mt)
  "[Cyc] Apply fn to each superior of FORT; fn takes a fort as its only arg"
  (let ((result nil))
    (dolist (superior (gt-all-superiors predicate fort mt))
      (setf result (funcall combine-fn (funcall fn superior) result)))
    result))

(defun gt-compose-fn-all-inferiors (predicate fort fn &optional (combine-fn #'cons) mt)
  "[Cyc] Apply fn to each inferior of FORT; fn takes a fort as its only arg"
  (let ((result nil))
    (dolist (inferior (gt-all-inferiors predicate fort mt))
      (setf result (funcall combine-fn (funcall fn inferior) result)))
    result))

(defun gt-compose-pred-all-superiors (predicate fort compose-pred &optional (compose-index-arg 1) (compose-gather-arg 2) mt)
  "[Cyc] Return the COMPOSE-PRED values of FORT and of each of its superiors"
  (with-optional-mt-relevance (mt)
    (remove-duplicates
     (loop for node in (cons fort (gt-closure predicate fort :up))
           when (indexed-term-p node)
             append (pred-values node compose-pred compose-index-arg compose-gather-arg))
     :test #'equal)))

(defun gt-compose-pred-all-inferiors (predicate fort compose-pred &optional (compose-index-arg 1) (compose-gather-arg 2) mt)
  "[Cyc] Return the COMPOSE-PRED values of FORT and of each of its inferiors"
  (with-optional-mt-relevance (mt)
    (remove-duplicates
     (loop for node in (cons fort (gt-closure predicate fort :down))
           when (indexed-term-p node)
             append (pred-values node compose-pred compose-index-arg compose-gather-arg))
     :test #'equal)))

;;; Assertions

(defun gaf-arg0 (assertion)
  "[Cyc] Return arg 0 (the predicate) of the gaf ASSERTION."
  (gaf-arg assertion 0))

(defun gaf-arg4 (assertion)
  "[Cyc] Return arg 4 of the gaf ASSERTION."
  (gaf-arg assertion 4))

(defun gaf-arg5 (assertion)
  "[Cyc] Return arg 5 of the gaf ASSERTION."
  (gaf-arg assertion 5))

(defun backward-assertion? (assertion)
  "[Cyc] Predicate returns T iff ASSERTION's direction is :BACKWARD."
  (and (assertion-p assertion) (eq :backward (assertion-direction assertion))))

(defun code-assertion? (assertion)
  "[Cyc] Predicate returns T iff ASSERTION's direction is :CODE."
  (and (assertion-p assertion) (eq :code (assertion-direction assertion))))

(defun deduced-assertion? (assertion)
  "[Cyc] Return non-nil IFF assertion has some deduced argument"
  (and (not (fort-p assertion))
       (some (lambda (argument) (not (asserted-argument-p argument)))
             (assertion-arguments assertion))
       t))

(defun assertion-has-dependents-p (assertion)
  "[Cyc] Return non-nil IFF assertion has dependents."
  (and (assertion-dependents assertion) t))

(defun assertion-ist-formula (assertion)
  "[Cyc] Return a formula in #$ist format for ASSERTION."
  (list #$ist (assertion-mt assertion) (assertion-formula assertion)))

(defun assertion-el-ist-formula (assertion)
  "[Cyc] Return the el formula in #$ist format for ASSERTION."
  (list #$ist (assertion-mt assertion) (assertion-el-formula assertion)))

(defun assertion-mentions-term? (assertion term)
  "[Cyc] Return T iff ASSERTION's formula or mt contains TERM. If assertion is a meta-assertion, recurse down sub-assertions."
  (labels ((mentions? (object)
             (cond ((equal object term) t)
                   ((assertion-p object) (assertion-mentions-term? object term))
                   ;; [Clyc] A stored function term is one term: the server
                   ;; does not look inside it (sampled, forms test sampas).
                   ;; [Clyc] 2027-01-01 (xz14): the end of a list is not a
                   ;; term: NIL is mentioned by no assertion on the server.
                   ((consp object) (or (mentions? (car object))
                                       (and (cdr object) (mentions? (cdr object)))))
                   (t nil))))
    (or (mentions? (assertion-mt assertion))
        (mentions? (assertion-formula assertion)))))

(defun assertion-mentions-term (assertion term)
  (assertion-mentions-term? assertion term))

(defun gather-term-assertions (term &optional mt)
  "[Cyc] Return a list of all mt-relevant assertions of TERM."
  (with-optional-mt-relevance (mt)
    (gather-index term t)))

(defun assertions-mentioning-terms (term-list &optional include-meta-assertions?)
  "[Cyc] Return a list of assertions that mention every term in TERM-LIST."
  (declare (ignore include-meta-assertions?))
  (when term-list
    (let* ((indexed (remove-if-not #'indexed-term-p term-list))
           (start (first (sort (copy-list indexed) #'< :key #'num-index))))
      (when start
        (with-every-mt-relevant
          (remove-if-not (lambda (assertion)
                           (every (lambda (term) (assertion-mentions-term? assertion term)) term-list))
                         (gather-index start t)))))))

(defun find-all-gafs (gaf-formula)
  "[Cyc] Return all assertions of GAF-FORMULA or NIL if there aren't any."
  (asserted-or-deduced-gafs-with-formula gaf-formula))

(defun asserted-or-deduced-gafs-with-formula (gaf-formula)
  (find-all-assertions-with-cnf (list nil (list gaf-formula)) t))

(defun find-all-assertions (cnf)
  "[Cyc] Return all assertions that have CNF or NIL if there aren't any."
  (find-all-assertions-with-cnf cnf t))

(defun map-term (function term)
  "[Cyc] Apply FUNCTION to each assertion indexed from TERM."
  (mapc function (clyc-term-assertions-seen-now term))
  nil)

(defun clyc-term-assertions-seen-now (term)
  "[Clyc] The assertions indexed from TERM in the microtheories relevant at
the call, #$BaseKB and what it sees when nothing else is said."
  ;; 2026-12-30 (apizero2): MAP-TERM of #$PlanetMars visits 1 assertion on
  ;; the server at its prompt and all 12 inside WITH-ALL-MTS.
  (let ((all (with-every-mt-relevant (gather-index term t))))
    (if (or (eq *relevant-mt-function* 'relevant-mt-is-everything)
            (eq *relevant-mt-function* #'relevant-mt-is-everything)
            (eq *mt* #$EverythingPSC))
        all
        (with-optional-mt-relevance (#$BaseKB)
          (remove-if-not (lambda (assertion) (relevant-mt? (assertion-mt assertion))) all)))))

(defun map-term-selective (function term test &optional truth)
  "[Cyc] Apply FUNCTION to each assertion indexed from TERM with TRUTH that passes TEST. If TRUTH is nil, all assertions are mapped."
  (dolist (assertion (clyc-term-assertions-seen-now term))
    (when (and (or (null truth) (eq truth (assertion-truth assertion)))
               (funcall test assertion))
      (funcall function assertion)))
  nil)

(defun map-term-gafs (function term &optional truth)
  "[Cyc] Apply FUNCTION to every gaf indexed from TERM. If TRUTH is nil, all assertions are mapped."
  (map-term-selective function term #'gaf-assertion? truth))

(defun isa-relevant-assertions (term &optional mt)
  "[Cyc] Return a list of all (e.g., inheritance) rules relevant to TERM by virtue of the collections of which it is an instance."
  ;; [Clyc] 2027-01-01 (typed API sweep): the collections of TERM are taken
  ;; in every microtheory and only the rules are looked up in MT. Asked in
  ;; #$BaseKB about #$biologicalMother, the server gives the rules on
  ;; #$Predicate, which the term is in by a fact of
  ;; #$UniversalVocabularyMt; three of its rules were missing here.
  (with-optional-mt-relevance (mt)
    (remove-duplicates
     (loop for col in (with-all-mts (all-isa term))
           when (fort-p col)
             append (append (ignore-errors (gather-isa-rule-index col :neg))
                            (ignore-errors (gather-isa-rule-index col :pos)))))))

(defun isa-relevant-assertions-wrt-type (term collection &optional mt)
  "[Cyc] Returns a list of all (e.g., inheritance) rules that may apply to TERM by virtue of it being an instance of COLLECTION"
  ;; [Clyc] 2027-01-01 (typed API sweep): none for a term that is no
  ;; instance of COLLECTION (the server's NIL for four such pairs; the rules
  ;; of #$Thing came back for any term).
  (with-optional-mt-relevance (mt)
    (remove-duplicates
     (loop for col in (and (ignore-errors (isa? term collection))
                           (adjoin collection (all-genls collection)))
           when (fort-p col)
             append (append (ignore-errors (gather-isa-rule-index col :neg))
                            (ignore-errors (gather-isa-rule-index col :pos)))))))

(defun support-truth (support)
  "[Cyc] Return the truth of SUPPORT."
  (tv-truth (support-tv support)))

(defun argument-equal (argument1 argument2)
  "[Cyc] Return T iff ARGUMENT1 and ARGUMENT2 are equivalent arguments."
  ;; [Clyc] 2027-01-01 (typed API sweep): NIL for what is no argument
  ;; (a constant and itself), as on the server.
  (or (and (eq argument1 argument2) (argument-p argument1))
      (and (asserted-argument-p argument1) (asserted-argument-p argument2)
           (eq (asserted-argument-tv argument1) (asserted-argument-tv argument2)))))

(defun kb-lookup-asserted-argument (assertion truth strength)
  "[Cyc] Return the asserted argument with ASSERTION, TRUTH, and STRENGTH, if it exists. Return NIL otherwise."
  (find-if (lambda (argument)
             (and (asserted-argument-p argument)
                  (eq truth (assertion-truth assertion))
                  (eq strength (assertion-strength assertion))))
           (assertion-arguments assertion)))

(defun num-mt-index (term)
  "[Cyc] Return the number of assertions at the mt index for TERM."
  (length (ignore-errors (gather-mt-index term))))

(defun num-function-extent-index (func)
  "[Cyc] Return the function extent of FUNC."
  (length (ignore-errors (gather-function-extent-index func))))

(defun relevant-num-function-extent-index (func)
  "[Cyc] Compute the function extent at relevant mts under FUNC."
  (num-function-extent-index func))

(defun relevant-num-predicate-extent-index (pred)
  "[Cyc] Compute the assertion count at relevant mts under PRED."
  (length (gather-predicate-extent-index pred)))

(defun relevant-num-nart-arg-index (term &optional argnum func)
  "[Cyc] Compute the assertion count at relevant mts under TERM ARGNUM FUNC."
  (num-nart-arg-index term argnum func))

;;; Clauses and formulas

(defun clause-literal (clause sense num)
  "[Cyc] Return literal in CLAUSE specified by SENSE and NUM. SENSE must be either :pos or :neg."
  (nth num (if (eq sense :pos) (pos-lits clause) (neg-lits clause))))

(defun clause-without-literal (clause sense num)
  "[Cyc] Return a new clause which is CLAUSE without the literal specified by SENSE and NUM. SENSE must be either :pos or :neg."
  (flet ((without (literals) (append (subseq literals 0 num) (nthcdr (1+ num) literals))))
    (if (eq sense :pos)
        (list (neg-lits clause) (without (pos-lits clause)))
        (list (without (neg-lits clause)) (pos-lits clause)))))

(defun cnf-formula-from-clauses (cnf-clauses)
  "[Cyc] Return a readable formula from a list of CNF-CLAUSES."
  (let ((formulas (mapcar #'cnf-formula cnf-clauses)))
    ;; [Clyc] 2027-01-01: no clause is the empty conjunction, as on the server
    (cond ((null formulas) (list #$and))
          ((cdr formulas) (cons #$and formulas))
          (t (first formulas)))))

(defun dnf-formula-from-clauses (dnf-clauses)
  "[Cyc] Return a readable formula from a list of DNF-CLAUSES."
  (let ((formulas (mapcar #'dnf-formula dnf-clauses)))
    ;; [Clyc] 2026-12-30: no clause is the empty disjunction, as on the server
    (cond ((null formulas) (list #$or))
          ((cdr formulas) (cons #$or formulas))
          (t (first formulas)))))

(defun el-negate (sentence)
  "The negation of SENTENCE; a negation loses its #$not."
  ;; [Clyc] 2026-12-29 (apiform): NIL for what is no formula, as on the server
  ;; (2026-12-30, apiform 91: a variable stands for a sentence and gets
  ;; its #$not.)
  (cond ((el-var? sentence) (list #$not sentence))
        ((not (consp sentence)) nil)
        ((and (eq (first sentence) #$not) (= 2 (length sentence)))
         (second sentence))
        (t (list #$not sentence))))

(defun fort-el-formula (fort)
  "[Cyc] Return the EL formula for any FORT."
  (if (nart-p fort) (nart-el-formula fort) fort))

(defun hl-term-p (obj)
  "[Cyc] Returns T if the OBJ is a valid CycL HL term."
  ;; [Clyc] 2026-12-29 (apipred): the server answers T for all 48 kinds of
  ;; object tried, a character and a dotted list among them.
  (declare (ignore obj))
  t)

(defun el-query-ok? (formula &optional mt)
  "[Cyc] Is FORMULA a well-formed el query?"
  (and (el-wff? formula (or mt *mt*)) t))

(defun el-to-hl (formula &optional mt)
  "[Cyc] Translate el expression FORMULA into its equivalent canonical hl expressions"
  ;; [Clyc] 2026-12-30 (apiform 139): a variable alone is the sentence
  ;; (#$trueSentence VAR), as on the server; the canonicalizer reached
  ;; stripped code with it.
  ;; [Clyc] 2027-01-01 (formula calls at random): translating makes no
  ;; term. The server gives (#$GroupFn #$PlanetMars) back as it is and
  ;; uses a reified term only where the KB has one; a new NART was made
  ;; here, as in a question.
  (let ((*clyc-czer-create-narts?* nil))
    (canonicalize-cycl-sentence (if (el-var? formula) (list #$trueSentence formula) formula)
                                (or mt *mt*))))

(defun el-to-hl-query (formula &optional mt)
  "[Cyc] Translate el query FORMULA into its equivalent hl expressions"
  (canonicalize-query-sentence formula (or mt *mt*)))

(defun diagnose-el-formula (sentence &optional mt (io-mode :nl))
  "[Cyc] Identify how el sentence SENTENCE fails syntactic or semantic constraints"
  (declare (ignore io-mode))
  ;; [Clyc] 2026-12-29 (apiform): the server returns NIL whatever the
  ;; sentence (it writes its diagnosis); the violations came back here.
  ;; WHY-NOT-WFF gives them.
  (why-not-wff sentence (or mt *mt*))
  nil)

(defun explanation-of-why-not-wff (sentence &optional mt v-properties)
  (declare (ignore v-properties)) ; [Clyc] 2026-12-30: the server takes it; no effect seen
  ;; [Clyc] 2026-12-29 (apiform): a string, as on the server; the list of
  ;; violations (WHY-NOT-WFF) came back here.
  (opencyc-explanation-of-why-not-wff sentence (or mt *mt*)))

(defun explanation-of-why-not-wff-ask (sentence &optional mt v-properties)
  (declare (ignore v-properties))
  ;; [Clyc] 2026-12-30 (apizero3): a string here too, as on the server, when
  ;; the sentence is not well formed as a question; the list came back
  (and (why-not-wff-ask sentence (or mt *mt*))
       (opencyc-explanation-of-why-not-wff sentence (or mt *mt*))))

;;; Constants and their names

(defun valid-constant (constant &optional robust)
  "[Cyc] Deprecated in favor of valid-constant? Return T if CONSTANT is a valid constant."
  (valid-constant? constant robust))

(defun valid-constant-name (string)
  "[Cyc] Deprecated in favor of valid-constant-name-p Return T iff STRING is a valid name for a constant."
  (valid-constant-name-p string))

(defun valid-constant-name-char (char)
  "[Cyc] Deprecated in favor of valid-constant-name-char-p Return T iff CHAR is a character which is allowed in a valid constant name."
  ;; [Clyc] 2026-12-30: T or NIL, as on the server (the character came back)
  (and (valid-constant-name-char-p char) t))

(defun constant-name-available (name)
  "[Cyc] Return T iff NAME is a valid constant name currently available for use."
  ;; [Clyc] 2026-12-29 (apistr): a name that differs from a constant's only
  ;; in case is not available either ("dog" beside #$Dog), as on the server.
  (and (stringp name)
       (valid-constant-name-p name)
       (null (find-constant name))
       (null (ignore-errors (constant-name-case-collisions name)))
       t))

(defun uniquify-constant-name (name &optional in-order?)
  "[Cyc] Return a unique, currently unused constant name based on NAME, which must be a valid constant name."
  ;; [Clyc] 2026-12-30: the server's second argument (self-check arity).
  ;; With anything but NIL there the number is the first one free, counted
  ;; from 1 ("Dog-1"); without it the number is picked at random.
  ;; As on the server, the name gets a dash and a number picked at random.
  ;; [Clyc] 2026-12-30 (apistr 110 and 113): also for a name that differs
  ;; from a constant's only in case ("dog" beside #$Dog gives "dog-7" on the
  ;; server) and for the empty name ("-9").
  (if (and (null (find-constant name))
           (plusp (length name))
           (null (ignore-errors (constant-name-case-collisions name))))
      name
      (loop for range = 10 then (* range 2)
            for number from 1
            for candidate = (format nil "~a-~d" name (if in-order? number (1+ (random range))))
            unless (or (find-constant candidate)
                       (ignore-errors (constant-name-case-collisions candidate)))
              return candidate)))

(defun gentemp-constant (&optional (start-name "Temp") (prefix "TMP"))
  "A new constant named PREFIX-START-NAME, or with a number after it when that name is taken."
  ;; [Clyc] 2026-12-30 (apizero2): it makes the constant, as on the server
  ;; (#$TMP-Name); it gave back a name.
  (cyc-create-new-ephemeral (uniquify-constant-name (format nil "~a-~a" prefix start-name))))

(defun kb-constant-apropos (substring &optional case-sensitive? (start 0) end)
  "[Cyc] Return all valid constants with SUBSTRING somewhere in their name. When CASE-SENSITIVE? is non-nil, the comparison is done in a case-sensitive fashion."
  (let ((substring (subseq substring start end)))
    (remove-if-not (lambda (constant)
                     (search substring (constant-name constant)
                             :test (if case-sensitive? #'char= #'char-equal)))
                   (constant-apropos substring))))

(defun kb-constant-postfix (postfix &optional case-sensitive? (start 0) end)
  "[Cyc] Return all valid constants with POSTFIX as a postfix of their name"
  (let* ((postfix (subseq postfix start end))
         (length (length postfix)))
    (remove-if-not (lambda (constant)
                     (let ((name (constant-name constant)))
                       (and (>= (length name) length)
                            (funcall (if case-sensitive? #'string= #'string-equal)
                                     postfix name :start2 (- (length name) length)))))
                   (constant-apropos postfix))))

(defun constant-postfix (postfix &optional case-sensitive? (start 0) end)
  "[Cyc] Return all valid constants with POSTFIX as a postfix of their name"
  (kb-constant-postfix postfix case-sensitive? start end))

(defun constant-name-char< (char1 char2)
  "The order of two characters in constant names: by letter, and for one
letter the capital before the small one."
  (let ((code1 (char-code (char-downcase char1)))
        (code2 (char-code (char-downcase char2))))
    (cond ((< code1 code2) t)
          ((> code1 code2) nil)
          (t (and (upper-case-p char1) (lower-case-p char2))))))

(defun constant-name< (name1 name2)
  "Whether NAME1 comes before NAME2 in the order of constant names."
  (let ((mismatch (mismatch name1 name2)))
    (cond ((null mismatch) nil)
          ((>= mismatch (length name1)) t)
          ((>= mismatch (length name2)) nil)
          (t (constant-name-char< (char name1 mismatch) (char name2 mismatch))))))

(defun all-constants-by-name ()
  "Every constant, in the order of constant names."
  (let ((constants nil))
    (do-id-index (id constant (do-constants-table))
      (when (and id (constant-p constant) (stringp (constant-name constant)))
        (push constant constants)))
    (sort constants #'constant-name< :key #'constant-name)))

;; The order was worked out from the server's answers: letters compare
;; without regard to case, and where two names first differ only in case the
;; capital comes first. When CASE-SENSITIVE? is NIL the server puts the
;; string in upper case to find what comes after it and in lower case to find
;; what comes before it, so (kb-n-constants-after 4 "Dog") begins with
;; #$DOGDAYAnAdventure-TheGame and not with #$Dog-MixedBreed.

(defun kb-n-constants-after (n string &optional case-sensitive? (start 0) end strict?)
  "[Cyc] Return the N constants with names after STRING."
  (let* ((string (subseq string start end))
         (key (if case-sensitive? string (string-upcase string))))
    (loop for constant in (all-constants-by-name)
          when (if strict?
                   (constant-name< key (constant-name constant))
                   (not (constant-name< (constant-name constant) key)))
            collect constant into result
          when (>= (length result) n) return result
          finally (return result))))

(defun kb-n-constants-before (n string &optional case-sensitive? (start 0) end strict?)
  "[Cyc] Return the N constants with names before STRING."
  (let* ((string (subseq string start end))
         (key (if case-sensitive? string (string-downcase string)))
         (before (remove-if-not (lambda (constant)
                                  (if strict?
                                      (constant-name< (constant-name constant) key)
                                      (not (constant-name< key (constant-name constant)))))
                                (all-constants-by-name))))
    (last before n)))

(defun constant-info-from-name-strings (name-string-list)
  "[Cyc] Returns a list of constant info-items corresponding to the NAME-LIST. Each info item is a list of guid-string and name."
  (loop for name in name-string-list
        for constant = (find-constant name)
        collect (and constant (list (constant-guid constant) name))))

(defun creation-time (fort &optional (mt #$BookkeepingMt))
  "[Cyc] Identify when FORT was created."
  ;; [Clyc] 2027-01-01 (typed API sweep): the bookkeeping facts are in
  ;; #$BookkeepingMt alone; any other microtheory gives NIL on the server
  ;; and reached stripped code (30009) here.
  (and (eq mt #$BookkeepingMt)
       (bookkeeping-fpred-value #$myCreationTime fort mt)))

(defun creator (fort &optional (mt #$BookkeepingMt))
  "[Cyc] Identify the cyclist who created FORT."
  ;; [Clyc] 2027-01-01 (typed API sweep): the bookkeeping facts are in
  ;; #$BookkeepingMt alone; any other microtheory gives NIL on the server
  ;; and reached stripped code (30009) here.
  (and (eq mt #$BookkeepingMt)
       (bookkeeping-fpred-value #$myCreator fort mt)))

(defun random-constant ()
  "Some constant of the KB."
  (loop for constant = (find-constant-by-internal-id (random (max 1 (constant-count))))
        when (and constant (stringp (constant-name constant))) return constant))

(defun random-nart ()
  "Some function term of the KB."
  (loop repeat 1000
        for nart = (find-nart-by-id (random (max 1 (nart-count))))
        when nart return nart))

(defun random-assertion ()
  "Some assertion of the KB."
  (loop repeat 1000
        for assertion = (find-assertion-by-id (random (max 1 (assertion-count))))
        when assertion return assertion))

;;; The older functional interface, and editing. Each fi- function is the
;;; plain form of a cyc- function.

;; [Clyc] 2026-12-31 (apiport tests fiport, fiport2, keport): asked through
;; its API port the server signals for an argument of the wrong kind
;; ("Expected a cons, got 5") and for a sentence, name or term the operation
;; cannot take, where its -INT forms (what the steps tests reach at its
;; prompt) answer NIL. So an API request gets the error and a call from Lisp
;; the NIL (CLYC-API-REQUEST?, end of ke.lisp).
(defun clyc-fi-expect (ok? what value)
  (unless (or ok? (not (clyc-api-request?)))
    (error "Expected ~a, got ~s" what value)))

(defun fi-find (name)
  "[Cyc] Return the constant indentified by the string NAME."
  (clyc-fi-expect (stringp name) "a string" name)
  (find-constant name))

(defun fi-complete (prefix &optional case-sensitive?)
  "[Cyc] Return a list of constants whose name begins with PREFIX. The comparison is performed in a case-insensitive mode unless CASE-SENSITIVE? is non-nil."
  (clyc-fi-expect (stringp prefix) "a string" prefix)
  (constant-complete prefix case-sensitive?))

(defun fi-create (name &optional external-id)
  "[Cyc] Create a new constant with NAME. If EXTERNAL-ID is non-null it is used, otherwise a unique identifier is generated."
  ;; [Clyc] 2026-12-31 (apiport test fiport): the FI functions signal where
  ;; the CYC- ones answer NIL. Seen through the server's API port:
  ;; (fi-create "bad name!"), (fi-kill 5) and an ill-formed FI-ASSERT are
  ;; errors there.
  (when (and (clyc-api-request?) (not (new-constant-name-spec-p name)))
    (error "~s is not a valid name for a constant" name))
  (if external-id
      (cyc-create name external-id)
      (cyc-create-new-ephemeral name)))

(defun fi-find-or-create (name &optional external-id)
  "[Cyc] Return constant with NAME if it is present. If not present, then create constant with NAME, using EXTERNAL-ID if given."
  (or (find-constant name) (fi-create name external-id)))

(defun find-or-create-constant (name &optional external-id)
  "[Cyc] Return the constant with NAME if it exists, otherwise create it with EXTERNAL-ID."
  (fi-find-or-create name external-id))

(defun cyc-find-or-create (name external-id)
  "[Cyc] Return constant with NAME if it is present. If not present, then create constant with NAME, using EXTERNAL-ID if given."
  (fi-find-or-create name external-id))

(defun cyc-create-new-permanent (name)
  "[Cyc] Creates a new constant with name NAME, gives it a permanent unique external ID, and adds the constant creation operation to the transcript queue."
  ;; Here every created constant is recorded in the journal, so this is the
  ;; same as the ephemeral form.
  (cyc-create-new-ephemeral name))

(defun fi-kill (fort)
  "[Cyc] Kill FORT and all its uses from the KB. If FORT is a microtheory, all assertions in that microtheory are removed."
  (clyc-fi-expect (or (fort-p fort) (consp fort)) "a term" fort)
  (cyc-kill fort))

(defun fi-assert (formula mt &optional (strength :default) direction)
  "[Cyc] Assert the FORMULA in the specified MT. STRENGTH is :default or :monotonic. DIRECTION is :forward or :backward."
  (or (cyc-assert formula mt (append (list :strength strength)
                                     (and direction (list :direction direction))))
      ;; [Clyc] the server's API signals, with the checker's reasons
      (and (clyc-api-request?)
           (error "Formula ~s was not well formed because: ~s" formula
                  (ignore-errors (why-not-wff-assert formula mt))))))

(defun fi-unassert (formula mt)
  "[Cyc] Remove the assertions canonicalized from FORMULA in the microtheory MT. Return T if the operation succeeded, otherwise return NIL."
  (clyc-fi-expect (consp formula) "a cons" formula)
  (cyc-unassert formula mt))

(defun ke-unassert-now (formula mt)
  "[Cyc] Unassert FORMULA in MT now and add operation to transcript."
  (cyc-unassert formula mt))

(defun cyc-edit (old-sentence new-sentence &optional old-mt (new-mt old-mt) properties)
  "[Cyc] Unassert OLD-SENTENCE in OLD-MT, and assert NEW-SENTENCE in the specified NEW-MT."
  ;; The OpenCyc 4.0 server's cyc-edit acts only when PROPERTIES gives both
  ;; :strength and :direction (without them it returns NIL and changes
  ;; nothing); this one acts either way. As on the server, when the new
  ;; sentence cannot be asserted the old one stays (edfam2).
  (let* ((old-assertions (ignore-errors (find-kb-assertions old-sentence (or old-mt *mt*))))
         (old-properties (let ((assertion (first old-assertions)))
                           (and assertion
                                (ignore-errors
                                 (list :strength (assertion-strength assertion)
                                       :direction (assertion-direction assertion)))))))
    ;; [Clyc] 2026-12-30 (countforms test editsweep3, 200 edits of stored
    ;; facts): the new sentence is asserted while the old one is still
    ;; there, and the old one is taken away only when that worked. The
    ;; server refuses (#$isa #$TheGiftGiving #$Person) for the old (#$isa
    ;; #$TheGiftGiving #$GiftGiving), and (#$genls #$BloodTypeONegative
    ;; #$BloodTypeB) for #$BloodTypeO: the new sentence conflicts with the
    ;; old. Clyc took the old one away first and then saw no conflict
    ;; (fourteen of the 200), or lost what rested on the old one when it had
    ;; to put it back (three).
    (if *clyc-edit-asserts-first?*
        (let ((same? (and (equal old-sentence new-sentence) (equal old-mt new-mt))))
          (cond (same?
                 (and (cyc-unassert old-sentence old-mt)
                      (cyc-assert new-sentence new-mt properties)))
                ((null old-assertions)
                 (and (cyc-unassert old-sentence old-mt)
                      (cyc-assert new-sentence new-mt properties)))
                ((cyc-assert new-sentence new-mt properties)
                 (cyc-unassert old-sentence old-mt)
                 t)
                (t nil)))
        (and (cyc-unassert old-sentence old-mt)
             (or (cyc-assert new-sentence new-mt properties)
                 (progn
                   (when old-assertions
                     (ignore-errors (cyc-assert old-sentence old-mt old-properties)))
                   nil))))))

(defvar *clyc-edit-asserts-first?* t)

(defun fi-edit (old-formula new-formula &optional old-mt (new-mt old-mt) (strength :default) direction)
  "[Cyc] Unassert the assertions canonicalized from OLD-FORMULA in the microtheory OLD-MT, and assert NEW-FORMULA in NEW-MT."
  (and (cyc-unassert old-formula old-mt)
       (fi-assert new-formula new-mt strength direction)))

(defun cyc-rename (constant name)
  "[Cyc] Change name of CONSTANT to NAME. Return the constant if no error, otherwise return NIL."
  ;; Seen on the server: a name another constant has is made unique with a
  ;; number, and renaming a constant to the name it has returns NIL.
  (when (and (constant-p constant) (valid-constant-name-p name)
             (not (equal name (constant-name constant))))
    (let* ((old-name (constant-name constant))
           ;; [Clyc] 2026-12-30 (forms test postops, line 61): a name that
           ;; differs from the constant's own only in case is taken as it
           ;; is; the server renames #$ClycRn3X to #$clycrn3x, where the
           ;; name was made unique against the constant itself
           ;; ("clycrn3x-9").
           (name (if (string-equal name old-name) name (uniquify-constant-name name))))
      (with-kb-journal-entry (result (list :rename old-name name))
        (rename-constant constant name)
        (setf result constant)))))

(defun fi-rename (constant name)
  "[Cyc] Change name of CONSTANT to NAME. Return the constant if no error, otherwise return NIL."
  (clyc-fi-expect (constant-p constant) "a constant" constant)
  (when (and (clyc-api-request?) (not (valid-constant-name-p name)))
    (error "~s is not a valid name for a constant" name))
  (cyc-rename constant name))

(defvar *clyc-merging?* nil "T while CYC-MERGE moves the facts of a term.")
(defvar *clyc-merge-moves-dependents-of-old-facts?* t
  "[Clyc] T: the conclusions that rest on a moved fact are kept also when the
kept term had the same fact already (the server gives (#$arity B 1) a new
deduction from B's own (#$isa B #$UnaryPredicate) when A had that fact too).")

;; [Clyc] NEW 2026-12-29: the assertions that mention TERM in a place that
;; has an index of its own (as predicate, argument, microtheory, in a rule
;; index and so on), as a table. What is in the "other" index and not here
;; mentions the term only nested inside a formula argument.
(defun clyc-assertions-indexed-outside-other (term)
  (let ((table (make-hash-table :test #'eq)))
    (labels ((mentions-at-top? (assertion)
               (let ((mt (assertion-mt assertion)))
                 (or (equal mt term)
                     (and (consp mt) (expression-find term mt t))
                     (if (gaf-assertion? assertion)
                         (member term (gaf-formula assertion) :test #'equal)
                         (let ((cnf (assertion-cnf assertion)))
                           (some (lambda (literal)
                                   (and (consp literal)
                                        (member term literal :test #'equal)))
                                 (append (neg-lits cnf) (pos-lits cnf))))))))) 
      (dolist (assertion (with-every-mt-relevant (gather-index term t)))
        (when (mentions-at-top? assertion)
          (setf (gethash assertion table) t))))
    table))

;; [Clyc] 2026-12-26: in a merge the facts about the function terms that
;; mention the source are moved too, to the same terms with the target in
;; its place (the original has MERGE-DEPENDENT-NARTS, stripped; on the
;; server the union term (#$CollectionUnionFn (#$TheSet ... A)) is made anew
;; with B and keeps its facts; steps test sampmerge).
;; [Clyc] 2026-12-30 (countforms test nartmerge1, 100 merges of two terms of
;; one function; 6 the same at first). The going term can be a function
;; term. A fact's EL sentence shows it written out, (#$ParliamentFn #$Iran),
;; so nothing was found to replace and every fact about it went with it;
;; the server moves them to the kept term. Here the written-out form is
;; turned into the term itself first, and the rest goes as for a constant.
(defun clyc-merge-source-in-tree (tree source-fort)
  (if (and (nart-p source-fort) (consp tree))
      (let ((el (ignore-errors (nart-el-formula source-fort))))
        (if (consp el)
            (subst source-fort el tree :test #'equal)
            tree))
      tree))

;; [Clyc] 2026-12-30 (nartmerge1, merges 21 and 56). When the going term is
;; a function term, the server makes no counterpart of a function term that
;; contains it: (#$CollectionUnionFn (#$TheSet (#$RemovalFn #$Tire) ...))
;; goes, with every fact about it, and nothing takes its place. (For a
;; going constant the counterpart is made, mergesweep1.)
(defun clyc-nart-inside? (nart source-fort)
  (labels ((walk (tree)
             (cond ((eq tree source-fort) t)
                   ((nart-p tree) (walk (nart-hl-formula tree)))
                   ((consp tree) (or (walk (car tree)) (walk (cdr tree))))
                   (t nil))))
    (and (nart-p nart) (not (eq nart source-fort))
         (walk (nart-hl-formula nart)))))

(defun clyc-merge-inside-other-nart? (assertion source-fort)
  (and (nart-p source-fort)
       (or (expression-find-if (lambda (x) (clyc-nart-inside? x source-fort))
                               (assertion-formula assertion) t)
           (let ((mt (assertion-mt assertion)))
             (expression-find-if (lambda (x) (clyc-nart-inside? x source-fort)) mt t)))))

(defun nart-term-of-unit-assertion-of (nart)
  (and (nart-p nart)
       (let ((*relevant-mt-function* #'relevant-mt-is-everything)
             (*mt* #$EverythingPSC))
         (first (gather-gaf-arg-index nart 1 #$termOfUnit)))))

(defun clyc-tree-has? (tree item)
  (cond ((eq tree item) t)
        ((consp tree) (or (clyc-tree-has? (car tree) item)
                          (clyc-tree-has? (cdr tree) item)))
        (t nil)))

(defun clyc-tree-has-as-argument? (tree item)
  "[Clyc] Is ITEM somewhere in TREE in a place other than the head of a list?"
  (and (consp tree)
       (or (and (listp (cdr tree))
                (some (lambda (x) (eq x item)) (ignore-errors (cdr tree))))
           (clyc-tree-has-as-argument? (car tree) item)
           (and (consp (cdr tree))
                (some (lambda (x) (clyc-tree-has-as-argument? x item))
                      (ignore-errors (cdr tree)))))))

(defun clyc-nart-mentions-through-nart? (nart source-fort)
  "[Clyc] Does the function term NART mention SOURCE-FORT only inside a function term it holds?
(One that also names it directly is made anew: merge 55 has (#$CollectionUnionFn
(#$TheSet <it> (#$SolutionFn <it> #$SulfurTrioxide))) for the kept term.)"
  (and (nart-p nart)
       (not (clyc-tree-has? (nart-hl-formula nart) source-fort))
       (some (lambda (arg)
               (expression-find-if
                (lambda (x) (and (nart-p x) (expression-find source-fort (nart-expand x) t)))
                arg nil))
             (rest (nart-hl-formula nart)))))

(defvar *clyc-merge-nested-terms?* nil
  "[Clyc] Does a merge make anew the function terms that mention the going term only through another function term?")

(defun clyc-rewrite-source-assertions (source-fort)
  (let ((assertions (with-every-mt-relevant (gather-index source-fort t))))
    ;; [Clyc] 2026-12-29 (countforms-test.sh mergesweep1, merge 12, and a
    ;; probe on new terms): an assertion that mentions the term only nested
    ;; inside a formula argument (it is in the term's "other" index and no
    ;; other) is not moved by the server: (#$expansion R (#$implies ...
    ;; (P :ARG1 :ARG2))) stays behind when P is merged away and goes with
    ;; it, and so do the rules that conclude (#$trueSentence
    ;; (#$thereExistAtLeast ...)) when #$thereExistAtLeast is merged away
    ;; (Clyc moved them, which made two skolem functions and 47 more
    ;; assertions). The #$termOfUnit facts are the exception: the function
    ;; terms that mention the term are made anew.
    ;; [Clyc] 2026-12-29, later (mergesweep1, merges 105 and 121): that is so
    ;; for a predicate or a quantifier, which is nested as the operator of a
    ;; sentence. A function nested in a term is moved: the server has the
    ;; rules about (#$evaluate ?X (#$SetOrCollectionDifferenceFn ?A ?B)) again
    ;; for the kept function, and the rule that ends in (#$TimesFn ?X ?Y)
    ;; for #$xor.
    (when (and *clyc-merging?*
               (not (ignore-errors (non-predicate-function? source-fort))))
      (let ((other (ignore-errors (with-every-mt-relevant (gather-other-index source-fort)))))
        (when other
          (let ((elsewhere (clyc-assertions-indexed-outside-other source-fort)))
            (setf assertions
                  (remove-if (lambda (assertion)
                               (and (member assertion other)
                                    (not (term-of-unit-assertion-p assertion))
                                    (not (gethash assertion elsewhere))
                                    ;; [Clyc] 2026-12-30 (mergesweep2, merge
                                    ;; 14): and only as an operator. Where it
                                    ;; is an argument inside a term the fact
                                    ;; is moved: the server has
                                    ;; (#$partitionedInto #$PhysicalEvent
                                    ;; (#$TheSet KEPT KEPT)).
                                    (not (ignore-errors
                                          (clyc-tree-has-as-argument?
                                           (assertion-el-formula assertion) source-fort)))))
                             assertions))))))
    (when *clyc-merging?*
      (let ((seen (list source-fort))
            (frontier (list source-fort)))
        (loop while frontier
              do (let ((next nil))
                   (dolist (fort frontier)
                     (dolist (nart (ignore-errors (dependent-narts fort)))
                       (unless (member nart seen)
                         (push nart seen)
                         ;; [Clyc] 2026-12-30 (mergesweep1, merges 82 and
                         ;; 152): one level only. The server does not make
                         ;; anew a function term that holds a function term
                         ;; that mentions the going term ((#$CollectionUnionFn
                         ;; (#$TheSet (#$ComputerCodeTypeByLanguageFn <it>)
                         ;; ...))): it and its facts go with the term. This
                         ;; went on down through every level.
                         (when *clyc-merge-nested-terms?*
                           (push nart next))
                         (setf assertions
                               (append assertions
                                       (with-every-mt-relevant (gather-index nart t)))))))
                   (setf frontier next)))))
    ;; [Clyc] 2026-12-29: each assertion at its first place in the order
    ;; (it was the last), so that the term's own facts, its #$termOfUnit
    ;; facts first, come before those of the function terms that mention it.
    ;; [Clyc] 2026-12-30 (mergesweep1, merges 82 and 178): and a fact that
    ;; names such a nested term is not moved either: (#$genls (F <it>)
    ;; (#$CollectionUnionFn (#$TheSet (F <it>) ...))) goes with the term, and
    ;; the server makes no union term for the kept one.
    (when (and *clyc-merging?* (not *clyc-merge-nested-terms?*))
      (setf assertions
            (remove-if (lambda (assertion)
                         (ignore-errors
                          (expression-find-if
                           (lambda (x)
                             (and (nart-p x)
                                  (clyc-nart-mentions-through-nart? x source-fort)))
                           (assertion-cnf assertion) nil)))
                       assertions)))
    (remove-duplicates assertions :from-end t)))

;; [Clyc] NEW 2026-12-29 (countforms-test.sh mergesweep1, merges 12 and 39,
;; read with iddiff.sh; probe circ). A deduced fact of the term that goes,
;; whose sentence the kept term already has, gives the kept term's fact the
;; same deduction; a support that is a fact of the going term not yet come
;; to in the order stays as it is, and the deduction goes when that fact is
;; killed. The server shows it where both terms have the pair (#$arg1Isa F C)
;; and (#$argIsa F 1 C) each deduced from the other and nothing else:
;; #$ReadDirFn merged into #$LockFileFn takes the three such pairs of
;; #$LockFileFn away. Losing an argument makes the truth maintenance look
;; at the pair, and it finds that nothing holds it up (as it does when an
;; asserted argument is put on one of the two and taken off again, on both
;; systems). The stripped SUBSTITUTE-DEDUCTION takes a map from old to new
;; assertions, which fits: a support with no entry yet is left alone.
(defun clyc-merge-deduced-fact (assertion source-fort target-fort done)
  (when (and (gaf-assertion? assertion)
             (not (asserted-assertion? assertion))
             (not (term-of-unit-assertion-p assertion))
             (not (clyc-merge-inside-other-nart? assertion source-fort)))
    (let* ((formula (clyc-merge-source-in-tree (assertion-el-formula assertion) source-fort))
           (new-formula (subst target-fort source-fort formula :test #'equal))
           ;; [Clyc] 2026-12-30 (nartmerge1): a going function term's own
           ;; #$termOfUnit fact, as a support, has the kept term's for its
           ;; counterpart ((#$isa (#$AirForceFn #$Afghanistan) #$AirForce),
           ;; deduced from it and #$resultIsa, is moved by the server).
           (source-tou (nart-term-of-unit-assertion-of source-fort))
           (target-tou (and source-tou (nart-term-of-unit-assertion-of target-fort)))
           ;; [Clyc] 2026-12-30 (nartmerge2, merge 8): a deduced fact
           ;; stored in a going microtheory is moved to the kept one, and
           ;; so are its supports there.
           (new-mt (if (eq (assertion-mt assertion) source-fort)
                       target-fort
                       (assertion-mt assertion)))
           (changed? (or (not (equal formula new-formula))
                         (not (eq new-mt (assertion-mt assertion)))))
           (kept (and changed?
                      (not (expression-find source-fort new-formula t))
                      (ignore-errors (find-assertion-cycl new-formula new-mt)))))
      ;; [Clyc] 2026-12-30 (mergesweep3, merge 86): and when every support
      ;; has its counterpart the kept term's fact gets the deduction too,
      ;; and is made if it is not there. The server's moved facts have each
      ;; deduction the old ones had ((#$arg1Format P #$IntervalEntry) with
      ;; two where Clyc had one).
      (when (and changed?
                 (not (expression-find source-fort new-formula t))
                 (not (eq kept assertion))
                 (or (null kept) (valid-assertion kept)))
        (dolist (deduction (copy-list (assertion-arguments assertion)))
          (when (deduction-p deduction)
            (let* ((left-behind? nil)
                   (ok? t)
                   (supports
                     (mapcar (lambda (support)
                               (cond ((not (assertion-p support))
                                      (let ((hl (if (kb-hl-support-p support)
                                                    (kb-hl-support-hl-support support)
                                                    support)))
                                        (when (expression-find source-fort hl t)
                                          (setf ok? nil))
                                        hl))
                                     ((and source-tou (eq support source-tou))
                                      (unless (and target-tou (valid-assertion target-tou))
                                        (setf ok? nil))
                                      target-tou)
                                     ((and (not (expression-find source-fort (assertion-formula support) t))
                                           (not (eq (assertion-mt support) source-fort)))
                                      support)
                                     ((gethash support done)
                                      (let ((moved (and (gaf-assertion? support)
                                                        (ignore-errors
                                                         (find-assertion-cycl
                                                          (subst target-fort source-fort
                                                                 (clyc-merge-source-in-tree
                                                                  (assertion-el-formula support)
                                                                  source-fort)
                                                                 :test #'equal)
                                                          (if (eq (assertion-mt support) source-fort)
                                                              target-fort
                                                              (assertion-mt support)))))))
                                        (unless (and moved (valid-assertion moved))
                                          (setf ok? nil))
                                        moved))
                                     (t (setf left-behind? t)
                                        support)))
                             (deduction-supports deduction))))
              (cond ((and ok? kept (or left-behind? *clyc-merge-moves-deductions?*))
                     (hl-add-argument (create-deduction-spec supports)
                                      (assertion-cnf kept)
                                      (assertion-mt kept)
                                      (assertion-direction kept)))
                    ((and ok? (not left-behind?) *clyc-merge-moves-deductions?*)
                     (let ((moved-cnf (catch :clyc-merge-no-term
                                        (clyc-merge-moved-tree (assertion-cnf assertion)
                                                               source-fort target-fort))))
                       (unless (eq moved-cnf :none)
                         (hl-add-argument (create-deduction-spec supports)
                                          moved-cnf
                                          new-mt
                                          (assertion-direction assertion)))))))))))))

(defvar *clyc-merge-moves-deductions?* t)

(defvar *clyc-merge-done* nil "The facts of the going term a merge has come to so far.")

(defun cyc-rewrite-unjournalled (source-fort target-fort)
  "[Cyc] 'moves' all asserted arguments from SOURCE-FORT to TARGET-FORT @return fort-p; TARGET-FORT"
  (dolist (assertion (clyc-rewrite-source-assertions source-fort))
    (when (and *clyc-merging?* *clyc-merge-done* (valid-assertion? assertion))
      (ignore-errors
       (clyc-merge-deduced-fact assertion source-fort target-fort *clyc-merge-done*))
      (setf (gethash assertion *clyc-merge-done*) t))
    ;; [Clyc] 2026-12-29 (countforms-test.sh mergesweep1, merge 3): in a
    ;; merge the function term that names the kept term is made when the
    ;; #$termOfUnit fact of the one naming the term that goes comes up, in
    ;; its place in the order, not later when a moved fact first uses it.
    ;; The server shows it: (#$IndirectlyCausalFn KEPT) gets no
    ;; #$indirectlyCausalSpecializationPred fact (the hook of
    ;; #$functionCorrespondingPredicate-Canonical wants KEPT to be a
    ;; #$GenericCausationPredicate, which it becomes only when the #$isa
    ;; facts have been moved, after the #$termOfUnit facts).
    (when (and *clyc-merging?*
               (valid-assertion? assertion)
               (term-of-unit-assertion-p assertion))
      (let* ((naut (clyc-merge-source-in-tree
                    (ignore-errors (third (assertion-el-formula assertion))) source-fort))
             (new-naut (and (consp naut)
                            ;; (a going function term: no counterparts,
                            ;; see CLYC-MERGE-INSIDE-OTHER-NART?)
                            (not (nart-p source-fort))
                            (subst target-fort source-fort naut :test #'equal))))
        ;; (in canonical form: the arguments of a commutative function in
        ;; their order, as (#$UnitProductFn #$SquareInch KEPT))
        (when new-naut
          (let ((canonical (ignore-errors (nart-expand (let ((*clyc-czer-create-narts?* nil))
                                                         (canonicalize-term new-naut))))))
            (when (and (consp canonical) (equal (car canonical) (car new-naut)))
              (setf new-naut canonical))))
        ;; [Clyc] 2026-12-30 (mergesweep2, merge 83): no term of a kept
        ;; function that is an #$UnreifiableFunction. The server makes none
        ;; when the reifiable #$RelativeGenericValueFn is merged into
        ;; #$NumericLikelihoodFn; the eight terms and their facts are gone.
        (when (and new-naut
                   (eq (car new-naut) target-fort)
                   (ignore-errors (isa-in-any-mt? target-fort #$UnreifiableFunction)))
          (setf new-naut nil))
        (when (and new-naut (not (equal new-naut naut)))
          ;; (with its forward inference run at once, while the kept term
          ;; is still what it was: left in the queue, the forward rule on
          ;; #$termOfUnit ran after the #$isa facts had been moved)
          (unless (ignore-errors (find-nart new-naut))
            (ignore-errors
             ;; (and with the type checks off, as for the moved facts
             ;; below: the server gives (#$ThePartition KEPT KEPT) its
             ;; #$resultIsa types, which a checked forward step refuses)
             (let ((*forward-inference-environment* (get-forward-inference-environment))
                   (*check-arg-types?* nil)
                   (*at-check-arg-types?* nil)
                   (*check-wff-semantics?* nil)
                   (*check-wff-coherence?* nil)
                   (*check-var-types?* nil)
                   (*at-check-relator-constraints?* nil)
                   (*at-check-arg-format?* nil)
                   (*suspend-sbhl-type-checking?* t))
               (cyc-find-or-create-nart new-naut)
               (perform-forward-inference)))
            (ignore-errors
             (clyc-move-term-of-unit-dependents assertion new-naut source-fort target-fort))))))
    (when (and (valid-assertion? assertion) (asserted-assertion? assertion)
               ;; (a function term that mentions the source gets its own
               ;; #$termOfUnit fact when it is made anew)
               (not (and *clyc-merging?* (term-of-unit-assertion-p assertion))))
      (let ((formula (clyc-merge-source-in-tree (assertion-el-formula assertion) source-fort))
            (mt (assertion-mt assertion))
            (strength (assertion-strength assertion))
            (direction (assertion-direction assertion)))
        (when (and formula (or *clyc-merging?* (not (eq mt source-fort)))
                   (not (clyc-merge-inside-other-nart? assertion source-fort))
                   ;; [Clyc] 2026-12-26: a merge leaves the comments of the
                   ;; term that goes behind, whether or not the kept term
                   ;; has one (server, fresh terms and steps test sampmerge)
                   (not (and *clyc-merging?*
                             (consp formula)
                             ;; (and its #$quotedIsa facts: they are
                             ;; about the term, not about what it denotes)
                             ;; (and its #$rewriteOf fact: the server does
                             ;; not make the kept term the rewrite of the
                             ;; function term, which would carry all that
                             ;; term's facts over to it)
                             (member (car formula) (list #$comment #$quotedIsa #$rewriteOf))
                             (eq source-fort (second formula))))
                   ;; [Clyc] 2026-12-29 (mergesweep1, merge 36): nor any
                   ;; #$rewriteOf fact, wherever the term is in it. The
                   ;; server leaves (#$rewriteOf #$SquareInch
                   ;; (#$UnitProductFn #$Inch #$Inch)) behind when #$Inch
                   ;; is merged away, and what rested on it goes.
                   (not (and *clyc-merging?*
                             (consp formula)
                             (eq (car formula) #$rewriteOf)))
                   ;; [Clyc] 2026-12-29, later (mergesweep1, merge 12): the
                   ;; three cases above are one rule. A fact that has the
                   ;; term in an argument place its predicate quotes
                   ;; (#$quotedArgument) is about the term and stays behind:
                   ;; the server leaves the #$genFormat, #$genKeyword and
                   ;; #$oldConstantName facts of #$thereExistAtLeast.
                   (not (and *clyc-merging?*
                             (consp formula)
                             (fort-p (car formula))
                             (loop for arg in (cdr formula)
                                   for argnum from 1
                                   thereis (and (eq arg source-fort)
                                                (ignore-errors
                                                 (quoted-argument? (car formula) argnum))))))
                   ;; (and the comment of a function term that mentions it:
                   ;; merge 57 leaves the comment of (#$JobFn <going term>)
                   ;; behind. Not so for the other quoting predicates: with
                   ;; every quoted place treated so, eight merges and four
                   ;; lines of sampmergep were lost.)
                   ;; (2026-12-30, mergesweep3 merges 11 and 90: and its
                   ;; #$quotedIsa facts.)
                   (not (and *clyc-merging?*
                             (consp formula)
                             (member (car formula) (list #$comment #$quotedIsa))
                             (consp (second formula))
                             (expression-find source-fort (second formula) t))))
          (let ((new-formula (subst target-fort source-fort formula :test #'equal))
                ;; [Clyc] 2026-12-30 (mergesweep1, merge 103): a fact in a
                ;; microtheory that names the going term is moved to the
                ;; same microtheory of the kept term. The server has
                ;; (#$broaderTerm #$EiffelTower #$France) in (#$MtSpace
                ;; #$FranceGeographyMt (#$MtTimeWithGranularityDimFn
                ;; #$TheTwentyFirstCenturyCE #$TimePoint)) after the
                ;; twentieth century is merged into the twenty-first.
                ;; (Not when the going term is the function of a term in
                ;; the microtheory: with #$EndFn merged away the server
                ;; leaves the three facts in such microtheories, merge 138.)
                ;; (And a microtheory that is itself a function term that
                ;; mentions it: the facts in (#$MappingMtFn <going term>) are
                ;; in (#$MappingMtFn KEPT) on the server, mergesweep3 merge
                ;; 125.)
                (new-mt (cond ((and *clyc-merging?* (eq mt source-fort))
                               ;; [Clyc] 2026-12-30 (nartmerge2, merge 8):
                               ;; the facts stored in a going microtheory
                               ;; are moved to the kept one (the server:
                               ;; 1,498 of them).
                               target-fort)
                              ((and *clyc-merging?* (consp mt)
                                    (not (ignore-errors (non-predicate-function? source-fort))))
                               (subst target-fort source-fort mt :test #'equal))
                              ((and *clyc-merging?* (nart-p mt)
                                    (expression-find source-fort (nart-expand mt) t))
                               (let ((moved (catch :clyc-merge-no-term
                                              (clyc-merge-moved-tree mt source-fort target-fort))))
                                 (if (nart-p moved) moved mt)))
                              (t mt))))
            ;; [Clyc] 2026-12-29 (mergesweep1, merge 22): a fact with
            ;; variables in it (they are quoted there, as in
            ;; (#$reformulatorEquals (#$PerFn ?X ?X) #$Unity)) is moved as it
            ;; is stored. Asserted anew from its sentence, the variables
            ;; would be read as a rule's when the kept predicate does not
            ;; quote that argument, and the server has the moved fact as a
            ;; fact: (#$expansion (#$PerFn ?X ?X) #$Unity).
            (when (and *clyc-merging?*
                       (not (equal new-formula formula))
                       (gaf-assertion? assertion)
                       (expression-find-if #'el-var? formula t)
                       (not (expression-find-if #'nart-p (assertion-cnf assertion) t)))
              ;; [Clyc] 2026-12-30 (mergesweep2, merge 126): not when the
              ;; kept term is the fact's predicate and takes another number
              ;; of arguments. Twenty ternary #$reformulationPrecondition
              ;; facts merged into a unary predicate are gone on the server.
              (unless (and (consp new-formula)
                           (eq (first new-formula) target-fort)
                           (let ((arity (ignore-errors (arity target-fort))))
                             (and (integerp arity)
                                  (/= arity (length (rest new-formula))))))
              (ignore-errors
               (let ((*check-arg-types?* nil)
                     (*at-check-arg-types?* nil)
                     (*check-wff-semantics?* nil)
                     (*check-wff-coherence?* nil)
                     (*check-var-types?* nil)
                     (*at-check-relator-constraints?* nil)
                     (*at-check-arg-format?* nil)
                     (*suspend-sbhl-type-checking?* t))
                 (hl-add-argument (create-asserted-argument-spec strength)
                                  (subst target-fort source-fort (assertion-cnf assertion)
                                         :test #'equal)
                                  mt direction))))
              (setf new-formula formula))
            (unless (and (equal new-formula formula) (equal new-mt mt))
              ;; The server moves a fact without checking it against what
              ;; the target already is: an essay merged into a novel leaves
              ;; a term of both, disjoint, types (steps-test.sh edscen).
              ;; The checks are off as they are in fi-kill-int.
(let ((clyc-there-before? (and *clyc-merging?*
                                              (ignore-errors (find-assertion-cycl new-formula new-mt)))))
                            (let ((*check-arg-types?* nil)
                    (*at-check-arg-types?* nil)
                    (*check-wff-semantics?* nil)
                    (*check-wff-coherence?* nil)
                    (*check-var-types?* nil)
                    (*at-check-relator-constraints?* nil)
                    (*at-check-arg-format?* nil)
                    (*suspend-sbhl-type-checking?* t))
                (or (cyc-assert new-formula new-mt (list :strength strength :direction direction))
                    ;; [Clyc] 2026-12-30 (mergesweep2, merge 6): a fact
                    ;; the assert refuses even so is stored as it stands.
                    ;; A binary function merged into a unary one leaves
                    ;; terms of the unary function with two arguments, and
                    ;; the server has the facts about them, asserted:
                    ;; (#$genls (#$CollectionIntersectionFn #$FusionEvent
                    ;; (#$TheSet #$HeatProductionProcess)) #$FusionEvent).
                    (and *clyc-merging?*
                         *clyc-merge-stores-refused-facts?*
                         (gaf-assertion? assertion)
                         ;; (not when the kept term is the fact's own
                         ;; predicate: the 96 #$arg4Format facts that
                         ;; would be binary #$argFormat ones are gone on
                         ;; the server, merge 154)
                         (not (and (consp new-formula) (eq (first new-formula) target-fort)))
                         ;; (nor when the kept term is an unreifiable
                         ;; function: its terms have no facts, merge 83)
                         (not (ignore-errors (isa-in-any-mt? target-fort #$UnreifiableFunction)))
                         (ignore-errors
                          (let ((cnf (catch :clyc-merge-no-term
                                       (clyc-merge-moved-tree (assertion-cnf assertion)
                                                              source-fort target-fort))))
                            (and (consp cnf)
                                 (not (expression-find source-fort cnf t))
                                 (hl-add-argument (create-asserted-argument-spec strength)
                                                  cnf new-mt direction)))))))
              (when (and *clyc-merging?* (or *clyc-merge-moves-dependents-of-old-facts?* (not clyc-there-before?)))
                (ignore-errors
                 (clyc-move-dependents assertion formula new-formula new-mt source-fort target-fort))))))))))
  target-fort)

;; [Clyc] 2026-12-26: in a merge the conclusions that rest on a moved fact
;; are kept: each gets the same deduction with the new fact in the old one's
;; place and the kept term for the term that goes. Fitted to the server
;; (steps test sampmerge, :M62): merging a collection that has three
;; asserted specs, each moved (#$genls <spec> <it>) has nine dependents
;; after the merge where it had twelve, made anew: the six for
;; (#$isa <spec> #$Collection) and three of the six for
;; (#$isa <it> #$Collection). The three that go have an HL support that
;; names the term outside the moved sentence ((#$argN <it> 2 (#$genls
;; <spec> <it>))). A plain assert of the moved fact draws none of these,
;; on either system, so it is not ordinary forward inference.
;; [Clyc] 2026-12-29 (mergesweep1, merge 50, read with deds.sh): a function
;; term that mentions the going term is replaced by the one that names the
;; kept term, when that exists. The server has (#$prettyString <new term>
;; "Data summarization in Excel") both asserted and deduced from the moved
;; #$prettyString-Canonical fact, as the old term had it. Returns TREE moved,
;; or :NONE when a function term in it has no counterpart.
(defun clyc-merge-moved-tree (tree source-fort target-fort)
  (cond ((eq tree source-fort) target-fort)
        ((nart-p tree)
         (let ((el (nart-expand tree)))
           (if (expression-find source-fort el t)
               (let* ((new-el (subst target-fort source-fort el :test #'equal))
                      (new (or (ignore-errors (find-nart new-el))
                               (ignore-errors
                                (let ((canonical (let ((*clyc-czer-create-narts?* nil))
                                                   (canonicalize-term new-el))))
                                  (if (nart-p canonical)
                                      canonical
                                      (find-nart (nart-expand canonical))))))))
                 (if (nart-p new) new (throw :clyc-merge-no-term :none)))
               tree)))
        ((consp tree)
         (cons (clyc-merge-moved-tree (car tree) source-fort target-fort)
               (clyc-merge-moved-tree (cdr tree) source-fort target-fort)))
        (t tree)))

(defun clyc-merge-counterpart (assertion source-fort target-fort)
  "[Clyc] The kept term's assertion that ASSERTION, a fact about the going term, has become, or NIL."
  (ignore-errors
   (and *clyc-merge-maps-other-supports?*
        (gaf-assertion? assertion)
        (let* ((formula (assertion-el-formula assertion))
               (new-formula (subst target-fort source-fort formula :test #'equal))
               (moved (and (not (equal formula new-formula))
                           (not (expression-find source-fort new-formula t))
                           (find-assertion-cycl new-formula (assertion-mt assertion)))))
          (and moved (valid-assertion moved) (not (eq moved assertion)) moved)))))

(defvar *clyc-merge-maps-other-supports?* t)
(defvar *clyc-merge-stores-refused-facts?* t)

(defun clyc-move-dependents (old-assertion old-formula new-formula mt source-fort target-fort)
  (let ((new-assertion (find-assertion-cycl new-formula mt)))
    (when (and new-assertion (not (eq new-assertion old-assertion)))
      (dolist (deduction (copy-list (assertion-dependents old-assertion)))
        (let ((concluded (deduction-assertion deduction)))
          (when (and (assertion-p concluded)
                     (valid-assertion concluded)
                     ;; (not a conclusion about a function term that
                     ;; mentions the term)
                     (expression-find source-fort
                                      (subst target-fort source-fort
                                             (assertion-formula concluded))
                                      t))
            ;; (unless that term has its counterpart: see above)
            (ignore-errors
             (let ((moved-cnf (catch :clyc-merge-no-term
                                (clyc-merge-moved-tree (assertion-cnf concluded)
                                                       source-fort target-fort)))
                   (keep? t))
               (unless (eq moved-cnf :none)
                 (let ((supports
                         (mapcar (lambda (support)
                                   (cond ((eq support old-assertion) new-assertion)
                                         ((assertion-p support)
                                          (when (expression-find source-fort (assertion-formula support) t)
                                            (setf keep? nil))
                                          support)
                                         (t (setf keep? nil) support)))
                                 (deduction-supports deduction))))
                   (when keep?
                     (hl-add-argument (create-deduction-spec supports)
                                      moved-cnf
                                      (assertion-mt concluded)
                                      (assertion-direction concluded))))))))
          (when (and (assertion-p concluded)
                     (valid-assertion concluded)
                     (not (expression-find source-fort
                                           (subst target-fort source-fort
                                                  (assertion-formula concluded))
                                           t)))
            (let* ((keep? t)
                   (supports
                     (mapcar (lambda (support)
                               (cond ((eq support old-assertion) new-assertion)
                                     ((assertion-p support)
                                      ;; [Clyc] 2026-12-30 (mergesweep3,
                                      ;; merge 86): another fact about the
                                      ;; going term is replaced by the kept
                                      ;; term's, when that is there already.
                                      ;; The server's moved facts have each
                                      ;; deduction the old ones had
                                      ;; ((#$arg1Format P #$IntervalEntry)
                                      ;; with two, Clyc one).
                                      (if (expression-find source-fort (assertion-formula support) t)
                                          (let ((moved (clyc-merge-counterpart
                                                        support source-fort target-fort)))
                                            (cond (moved moved)
                                                  (t (setf keep? nil) support)))
                                          support))
                                     (t
                                      (let ((hl (if (kb-hl-support-p support)
                                                    (kb-hl-support-hl-support support)
                                                    support)))
                                        (when (expression-find
                                               source-fort
                                               (subst :moved old-formula hl :test #'equal)
                                               t)
                                          (setf keep? nil))
                                        (subst target-fort source-fort hl :test #'equal)))))
                             (deduction-supports deduction))))
              (when keep?
                (hl-add-argument (create-deduction-spec supports)
                                 (subst target-fort source-fort (assertion-cnf concluded))
                                 (assertion-mt concluded)
                                 (assertion-direction concluded))))))))))

;; [Clyc] NEW 2026-12-29 (countforms-test.sh mergesweep1, merges 3, 4, 5 and
;; 7, read with iddiff.sh). In a merge the #$termOfUnit fact of a function
;; term that mentions the term that goes is treated as the other moved facts
;; are: what was concluded from it is concluded again, with the same supports,
;; for the function term that names the kept term, in the microtheory the old
;; conclusion was in. The server shows it: merging #$CreditCardWithAnnualFee
;; away leaves (#$isa (#$ThePartition KEPT KEPT) #$DisjointSetOrCollectionType)
;; twice, in #$BaseKB from the forward step when the new term was made and in
;; #$UniversalVocabularyMt where the old term had it, both from the same
;; supports; and (#$IndirectlyCausalFn KEPT) is a #$CausationPredicate as the
;; old term was, which the forward step alone does not conclude.
(defun clyc-move-term-of-unit-dependents (old-tou new-naut source-fort target-fort)
  (let* ((old-nart (second (assertion-formula old-tou)))
         (new-nart (find-nart new-naut))
         (new-tou (and (nart-p new-nart)
                       (first (remove-if-not
                               #'term-of-unit-assertion-p
                               (with-every-mt-relevant
                                 (gather-gaf-arg-index new-nart 1 #$termOfUnit nil nil)))))))
    (when (and (nart-p old-nart) new-tou (not (eq old-nart new-nart)))
      (flet ((moved (tree)
               (subst new-nart old-nart
                      (subst target-fort source-fort tree :test #'equal)
                      :test #'eq)))
        (dolist (deduction (copy-list (assertion-dependents old-tou)))
          (let ((concluded (deduction-assertion deduction)))
            (when (and (assertion-p concluded) (valid-assertion concluded))
              (let* ((keep? t)
                     (supports
                       (mapcar (lambda (support)
                                 (cond ((eq support old-tou) new-tou)
                                       ((assertion-p support)
                                        ;; another fact about the old term
                                        ;; or the term that goes: not this
                                        ;; deduction's business
                                        (when (or (expression-find source-fort (assertion-formula support) t)
                                                  (expression-find old-nart (assertion-formula support) t))
                                          (setf keep? nil))
                                        support)
                                       (t (moved (if (kb-hl-support-p support)
                                                     (kb-hl-support-hl-support support)
                                                     support)))))
                               (deduction-supports deduction))))
                (when keep?
                  (hl-add-argument (create-deduction-spec supports)
                                   (moved (assertion-cnf concluded))
                                   (assertion-mt concluded)
                                   (assertion-direction concluded)))))))))))

;; [Clyc] RECONSTRUCTED 2026-12-29 (countforms-test.sh mergesweep1, merges 3
;; and 25, read with deds.sh). Stripped in LarKC (fi.lisp names it, no body).
;; A stored HL support that mentions the term that goes is made again for
;; the kept term, with the same justification, each fact in it replaced by
;; the moved fact. The server shows it: #$causes-SitProp has the stored
;; support (:isa (#$isa #$causes-SitProp #$BinaryRelation)), and after it is
;; merged into #$hopedProp there is a new deduction from (#$genls
;; #$BinaryPredicate #$BinaryRelation) and (#$isa #$hopedProp
;; #$BinaryPredicate), though nothing new rests on that support.
(defun merge-dependent-kb-hl-supports (kill-fort keep-fort)
  (dolist (kb-hl-support (copy-list (find-kb-hl-supports-mentioning-term kill-fort)))
    (ignore-errors
     (let* ((old (kb-hl-support-hl-support kb-hl-support))
            (new (subst keep-fort kill-fort old :test #'equal))
            (argument (kb-hl-support-content-get-argument (kb-hl-support-content kb-hl-support)))
            (ok? (and (hl-support-p old)
                      (hl-support-p new)
                      (not (equal old new))
                      (not (expression-find kill-fort new t))
                      (deduction-p argument)
                      (not (find-kb-hl-support new))))
            (justification nil))
       (when ok?
         (dolist (support (deduction-supports argument))
           (cond ((assertion-p support)
                  (if (expression-find kill-fort (assertion-formula support) t)
                      (let ((moved (and (gaf-assertion? support)
                                        (find-assertion-cycl
                                         (subst keep-fort kill-fort (assertion-el-formula support)
                                                :test #'equal)
                                         (assertion-mt support)))))
                        (if (and moved (valid-assertion moved))
                            (push moved justification)
                            (setf ok? nil)))
                      (push support justification)))
                 (t
                  (let ((moved (subst keep-fort kill-fort
                                      (if (kb-hl-support-p support)
                                          (kb-hl-support-hl-support support)
                                          support)
                                      :test #'equal)))
                    (if (expression-find kill-fort moved t)
                        (setf ok? nil)
                        (push moved justification))))))
         (when (and ok? justification)
           (create-kb-hl-support new (nreverse justification))))))))

;; [Clyc] 2026-12-30: journalled as (:rewrite FROM TO) when called by itself.
(defun cyc-rewrite (source-fort target-fort)
  "[Cyc] 'moves' all asserted arguments from SOURCE-FORT to TARGET-FORT @return fort-p; TARGET-FORT"
  ;; [Clyc] 2026-12-30 (api-errkind-sweep.sh): only a term of the KB can be
  ;; rewritten. (cyc-rewrite 5 :foo) copied every fact that mentions 5, about
  ;; 3,500 of them, with :foo in its place; the server signals an error.
  (unless (and (fort-p source-fort) (valid-fort? source-fort)
               (fort-p target-fort) (valid-fort? target-fort)
               (not (eq source-fort target-fort)))
    (error "CYC-REWRITE: ~s and ~s are not two terms of the KB" source-fort target-fort))
  (let ((journal-from (ignore-errors (kb-journal-term source-fort)))
        (journal-to (ignore-errors (kb-journal-term target-fort))))
    (with-kb-journal-entry (result (list :rewrite journal-from journal-to))
      (setf result (cyc-rewrite-unjournalled source-fort target-fort)))))

(defun cyc-merge (kill-fort keep-fort)
  "[Cyc] Move asserted assertions on KILL-TERM onto KEEP-TERM before killing KILL-TERM. @return fort-p; KEEP-FORT"
  ;; [Clyc] 2026-12-30: one journal entry for the whole merge. Its parts were
  ;; written one by one (the asserts of the moved facts, the kill), and a
  ;; replay then put each moved fact through the checks of an ordinary
  ;; assert, which a merge does not make: of 1,815 entries from 23 merges 56
  ;; failed, and the replayed KB had 115 assertions fewer.
  ;; [Clyc] 2026-12-30 (api-errkind-sweep.sh): NIL, and nothing done, unless
  ;; both are terms of the KB, as on the server. (cyc-merge 5 :foo) rewrote
  ;; every fact that mentions 5.
  ;; (illops3) A function term written out is its stored term, as on the
  ;; server. A term merged into itself is NIL there and nothing happens: here
  ;; it was killed.
  (when (consp kill-fort) (setf kill-fort (ignore-errors (find-nart kill-fort))))
  (when (consp keep-fort) (setf keep-fort (ignore-errors (find-nart keep-fort))))
  (unless (and (fort-p kill-fort) (valid-fort? kill-fort)
               (fort-p keep-fort) (valid-fort? keep-fort)
               (not (eq kill-fort keep-fort)))
    (return-from cyc-merge nil))
  (let ((journal-going (ignore-errors (kb-journal-term kill-fort)))
        (journal-kept (ignore-errors (kb-journal-term keep-fort))))
    (with-kb-journal-entry (result (list :merge journal-going journal-kept))
      (let ((*clyc-merging?* t)
            (*clyc-type-test-exempt-term* (and (nart-p keep-fort) (not (nart-p kill-fort)) keep-fort))
            (*clyc-merge-done* (make-hash-table :test #'eq)))
        (cyc-rewrite kill-fort keep-fort)
        (merge-dependent-kb-hl-supports kill-fort keep-fort))
      (cyc-kill kill-fort)
      (setf result keep-fort))))

(defun fi-merge (kill-fort keep-fort)
  (clyc-fi-expect (or (fort-p kill-fort) (consp kill-fort)) "a term" kill-fort)
  (clyc-fi-expect (or (fort-p keep-fort) (consp keep-fort)) "a term" keep-fort)
  (cyc-merge kill-fort keep-fort))

(defun cyc-remove-all-arguments (sentence &optional mt)
  "[Cyc] Remove all arguments for SENTENCE within MT, including both those arguments resulting the direct assertion of SENTENCE, and those arguments supporting SENTENCE which were derived through inference."
  ;; [Clyc] 2026-12-30: journalled, as (:remove-all SENTENCE MT), when there
  ;; was something to remove.
  ;; [Clyc] 2026-12-30 (illops3): NIL for what is no sentence, as on the
  ;; server (T came back)
  (unless (or (assertion-p sentence) (consp sentence))
    (return-from cyc-remove-all-arguments nil))
  ;; [Clyc] 2027-01-01: nor for one with a bare symbol in it
  (when (clyc-bare-symbol-sentence-not-in-kb? sentence (or mt *mt*))
    (return-from cyc-remove-all-arguments nil))
  (let ((assertion (find-assertion-cycl sentence (or mt *mt*))))
    (when assertion
      (let ((journal-sentence (ignore-errors (kb-journal-term sentence)))
            (journal-mt (ignore-errors (kb-journal-term (or mt *mt*)))))
        (with-kb-journal-entry (result (list :remove-all journal-sentence journal-mt))
          (tms-remove-assertion assertion)
          (setf result t))))
    ;; [Clyc] T also when there is nothing to remove, as on the server
    t))

(defun fi-blast (formula mt)
  "[Cyc] Remove all arguments for the FORMULA within MT."
  (cyc-remove-all-arguments formula mt))

;;; Queries in the older forms

(defun older-query-properties (backchain number time depth)
  "Query properties for the BACKCHAIN NUMBER TIME DEPTH arguments of the older
interface: BACKCHAIN is NIL for no rules, a number of rule steps, or T for no
limit."
  (declare (ignore depth))
  (append (list :max-transformation-depth
                (cond ((null backchain) 0) ((integerp backchain) backchain) (t nil)))
          (and number (list :max-number number))
          (and time (list :max-time time))
          ;; [Clyc] 2027-01-02: DEPTH is the proof depth, as on the server
          ;; ((ask-variable V S MT 1 NIL NIL 2) gives what :max-proof-depth 2
          ;; gives); it was passed over.
          (and (integerp depth) (list :max-proof-depth depth))))

(defun fi-ask (formula &optional mt backchain number time depth)
  "[Cyc] Ask for bindings for free variables which will satisfy FORMULA within MT. If BACKCHAIN is NIL, no inference is performed."
  (clyc-fi-expect (consp formula) "a formula" formula)
  (clyc-fi-expect (or (null mt) (fort-p mt) (consp mt)) "a microtheory" mt)
  (values (new-cyc-query formula mt (older-query-properties backchain number time depth))))

(defun query-template (template sentence &optional mt query-properties)
  "[Cyc] Ask SENTENCE in MT. Return results of substituting bindings into TEMPLATE."
  ;; [Clyc] One result for each answer, the same one twice when two answers
  ;; differ only in a variable the template leaves out: so the server, for
  ;; this and for ask-template; query-variable and ask-variable give each
  ;; value once (steps-test.sh fiscen).
  ;; [Clyc] 2027-01-02: the halt reason is the second value of these four,
  ;; as on the server (tools/tests/askfam2-forms.txt); it was NIL.
  (multiple-value-bind (answers halt-reason)
      (new-cyc-query sentence mt query-properties)
    (values (mapcar (lambda (answer) (sublis answer template)) answers)
            halt-reason)))

(defun query-variable (variable-token sentence &optional mt query-properties)
  "[Cyc] Ask SENTENCE in MT treating VARIABLE-TOKEN as an indicator of the one free variable for which a list of answers is desired."
  (multiple-value-bind (results halt-reason)
      (query-template variable-token sentence mt query-properties)
    (values (remove-duplicates results :test #'equal) halt-reason)))

(defun ask-template (template sentence &optional mt backchain number time depth)
  "[Cyc] Ask SENTENCE in MT. Return results of substituting bindings into TEMPLATE. Deprecated in favor of query-template."
  (query-template template sentence mt (older-query-properties backchain number time depth)))

(defun ask-variable (variable-token sentence &optional mt backchain number time depth)
  "[Cyc] Ask SENTENCE in MT treating VARIABLE-TOKEN as an indicator of the one free variable for which a list of answers is desired."
  (multiple-value-bind (results halt-reason)
      (ask-template variable-token sentence mt backchain number time depth)
    (values (remove-duplicates results :test #'equal) halt-reason)))

(defun query-justified (sentence &optional mt query-properties)
  "[Cyc] Ask for bindings for free variables which will satisfy SENTENCE within MT. Returns bindings and HL supports."
  (values (new-cyc-query sentence mt (append (list :return :bindings-and-supports) query-properties))))

(defun ask-justified (sentence &optional mt backchain number time depth)
  "[Cyc] Ask for bindings for free variables which will satisfy SENTENCE within MT. Returns bindings and HL supports."
  (query-justified sentence mt (older-query-properties backchain number time depth)))

;;; Small utilities of the API

(defun nil-or-integer-p (object)
  "[Cyc] Return T iff OBJECT is either an integer or NIL"
  (or (null object) (integerp object)))

(defvar *api-user-variables-table* (make-hash-table :test #'equal))

(defun put-api-user-variable (var value)
  "[Cyc] Sets the value of a the user variable VAR to the given VALUE."
  ;; the server gives NIL (the Java client's own unit test expects it)
  (setf (gethash var *api-user-variables-table*) value)
  nil)

(defun get-api-user-variable (var)
  "[Cyc] Gets the value of a the user variable VAR."
  (values (gethash var *api-user-variables-table*)))

(defun clear-api-user-variables ()
  (clrhash *api-user-variables-table*)
  nil)

(defun valid-api-function-p (operator)
  "[Cyc] @return boolean T if APPLY or FUNCALL of that OPERATOR would succeed in the most restricted version of the API."
  (and (symbolp operator) (api-predefined-function-p operator) (fboundp operator) t))

(defun valid-api-macro-p (operator)
  "[Cyc] @return boolean T iff macro expansion of that OPERATOR would succeed in the most restricted version of the API."
  (and (symbolp operator) (ignore-errors (api-predefined-macro-p operator)) (macro-function operator) t))

(defun valid-api-operator-p (operator)
  "[Cyc] @return boolean T if APPLY or FUNCALL of that OPERATOR or use as a MACRO would success in the most restricted version of the API"
  (or (valid-api-function-p operator) (valid-api-macro-p operator)))

;;; The methods GTM dispatches to (*GT-DISPATCH-TABLE* in gt-vars.lisp). None
;;; had a body. GTM binds *GT-PRED* and the microtheory relevance and then
;;; calls one of these; each is the corresponding function above for the
;;; predicate in hand. The type checker calls :COMPLETES-CYCLE? whenever a
;;; fact of a transitive predicate is asserted, so without these no such
;;; fact could be added.

(defun gtm-superiors (node &optional mt) (declare (ignore mt)) (gt-step *gt-pred* node :up))
(defun gtm-inferiors (node &optional mt) (declare (ignore mt)) (gt-step *gt-pred* node :down))
(defun gtm-all-superiors (node &optional mt) (declare (ignore mt)) (gt-closure *gt-pred* node :up))
(defun gtm-all-inferiors (node &optional mt) (declare (ignore mt)) (gt-closure *gt-pred* node :down))
(defun gtm-all-accessible (node &optional mt) (declare (ignore mt)) (gt-all-accessible *gt-pred* node))
(defun gtm-min-superiors (node &optional mt) (declare (ignore mt)) (gt-min-superiors *gt-pred* node))
(defun gtm-max-inferiors (node &optional mt) (declare (ignore mt)) (gt-max-inferiors *gt-pred* node))
(defun gtm-co-superiors (node &optional mt) (declare (ignore mt)) (gt-co-superiors *gt-pred* node))
(defun gtm-co-inferiors (node &optional mt) (declare (ignore mt)) (gt-co-inferiors *gt-pred* node))
(defun gtm-redundant-superiors (node &optional mt) (declare (ignore mt)) (gt-redundant-superiors *gt-pred* node))
(defun gtm-redundant-inferiors (node &optional mt) (declare (ignore mt)) (gt-redundant-inferiors *gt-pred* node))
(defun gtm-all-dependent-inferiors (node &optional mt) (declare (ignore mt)) (gt-all-dependent-inferiors *gt-pred* node))
(defun gtm-roots (node &optional mt) (declare (ignore mt)) (gt-roots *gt-pred* node))
(defun gtm-leaves (node &optional mt) (declare (ignore mt)) (gt-leaves *gt-pred* node))
(defun gtm-cycles? (node &optional mt) (declare (ignore mt)) (gt-cycles? *gt-pred* node))
(defun gtm-min-nodes (nodes &optional mt) (declare (ignore mt)) (gt-min-nodes *gt-pred* nodes))
(defun gtm-min-ceilings (nodes &optional candidates mt) (declare (ignore mt)) (gt-min-ceilings *gt-pred* nodes candidates))
(defun gtm-max-floors (nodes &optional candidates mt) (declare (ignore mt)) (gt-max-floors *gt-pred* nodes candidates))
(defun gtm-has-superior? (inferior superior &optional mt) (declare (ignore mt)) (gt-has-superior? *gt-pred* inferior superior))
(defun gtm-has-inferior? (superior inferior &optional mt) (declare (ignore mt)) (gt-has-superior? *gt-pred* inferior superior))
(defun gtm-superior? (superior inferior &optional mt) (declare (ignore mt)) (gt-has-superior? *gt-pred* inferior superior))
(defun gtm-inferior? (inferior superior &optional mt) (declare (ignore mt)) (gt-has-superior? *gt-pred* inferior superior))
(defun gtm-boolean? (arg1 arg2 &optional mt) (declare (ignore mt)) (gt-has-superior? *gt-pred* arg1 arg2))
(defun gtm-any-superior-path (inferior superior &optional mt) (declare (ignore mt)) (gt-any-superior-path *gt-pred* inferior superior))
(defun gtm-why-superior? (superior inferior &optional mt) (declare (ignore mt)) (gt-why-superior? *gt-pred* superior inferior))
(defun gtm-min-superiors-excluding (inferior superior &optional mt) (declare (ignore mt)) (gt-min-superiors-excluding *gt-pred* inferior superior))
(defun gtm-max-inferiors-excluding (superior inferior &optional mt) (declare (ignore mt)) (gt-max-inferiors-excluding *gt-pred* inferior superior))

(defun gtm-completes-cycle? (fort1 fort2 &optional mt)
  "Whether (PRED FORT1 FORT2) would close a cycle: FORT1 is already above FORT2."
  (declare (ignore mt))
  (and (not (equal fort1 fort2))
       (member fort1 (gt-closure *gt-pred* fort2 :up) :test #'equal)
       t))

(defun gtm-why-completes-cycle? (fort1 fort2 &optional mt)
  (declare (ignore mt))
  (gt-why-superior? *gt-pred* fort1 fort2))

(defun gtm-compose-fn-all-superiors (node fn &optional (combine-fn 'nconc) mt)
  (declare (ignore mt))
  (gt-compose-fn-all-superiors *gt-pred* node fn combine-fn))

(defun gtm-compose-fn-all-inferiors (node fn &optional (combine-fn 'nconc) mt)
  (declare (ignore mt))
  (gt-compose-fn-all-inferiors *gt-pred* node fn combine-fn))

(defun gtm-compose-pred-all-superiors (node pred &optional (index 1) (gather 2) mt)
  (declare (ignore mt))
  (gt-compose-pred-all-superiors *gt-pred* node pred index gather))

(defun gtm-compose-pred-all-inferiors (node pred &optional (index 1) (gather 2) mt)
  (declare (ignore mt))
  (gt-compose-pred-all-inferiors *gt-pred* node pred index gather))

;;; [Clyc] NEW: four KE functions the 4.0 server defines and Clyc did not.
;;; On the server the forms without -now put the operation on the local queue;
;;; Clyc has no such queue and does it at once.

(defun ke-create (name &optional external-id)
  "[Cyc] Create a new constant named NAME."
  (ke-create-now name external-id))

(defun ke-kill (fort)
  "[Cyc] Kill FORT."
  (ke-kill-now fort))

(defun ke-unassert (formula mt)
  "[Cyc] Unassert FORMULA in MT."
  (ke-unassert-now formula mt))

(defun ke-merge (kill-fort keep-fort)
  "[Cyc] Move what is said of KILL-FORT to KEEP-FORT and kill KILL-FORT."
  (cyc-merge kill-fort keep-fort))

;;; [Clyc] NEW: kernel names with no body here that the 4.0 server defines
;;; (asked with fboundp, then for their argument counts).

(defun closed-query-success-token ()
  "[Cyc] What a closed query that succeeds returns: (NIL)."
  *closed-query-success-token*)

(defun sentence-assertions (sentence mt)
  "[Cyc] The assertions of SENTENCE in MT."
  (ignore-errors (find-kb-assertions sentence mt)))

(defun ke-unassert-assertion-now (assertion)
  "[Cyc] Unassert ASSERTION now."
  (and (assertion-p assertion)
       (valid-assertion? assertion)
       (cyc-unassert assertion (assertion-mt assertion))))

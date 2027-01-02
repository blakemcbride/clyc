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

(defvar *abnormality-checking-enabled* t
  "[Cyc] When non-nil, #$abnormal reasoning is performed to defeat proofs.")

(defparameter *abnormality-except-support-enabled* t
  "[Cyc] When non-nil, support #$except abnormality checking.")

(defun abnormality-except-support-enabled? ()
  *abnormality-except-support-enabled*)

(defun rule-has-exceptions? (rule)
  "[Cyc] Return T iff RULE is a rule that has some exceptions somewhere."
  (and (rule-assertion? rule)
       (assertion-has-meta-assertions? rule)
       (or (plusp (num-gaf-arg-index rule 2 #$abnormal))
           ;; [Clyc] A second count was stripped here (12775). It is taken
           ;; to be the rules that conclude #$abnormal of this rule, which
           ;; is how an #$exceptWhen is stored; without it only an
           ;; #$exceptFor, a fact, counted as an exception.
           (plusp (or (ignore-errors (num-exception-rule-index rule)) 0))
           (and (abnormality-except-support-enabled?)
                (excepted-assertion? rule))
           ;; [Clyc] or a pragmatic requirement
           (plusp (or (ignore-errors (num-pragma-rule-index rule)) 0)))))

(defun rule-bindings-abnormal? (store rule rule-bindings transformation-mt)
  "[Cyc] Return non-nil iff RULE-BINDINGS can be proven to be abnormal wrt RULE in
in problem-store STORE under the assumptions of TRANSFORMATION-MT."
  (when (rule-has-exceptions? rule)
    (let ((bound-values-to-check (mapcar #'variable-binding-value
                                         (canonicalize-proof-bindings rule-bindings))))
      (or (abnormality-check-internal store rule bound-values-to-check transformation-mt) ; [Clyc] was stripped (35171)
          (pragmatic-requirement-unmet? rule bound-values-to-check transformation-mt)))))

;; [Clyc] NEW.  A (#$pragmaticRequirement COND RULE) is stored as the rule
;; COND => (#$meetsPragmaticRequirement (#$TheList <RULE's variables>) RULE)
;; (see EXCEPTION-SENTENCE-TRANSLATION).  A use of RULE with given values
;; is dropped, like an abnormal one, unless COND with those values has an
;; answer in the microtheory.  The original merged COND into the transformed
;; problem (36427, stripped); this check after the proof gives the same
;; answers for a closed condition.
;; [Clyc] 2026-12-25: the requirements of the OpenCyc 4.0 KB (53 rules) are
;; not all of that shape, and those that are not were passed over, so their
;; rules fired unchecked: the forward rule that gives (#$isa a C) from (P a b)
;; and (#$argIsa P 1 C) has the requirement
;;   (#$implies (#$and (#$assertiveWFFEnabled) ...)
;;              (#$or (#$assertedMoreSpecifically (#$isa ?X ?C)) ...
;;                    (#$meetsPragmaticRequirement (#$TheList ...) RULE)))
;; and the server, where (#$assertiveWFFEnabled) is false, does not fire it
;; (steps test hierfam). A requirement is read as a clause: it is met when
;; every antecedent literal holds and no other literal of the consequent does.
(defun pragmatic-requirement-unmet? (rule bound-values mt)
  (let ((*abnormality-checking-enabled* nil)
        (*clyc-czer-create-narts?* nil))
    (declare (special *clyc-czer-create-narts?*))
    (dolist (requirement (let ((*mt* #$EverythingPSC)
                               (*relevant-mt-function* #'relevant-mt-is-everything))
                           (ignore-errors (gather-pragma-rule-index rule)))
                         nil)
      (let* ((formula (ignore-errors (assertion-el-formula requirement)))
             (implies? (and (consp formula) (eq (first formula) #$implies)))
             (condition (and implies? (second formula)))
             (consequent (if implies? (third formula) formula))
             (disjuncts (if (and (consp consequent) (eq (first consequent) #$or))
                            (rest consequent)
                            (list consequent)))
             (marker (find-if (lambda (lit)
                                (and (consp lit) (eq (first lit) #$meetsPragmaticRequirement)))
                              disjuncts))
             (others (remove marker disjuncts))
             (variables (and (consp marker) (consp (second marker)) (rest (second marker)))))
        (when (and marker
                   (= (length variables) (length bound-values))
                   ;; in view from MT (the caller's own relevance may be
                   ;; that of a forward propagation)
                   (ignore-errors
                    (with-inference-mt-relevance mt
                      (relevant-mt? (assertion-mt requirement)))))
          (let* ((substitution
                   ;; [Clyc] 2026-12-29 (countforms test fwdrule2, rule 105):
                   ;; a value that is a function term with a NART stands for
                   ;; that NART. Forward inference hands over (#$PartTypeFn A
                   ;; B) as it was bound, and (#$assertedMoreSpecifically
                   ;; (#$genls N (#$PartTypeFn A B))) then found no assertion,
                   ;; so the KB's rule that puts a function term under its
                   ;; #$resultGenlArg argument drew 6,600 conclusions that
                   ;; were already asserted; the server draws none of them.
                   (mapcar (lambda (variable value)
                             (cons variable
                                   (if (and (consp value) (fort-p (first value)))
                                       (or (ignore-errors (find-nart value))
                                           (ignore-errors (nart-substitute value))
                                           value)
                                       value)))
                           variables bound-values))
                 (instance (and condition
                                (pragmatic-condition-to-ask (sublis substitution condition)))))
            (when (or (and instance
                           (not (ignore-errors (new-cyc-query instance mt (list :max-number 1)))))
                      ;; 2026-12-29 (steps test pragfam): a negated
                      ;; condition must be proved, as any negated literal
                      ;; is: with (#$not (T ?X)) the rule is used only for
                      ;; an ?X known not to be T, with (#$not (#$isa ?X C))
                      ;; only for an instance of something disjoint with C.
                      ;; (It was enough that the positive literal could not
                      ;; be proved.) A predicate that is worked out and
                      ;; never stored keeps the old reading, which is its
                      ;; negation.
                      (some (lambda (other)
                              (let ((instance (sublis substitution other)))
                                (if (and (consp instance)
                                         (fort-p (first instance))
                                         (not (clyc-computed-only-predicate? (first instance)))
                                         (not (eq (first instance) #$assertedMoreSpecifically)))
                                    (not (ignore-errors
                                          (new-cyc-query (list #$not instance) mt (list :max-number 1))))
                                    (ignore-errors
                                     (new-cyc-query instance mt (list :max-number 1))))))
                            others))
              (return t))))))))

;; [Clyc] NEW 2027-01-02. A rule used backward: the server merges the rule's
;; pragmatic requirements into the problem the rule makes (stripped, 36427).
;; Done here in part: when a requirement in view has a condition with no
;; variable that cannot be proved, the rule is not used at all. That is the
;; case of the KB's three rules over (?PRED . ?ARGS), #$argIsa / #$argGenl /
;; #$argQuotedIsa and #$argN, whose requirement starts with
;; (#$assertiveWFFEnabled), false on both systems. Without it every
;; (#$genls T ?X) and (#$isa T ?X) question with a rule step listed the facts
;; of every predicate that has an #$argGenl or #$argIsa: 69,251 problems for
;; one rule, and the question ended at its problem limit with answers
;; missing, where the server needs 29,223 problems for all rules (forms test
;; rule1cnt). Conditions with variables are not checked backward (no case of
;; the server's is known yet).
(defun clyc-rule-closed-requirement-unmet? (rule mt)
  (let ((*abnormality-checking-enabled* nil))
    (dolist (requirement (let ((*mt* #$EverythingPSC)
                               (*relevant-mt-function* #'relevant-mt-is-everything))
                           (ignore-errors (gather-pragma-rule-index rule)))
                         nil)
      (let* ((formula (ignore-errors (assertion-el-formula requirement)))
             (condition (and (consp formula) (eq (first formula) #$implies)
                             (pragmatic-condition-to-ask (second formula))))
             (conjuncts (cond ((null condition) nil)
                              ((and (consp condition) (eq (first condition) #$and)) (rest condition))
                              (t (list condition)))))
        (when (and conjuncts
                   (ignore-errors
                    (with-inference-mt-relevance mt
                      (relevant-mt? (assertion-mt requirement)))))
          (dolist (conjunct conjuncts)
            (when (and (consp conjunct)
                       (fort-p (first conjunct))
                       (not (eq (first conjunct) #$not))
                       (not (expression-find-if #'el-var? conjunct nil))
                       (not (ignore-errors (new-cyc-query conjunct mt (list :max-number 1)))))
              (return-from clyc-rule-closed-requirement-unmet? t))))))))

(defun pragmatic-condition-to-ask (condition)
  "CONDITION without its (#$forwardNonTriggerLiteral ...) parts, which mark a
literal for forward inference and are nothing to prove (the KB's own
requirements have them); NIL when nothing is left."
  (flet ((marker? (sentence)
           (and (consp sentence) (eq (first sentence) #$forwardNonTriggerLiteral))))
    (cond ((marker? condition) nil)
          ((and (consp condition) (eq (first condition) #$and))
           (let ((rest (remove-if #'marker? (rest condition))))
             (cond ((null rest) nil)
                   ((null (cdr rest)) (first rest))
                   (t (cons #$and rest)))))
          (t condition))))

(defvar *abnormality-transformation-depth* 1)

;; [Clyc] The two functions below had no bodies in LarKC. NEW, and simpler than
;; the original must have been: the bindings are abnormal when
;; (#$abnormal (#$TheList <values>) <rule>) can be proved in the microtheory,
;; with *ABNORMALITY-TRANSFORMATION-DEPTH* rule steps. The query does not share
;; the caller's problem store, and no check is made that the proof avoids the
;; rule being tested.
(defun abnormality-check-sentence (rule bound-values-to-check)
  (list #$abnormal (cons #$TheList (copy-list bound-values-to-check)) rule))

(defun abnormality-check-internal (store rule bound-values-to-check transformation-mt)
  (declare (ignore store))
  (let ((*abnormality-checking-enabled* nil)
        (*clyc-czer-create-narts?* nil))
    (declare (special *clyc-czer-create-narts?*))
    (and (ignore-errors
          (new-cyc-query (abnormality-check-sentence rule bound-values-to-check)
                         transformation-mt
                         (list :max-transformation-depth *abnormality-transformation-depth*
                               :max-number 1)))
         t)))
;; (defun abnormality-check-query-properties (store) ...) -- active declareFunction, no body
;; (defun abnormality-query-used-illegal-proof? (query-results rule) ...) -- active declareFunction, no body
;; (defun abnormality-justification-used-illegal-proof? (justification rule) ...) -- active declareFunction, no body
;; (defun backward-abnormality-check (store rule bound-values-to-check) ...) -- active declareFunction, no body

(defun forward-bindings-abnormal? (propagation-mt rule trigger-bindings inference-bindings)
  "[Cyc] @return booleanp; Like @xref forward-abnormality-check except doesn't throw anything,
just returns a nice, simple boolean."
  (catch :inference-rejected
    (forward-abnormality-check propagation-mt rule trigger-bindings inference-bindings)))

(defun forward-abnormality-check (propagation-mt rule trigger-bindings inference-bindings)
  "[Cyc] Reject forward inference if the given bindings are abnormal wrt RULE."
  (when *abnormality-checking-enabled*
    (when (rule-has-exceptions? rule)
      (let ((rule-variables nil)
            (bound-values-to-check nil))
        ;; Likely retrieves the rule's node variables — evidence: the result is used
        ;; as the basis for substitution of trigger and inference bindings.
        ;; [Clyc] was stripped (31007): the rule's HL variables, in id order
        (setf rule-variables
              (sort (copy-list (expression-gather (assertion-cnf rule) #'variable-p nil #'eq))
                    #'< :key #'variable-id))
        (setf bound-values-to-check rule-variables)
        (setf bound-values-to-check (nsublis trigger-bindings bound-values-to-check))
        (setf bound-values-to-check (nsublis inference-bindings bound-values-to-check))
        (unless (fully-bound-p bound-values-to-check)
          (cerror "Assume it isn't abnormal"
                  "Abnormality checker doesn't have all bindings for ~S" rule)
          (return-from forward-abnormality-check nil))
        (let ((*within-forward-inference?* nil))
          ;; [Clyc] Both calls were stripped (35173, 35175). The catcher is
          ;; FORWARD-BINDINGS-ABNORMAL?, which returns the thrown value.
          (when (or (abnormality-check-internal nil rule bound-values-to-check propagation-mt)
                    ;; [Clyc] a forward rule's pragmatic requirements (fwdfam)
                    (pragmatic-requirement-unmet? rule bound-values-to-check propagation-mt))
            (throw :inference-rejected t))))))
  nil)

;; (defun signal-abnormal (rule bound-values-to-check) ...) -- active declareFunction, no body

;; [Clyc] NEW 2026-12-29 (countforms test fwdrule2, rule 105). A forward
;; rule's pragmatic requirement is asked again in the microtheory its
;; conclusion goes to. The check above asks it in the propagation
;; microtheory, which is #$InferencePSC, and there "the conclusion is
;; already asserted" cannot be told from "it is being concluded where it
;; stands" (see CLYC-ASSERTED-MORE-SPECIFICALLY-PROOFS). The KB's rule that
;; puts a function term under its #$resultGenlArg argument has the
;; requirement "unless (#$assertedMoreSpecifically (#$genls ?NAT ?COL))":
;; when a copy of (#$resultGenlArg F 1) was concluded in a lower microtheory
;; the server drew the #$genls of the 30 terms of 6,600 that had none, and
;; Clyc drew all of them again.
(defvar *clyc-requirement-concrete-mt?* nil
  "[Clyc] T while a forward rule's requirement is asked in the microtheory of its conclusion.")

(defun clyc-forward-requirement-unmet-in-mt? (mt rule trigger-bindings inference-bindings)
  (and *abnormality-checking-enabled*
       (rule-has-exceptions? rule)
       (let* ((rule-variables (sort (copy-list (expression-gather (assertion-cnf rule) #'variable-p nil #'eq))
                                    #'< :key #'variable-id))
              (bound-values (sublis inference-bindings (sublis trigger-bindings rule-variables))))
         (and (fully-bound-p bound-values)
              (let ((*within-forward-inference?* nil)
                    (*clyc-requirement-concrete-mt?* t))
                (ignore-errors (pragmatic-requirement-unmet? rule bound-values mt)))))))


;; [Clyc] The #$afterRemoving hook of #$except, named by the KB and not in
;; LarKC.  When an exception goes, the assertion it switched off is put
;; through forward inference again, so that a forward rule fires for the
;; facts it passed over meanwhile (fwdfam).
(defun cyc-except-removed (argument assertion)
  (declare (ignore argument))
  (let ((excepted (gaf-arg assertion 1)))
    (when (and (assertion-p excepted) (valid-assertion excepted)
               (eq (assertion-direction excepted) :forward))
      (queue-forward-assertion excepted)))
  nil)

(toplevel (register-kb-function 'cyc-except-removed))

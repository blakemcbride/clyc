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

;;; Variables from init section

(deflexical *at-check-quoted-arg-isa?* t)

(defvar *at-applicable-arg-types* nil
  "[Cyc] Storage for applicable applicable arg-types (e.g. argIsa argGenls)")

(defvar *at-applicable-arg-types-with-assertions* nil
  "[Cyc] Storage for the applicable arg-type (e.g. argIsa argGenls) with the KB assertions")

(defvar *ind-arg-relevant-constraints* nil)

;; Reconstructed from Internal Constants evidence: $sym0$CLET,
;; $list1 = CLET binding list, $sym2$ ALLOW-ESCAPE-QUOTE-WHEN-QUOTE-PREDICATE,
;; $sym3$ RELN (the parameter), $sym4$ WITH-SBHL-RESOURCED-MARKING-SPACES.
;; NOTE: allow-escape-quote-when-quote-predicate (active declareMacro in cycl_grammar.java)
;; and with-sbhl-resourced-marking-spaces (commented declareMacro in sbhl_marking_vars.java)
;; are not yet ported. The macro is safe to define because the existing mal-* functions
;; in this file all use the inline-expanded form; no caller reaches this expansion yet.
(defmacro with-applicable-arg-types (reln &body body)
  "[Cyc] Bind the *at-applicable-arg-types* variables and wrap BODY in the
allow-escape-quote-when-quote-predicate + with-sbhl-resourced-marking-spaces dance."
  `(let* ((*at-applicable-arg-types* nil)
          (*at-applicable-arg-types-with-assertions* (new-dictionary 'equal)))
     (allow-escape-quote-when-quote-predicate ,reln
       (with-sbhl-resourced-marking-spaces
         ,@body))))

;;; Functions in declare section order

;;; [Clyc] In this file 25 calls that recorded a violation were stripped
;;; (11260 to 11289). Each is now (note-at-violation (list <check> reln argnum
;;; arg)), where <check> names the function; the shape of the note is an assumption.

(defun own-arg-constraint? (reln col)
  "[Clyc] Is COL named by a true fact about RELN itself (not one about a genl)?"
  (or (not (fort-p reln))
      (let ((*mt* #$EverythingPSC)
            (*relevant-mt-function* #'relevant-mt-is-everything))
        (some (lambda (assertion)
                (and (valid-assertion assertion)
                     (member col (rest (gaf-args assertion)) :test #'equal)))
              (ignore-errors (gather-gaf-arg-index reln 1))))))

(defun mal-arg-isa? (reln arg argnum)
  "[Cyc] Do the arg-isa collections applicable to arg number ARGNUM of relation RELN include ARG?"
  (when *at-check-arg-isa?*
    (let ((result nil)
          (done? nil)
          (arg-isas-found? nil))
      (let* ((*at-applicable-arg-types* nil)
             (*at-applicable-arg-types-with-assertions* (new-dictionary #'equal)))
        (if (eq reln #$Quote)
            (let ((*within-quote-form* t))
              (let ((already-resourcing-p *resourcing-sbhl-marking-spaces-p*))
                (let* ((*resourced-sbhl-marking-space-limit* (determine-resource-limit already-resourcing-p 10))
                       (*resourced-sbhl-marking-spaces* (possibly-new-marking-resource already-resourcing-p))
                       (*resourcing-sbhl-marking-spaces-p* t))
                  (applicable-arg-type-collections reln argnum :arg-isa)
                  (when *at-applicable-arg-types*
                    (let ((fort-type-arg-isas (remove-if-not #'valid-fort-type? *at-applicable-arg-types*))
                          (other-arg-isas (remove-if #'valid-fort-type? *at-applicable-arg-types*)))
                      (setf arg-isas-found? t)
                      (unless done?
                        (dolist (col fort-type-arg-isas)
                          (when done? (return))
                          (let ((*wff-violations* nil)
                                (*permitting-denotational-terms-admitted-by-defn-via-isa?* nil))
                            (when (not (fort-has-type? arg col))
                              (when (not (defns-admit? col arg))
                                (when *noting-at-violations?*
                                  ;; missing-larkc 11260 likely calls note-at-violations with arg-isa-violations
                                  (note-at-violation (list :mal-arg-isa reln argnum arg))
                                  ;; missing-larkc 11261 likely calls note-at-violations with wff-violations
                                  (note-at-violation (list :mal-arg-isa reln argnum arg)))
                                (setf result t)
                                (setf done? (at-finished? result)))))))
                      (unless done?
                        (dolist (col other-arg-isas)
                          (when done? (return))
                          (let ((*wff-violations* nil))
                            (when (not (has-type? arg col))
                              (when *noting-at-violations?*
                                ;; missing-larkc 11262 likely calls note-at-violations with arg-isa-violations
                                (note-at-violation (list :mal-arg-isa reln argnum arg))
                                ;; missing-larkc 11263 likely calls note-at-violations with wff-violations
                                (note-at-violation (list :mal-arg-isa reln argnum arg)))
                              (setf result t)
                              (setf done? (at-finished? result)))))))))))
            ;; Non-Quote branch
            (let ((already-resourcing-p *resourcing-sbhl-marking-spaces-p*))
              (let* ((*resourced-sbhl-marking-space-limit* (determine-resource-limit already-resourcing-p 10))
                     (*resourced-sbhl-marking-spaces* (possibly-new-marking-resource already-resourcing-p))
                     (*resourcing-sbhl-marking-spaces-p* t))
                (applicable-arg-type-collections reln argnum :arg-isa)
                (when *at-applicable-arg-types*
                  (let ((fort-type-arg-isas (remove-if-not #'valid-fort-type? *at-applicable-arg-types*))
                        (other-arg-isas (remove-if #'valid-fort-type? *at-applicable-arg-types*)))
                    (setf arg-isas-found? t)
                    (unless done?
                      (dolist (col fort-type-arg-isas)
                        (when done? (return))
                        (let ((*wff-violations* nil)
                              (*permitting-denotational-terms-admitted-by-defn-via-isa?* nil))
                          (when (and (not (fort-has-type? arg col))
                                     (not (collection-difference-admits? col arg))
                                     ;; [Clyc] a type the relation only
                                     ;; inherits (through #$genlPreds or
                                     ;; #$genlInverse) is held against a
                                     ;; constant only when the constant is in
                                     ;; a collection disjoint with it, in the
                                     ;; strict check too (inhfam)
                                     (or (not (constant-p arg))
                                         (own-arg-constraint? reln col)
                                         (fort-provably-not-isa? arg col *mt*))
                                     ;; [Clyc] a function term new in this
                                     ;; sentence has what its function gives
                                     ;; it: (#$isa X (F C)) for a new
                                     ;; collection-denoting term was refused
                                     (not (let ((formula (cond ((nart-p arg) (nart-el-formula arg))
                                                               ((consp arg) arg))))
                                            (and formula
                                                 (naut-args-acceptable? formula *mt*)
                                                 (member col (ignore-errors (naut-all-isa formula)))))))
                            (when (not (defns-admit? col arg))
                              (when *noting-at-violations?*
                                (note-at-violations (arg-isa-violations reln arg argnum col))
                                (note-at-violations (wff-violations)))
                              (setf result t)
                              (setf done? (at-finished? result)))))))
                    (unless done?
                      (dolist (col other-arg-isas)
                        (when done? (return))
                        (let ((*wff-violations* nil))
                          (when (and (not (has-type? arg col))
                                     (not (collection-difference-admits? col arg))
                                     ;; [Clyc] as in the loop above (inhfam)
                                     (or (not (constant-p arg))
                                         (own-arg-constraint? reln col)
                                         (fort-provably-not-isa? arg col *mt*)))
                            (when *noting-at-violations?*
                              (note-at-violations (arg-isa-violations reln arg argnum col))
                              (note-at-violations (wff-violations)))
                            (setf result t)
                            (setf done? (at-finished? result))))))))))))
      (when (and (at-some-arg-isa-required?)
                 (not done?))
        (if arg-isas-found?
            (setf result nil)
            (progn
              ;; missing-larkc 7213 likely constructs an arg-isa-required violation
              (missing-larkc 7213)
              (setf result t))))
      result)))

;; commented declareFunction, but body present in Java
(defun arg-isa-violations (reln arg argnum col)
  "[Cyc] Returns violations for arg-isa constraint COL on ARG at ARGNUM of RELN."
  (let ((constraints (gethash col *at-applicable-arg-types-with-assertions*))
        (violations nil))
    (dolist (constraint-details constraints)
      (push (arg-isa-violation reln arg argnum col constraint-details) violations))
    violations))

;; commented declareFunction, but body present in Java
(defun arg-isa-violation (reln arg argnum col constraint-details)
  "[Cyc] Construct a single arg-isa violation."
  (let* ((mt *mt*)
         (module (if (admitting-defns? col mt)
                     :mal-arg-wrt-col-defn
                     :mal-arg-wrt-arg-isa)))
    (arg-isa-violation-int reln arg argnum col constraint-details module)))

;; commented declareFunction, but body present in Java
(defun arg-isa-violation-int (reln arg argnum col constraint-details module)
  "[Cyc] Internal function to construct an arg-isa violation structure."
  (let ((mt *mt*)
        (data nil))
    (destructuring-bind (constraint-reln via constraint-gaf) constraint-details
      (unless (eq via :self)
        (push (list via constraint-reln) data))
      (unless (wff-violation-data-terse?)
        (when (and *include-at-constraint-gaf?* constraint-gaf)
          (push (list :at-constraint-gaf constraint-gaf) data))
        (setf data (append data (wff-violation-verbose-data))))
      (list* module arg reln argnum col mt (append data nil)))))

;; commented declareFunction, but body present in Java
(defun wff-violation-verbose-data ()
  "[Cyc] Collect verbose data about the current WFF context."
  (let ((data nil))
    (when (wff-formula)
      (push (list :wff-formula (wff-formula)) data))
    (when (wff-expansion-formula)
      (push (list :wff-expansion-formula (wff-expansion-formula)) data))
    (when (wff-original-formula)
      (push (list :wff-original-formula (wff-original-formula)) data))
    data))

;; (defun arg-isa-required-violation (reln argnum &optional mt) ...) -- no body, commented declareFunction

;; [Clyc] The server's shape for this violation (api6):
;; (:MAL-ARG-WRT-ARG-NOT-ISA-DISJOINT ARG RELN ARGNUM COL MT
;;  (:AT-CONSTRAINT-GAF gaf) ... (:WFF-FORMULA ...)), one for each constraint
;; that names COL.
(defun arg-not-isa-disjoint-notes (reln arg argnum col)
  (let ((constraints (gethash col *at-applicable-arg-types-with-assertions*)))
    (if constraints
        (mapcar (lambda (details)
                  (arg-isa-violation-int reln arg argnum col details
                                         :mal-arg-wrt-arg-not-isa-disjoint))
                constraints)
        (list (list* :mal-arg-wrt-arg-not-isa-disjoint arg reln argnum col *mt*
                     (ignore-errors (wff-violation-verbose-data)))))))

;; [Clyc] 2026-12-29 (steps test djinst, forms tests wffbin1-3, sweep
;; binneg). When is an argument that is an instance of the required type, and
;; also of a type disjoint with it, refused? Found on the server with new
;; terms: never while the argument is known to fit every constraint of its
;; place (the types, and the #$argGenl collections, the relation's own and
;; those of its genl predicates and inverses). Once it is not known to fit
;; one of them (a collection that is no known kind of the #$argGenl
;; collection is enough), it is judged by disjointness alone, and then the
;; disjoint type refuses it:
;;   (R2 X), X an instance of C and of D, C and D disjoint, R2's place typed
;;   C with #$argGenl G: refused when X is no known kind of G, taken when it
;;   is, and taken by R1 whose place is only typed C.
;; This is why with every microtheory in view the server took #$QueensGuard
;; (a #$MilitaryOrganization and a #$TouristAttraction) as the first argument
;; of #$policyOf and refused it for #$foundingAgent, and why
;; #$SprainingSomething is refused only where the place also has an #$argGenl.
(defun clyc-arg-strictly-typed? (reln arg argnum)
  (handler-case
      (or (not (fort-p arg))
          (not (fort-p reln))
          (and (every (lambda (col)
                        (or (not (fort-p col))
                            (isa? arg col)))
                      (clyc-argn-isa-with-inherited reln argnum *mt*))
               (every (lambda (col)
                        (or (not (fort-p col))
                            (genls? arg col)))
                      (clyc-argn-genl-with-inherited reln argnum *mt*))))
    (error () t)))

;; [Clyc] 2026-12-29 (assertcount-test.sh asrtsweep3, 6, 9, 12). Within an
;; assert the server does not hold an argument against sibling disjointness
;; (a #$SiblingDisjointCollectionType): it asserts
;; (#$molecularWeight #$Lamtidine #$AFewMonthsDuration), a time where a
;; #$Mass is wanted, and its WHY-NOT-WFF-ASSERT is empty where WHY-NOT-WFF
;; names the violation. It does hold it against the types of a
;; #$DisjointCollectionType: #$EnglishSuffixationFn, a #$BinaryFunction, is
;; refused where a #$UnaryFunction is wanted (#$FunctionTypeByArity). Clyc
;; has both kinds behind one switch, so the second is tested here apart.
(defun clyc-disjoint-collection-type-pair? (type col mt)
  (and (fort-p type)
       (fort-p col)
       (not (eq type col))
       (not (ignore-errors (genls? type col mt)))
       (not (ignore-errors (genls? col type mt)))
       (let ((col-types (ignore-errors (all-isa col mt))))
         (some (lambda (dct)
                 (and (member dct col-types)
                      (ignore-errors (isa? dct #$DisjointCollectionType mt))))
               (ignore-errors (all-isa type mt))))))

(defun clyc-arg-isa-disjoint? (arg isa-collections arg-isa)
  (if (and *within-assert* (not *ignoring-sdc?*))
      (or (let ((*ignoring-sdc?* t))
            (any-disjoint-with? isa-collections arg-isa))
          (some (lambda (type) (clyc-disjoint-collection-type-pair? type arg-isa *mt*))
                (remove-duplicates
                 (append (and (fort-p arg) (ignore-errors (min-isa arg *mt*)))
                         (remove-if-not #'fort-p isa-collections)))))
      (any-disjoint-with? isa-collections arg-isa)))

(defun mal-arg-not-isa-disjoint? (reln arg argnum)
  "[Cyc] Are any arg-isa collections applicable to arg number ARGNUM of relation RELN known to not include ARG?"
  (when *at-check-not-isa-disjoint?*
    (let ((result nil)
          (done? nil))
      (let* ((*at-applicable-arg-types* nil)
             (*at-applicable-arg-types-with-assertions* (new-dictionary #'equal)))
        (if (eq reln #$Quote)
            (let ((*within-quote-form* t))
              (let ((already-resourcing-p *resourcing-sbhl-marking-spaces-p*))
                (let* ((*resourced-sbhl-marking-space-limit* (determine-resource-limit already-resourcing-p 10))
                       (*resourced-sbhl-marking-spaces* (possibly-new-marking-resource already-resourcing-p))
                       (*resourcing-sbhl-marking-spaces-p* t))
                  (applicable-arg-type-collections reln argnum :arg-isa)
                  (when *at-applicable-arg-types*
                    (let ((isa-collections (arg-collections arg :isa *at-arg-type* (mt-info))))
                      (let ((*ignoring-sdc?* (not *at-check-not-sdc?*)))
                        (unless done?
                          (dolist (arg-isa *at-applicable-arg-types*)
                            (when done? (return))
                            (let ((*wff-violations* nil))
                              (cond
                                ((not (fort-p arg-isa)))
                                ;; [Clyc] a term that is an instance of the type is not refused for
                                ;; also having a type disjoint with it (#$France is a #$GeographicalAgent
                                ;; and a #$GeographicalRegion with every microtheory in view); the
                                ;; server does not refuse it (fcp)
                                ;; [Clyc] 2026-12-29: only while the argument
                                ;; is known to fit its place, see CLYC-ARG-STRICTLY-TYPED?
                                ((and (fort-p arg) (ignore-errors (isa? arg arg-isa))
                                      (or (not (ignore-errors (clyc-arg-isa-disjoint? arg isa-collections arg-isa)))
                                          (clyc-arg-strictly-typed? reln arg argnum))))
                                ((clyc-arg-isa-disjoint? arg isa-collections arg-isa)
                                 (when *noting-at-violations?*
                                   ;; missing-larkc 11268 likely notes arg-not-isa-disjoint violations
                                   (note-at-violations (arg-not-isa-disjoint-notes reln arg argnum arg-isa)))
                                 (setf result t)
                                 (setf done? (at-finished? result)))
                                ((and (eq :naut *at-arg-type*)
                                      (formula-find-if #'variable-term-wrt-arg-type? arg)))
                                ;; [Clyc] 2026-12-29: not for a constant and a function the
                                 ;; server lacks, see *CLYC-DEFNS-THE-SERVER-LACKS*
                                 ((and (not (and (fort-p arg)
                                                 (clyc-defn-the-server-lacks? arg-isa)))
                                       (defns-reject? arg-isa arg))
                                 (when *noting-at-violations?*
                                   ;; missing-larkc 11269 likely notes defn-reject violations
                                   (note-at-violation (list :mal-arg-not-isa-disjoint reln argnum arg))
                                   ;; missing-larkc 11270 likely notes wff-violations
                                   (note-at-violation (list :mal-arg-not-isa-disjoint reln argnum arg)))
                                 (setf result t)
                                 (setf done? (at-finished? result)))))))))))))
            ;; Non-Quote branch
            (let ((already-resourcing-p *resourcing-sbhl-marking-spaces-p*))
              (let* ((*resourced-sbhl-marking-space-limit* (determine-resource-limit already-resourcing-p 10))
                     (*resourced-sbhl-marking-spaces* (possibly-new-marking-resource already-resourcing-p))
                     (*resourcing-sbhl-marking-spaces-p* t))
                (applicable-arg-type-collections reln argnum :arg-isa)
                (when *at-applicable-arg-types*
                  (let ((isa-collections (arg-collections arg :isa *at-arg-type* (mt-info))))
                    (let ((*ignoring-sdc?* (not *at-check-not-sdc?*)))
                      (unless done?
                        (dolist (arg-isa *at-applicable-arg-types*)
                          (when done? (return))
                          (let ((*wff-violations* nil))
                            (cond
                              ((not (fort-p arg-isa)))
                              ;; [Clyc] a term that is an instance of the type is not refused for
                              ;; also having a type disjoint with it (#$France is a #$GeographicalAgent
                              ;; and a #$GeographicalRegion with every microtheory in view); the
                              ;; server does not refuse it (fcp)
                              ;; [Clyc] 2026-12-29: only while the argument
                              ;; is known to fit its place, see CLYC-ARG-STRICTLY-TYPED?
                              ((and (fort-p arg) (ignore-errors (isa? arg arg-isa))
                                    (or (not (ignore-errors (clyc-arg-isa-disjoint? arg isa-collections arg-isa)))
                                        (clyc-arg-strictly-typed? reln arg argnum))))
                              ((clyc-arg-isa-disjoint? arg isa-collections arg-isa)
                               (when *noting-at-violations?*
                                 ;; missing-larkc 11271 likely notes arg-not-isa-disjoint violations
                                 (note-at-violations (arg-not-isa-disjoint-notes reln arg argnum arg-isa)))
                               (setf result t)
                               (setf done? (at-finished? result)))
                              ((and (eq :naut *at-arg-type*)
                                    (formula-find-if #'variable-term-wrt-arg-type? arg)))
                              ;; [Clyc] 2026-12-29: not for a constant and a function the
                                 ;; server lacks, see *CLYC-DEFNS-THE-SERVER-LACKS*
                                 ((and (not (and (fort-p arg)
                                                 (clyc-defn-the-server-lacks? arg-isa)))
                                       (defns-reject? arg-isa arg))
                               (when *noting-at-violations?*
                                 ;; missing-larkc 11272 likely notes defn-reject violations
                                 (note-at-violation (list :mal-arg-not-isa-disjoint reln argnum arg))
                                 ;; missing-larkc 11273 likely notes wff-violations
                                 (note-at-violation (list :mal-arg-not-isa-disjoint reln argnum arg)))
                               (setf result t)
                               (setf done? (at-finished? result))))))))))))))
      result)))

;; (defun arg-not-isa-disjoint-violations (reln arg argnum col) ...) -- no body, commented declareFunction
;; (defun arg-not-isa-disjoint-violation-int (reln arg argnum col constraint-details module) ...) -- no body, commented declareFunction

(defun mal-arg-quoted-isa? (reln arg argnum)
  "[Cyc] Do the arg-quoted-isa collections applicable to arg number ARGNUM of relation RELN include ARG?"
  (when *at-check-arg-quoted-isa?*
    (let ((result nil)
          (done? nil))
      (let* ((*at-applicable-arg-types* nil)
             (*at-applicable-arg-types-with-assertions* (new-dictionary #'equal)))
        (if (eq reln #$Quote)
            (let ((*within-quote-form* t))
              (let ((already-resourcing-p *resourcing-sbhl-marking-spaces-p*))
                (let* ((*resourced-sbhl-marking-space-limit* (determine-resource-limit already-resourcing-p 10))
                       (*resourced-sbhl-marking-spaces* (possibly-new-marking-resource already-resourcing-p))
                       (*resourcing-sbhl-marking-spaces-p* t))
                  (applicable-arg-type-collections reln argnum :arg-quoted-isa)
                  (when *at-applicable-arg-types*
                    (unless done?
                      (dolist (col *at-applicable-arg-types*)
                        (when done? (return))
                        (let ((*wff-violations* nil))
                          (when (not (quoted-has-type? arg col))
                            (when *noting-at-violations?*
                              ;; missing-larkc 11274 likely notes arg-quoted-isa violations
                              (note-at-violation (list :mal-arg-quoted-isa reln argnum arg))
                              ;; missing-larkc 11275 likely notes wff-violations
                              (note-at-violation (list :mal-arg-quoted-isa reln argnum arg)))
                            (setf result t)
                            (setf done? (at-finished? result))))))))))
            ;; Non-Quote branch
            (let ((already-resourcing-p *resourcing-sbhl-marking-spaces-p*))
              (let* ((*resourced-sbhl-marking-space-limit* (determine-resource-limit already-resourcing-p 10))
                     (*resourced-sbhl-marking-spaces* (possibly-new-marking-resource already-resourcing-p))
                     (*resourcing-sbhl-marking-spaces-p* t))
                (applicable-arg-type-collections reln argnum :arg-quoted-isa)
                (when *at-applicable-arg-types*
                  (unless done?
                    (dolist (col *at-applicable-arg-types*)
                      (when done? (return))
                      (let ((*wff-violations* nil))
                        (when (not (quoted-has-type? arg col))
                          (when *noting-at-violations?*
                            ;; missing-larkc 11276 likely notes arg-quoted-isa violations
                            (note-at-violation (list :mal-arg-quoted-isa reln argnum arg))
                            ;; missing-larkc 11277 likely notes wff-violations
                            (note-at-violation (list :mal-arg-quoted-isa reln argnum arg)))
                          (setf result t)
                          (setf done? (at-finished? result)))))))))))
      result)))

;; (defun arg-quoted-isa-violations (reln arg argnum col) ...) -- no body, commented declareFunction
;; (defun arg-quoted-isa-violation (reln arg argnum col constraint-details) ...) -- no body, commented declareFunction

;; [Clyc] 2026-12-29 (sweep binneg). A constant that has some #$quotedIsa of
;; its own was held only to disjointness, so with every microtheory in view
;; #$Dog passed where a formula, an assertion or a function term is wanted:
;; (#$exampleSentences #$Dog #$Dog), (#$natArgumentsEqual #$Dog #$Dog). The
;; server refuses it by the type's #$quotedDefnIff
;; (:MAL-ARG-WRT-QUOTED-IFF-DEFN). Only a definition that is defined here
;; refuses.
(defun clyc-quoted-iff-defn-rejects? (col arg)
  (and (constant-p arg)
       (fort-p col)
       (let* ((assertion (ignore-errors (iff-defn col t)))
              (arg2 (and assertion (assertion-p assertion) (ignore-errors (gaf-arg2 assertion))))
              (formula (if (nart-p arg2) (ignore-errors (nart-el-formula arg2)) arg2))
              (function (cond ((and formula (symbolp formula)) formula)
                              ((consp formula) (second formula)))))
         (and function (symbolp function) (fboundp function)
              (handler-case (not (funcall function arg))
                (error () nil))))))

(defun mal-arg-not-quoted-isa-disjoint? (reln arg argnum)
  "[Cyc] Are any arg-quoted-isa collections applicable to arg number ARGNUM of relation RELN known to not include ARG?"
  (when *at-check-not-quoted-isa-disjoint?*
    (let ((result nil)
          (done? nil))
      (let* ((*at-applicable-arg-types* nil)
             (*at-applicable-arg-types-with-assertions* (new-dictionary #'equal)))
        (if (eq reln #$Quote)
            (let ((*within-quote-form* t))
              (let ((already-resourcing-p *resourcing-sbhl-marking-spaces-p*))
                (let* ((*resourced-sbhl-marking-space-limit* (determine-resource-limit already-resourcing-p 10))
                       (*resourced-sbhl-marking-spaces* (possibly-new-marking-resource already-resourcing-p))
                       (*resourcing-sbhl-marking-spaces-p* t))
                  (applicable-arg-type-collections reln argnum :arg-quoted-isa)
                  (when *at-applicable-arg-types*
                    (let ((quoted-isa-collections (arg-collections arg :quoted-isa *at-arg-type* (mt-info))))
                      (let ((*ignoring-sdc?* (not *at-check-not-sdc?*)))
                        (unless done?
                          (dolist (arg-quoted-isa *at-applicable-arg-types*)
                            (when done? (return))
                            (let ((*wff-violations* nil))
                              (cond
                                ((not (fort-p arg-quoted-isa)))
                                ((and (eq reln #$termOfUnit)
                                      (eql argnum 2)
                                      (eq arg-quoted-isa #$CycLReifiableNonAtomicTerm)
                                      ;; missing-larkc 5368 likely checks if the arg is a valid reifiable NAT
                                      (missing-larkc 5368)))
                                ((any-disjoint-with? quoted-isa-collections arg-quoted-isa)
                                 (when *noting-at-violations?*
                                   ;; missing-larkc 11278 likely notes arg-not-quoted-isa-disjoint violations
                                   (note-at-violation (list :mal-arg-not-quoted-isa-disjoint reln argnum arg)))
                                 (setf result t)
                                 (setf done? (at-finished? result)))
                                ((and (eq :naut *at-arg-type*)
                                      (formula-find-if #'variable-term-wrt-arg-type? arg)))
                                ;; missing-larkc 5427 likely calls quoted-defns-reject?
                                ((missing-larkc 5427)
                                 (when *noting-at-violations?*
                                   ;; missing-larkc 11279 likely notes quoted-defn-reject violations
                                   (note-at-violation (list :mal-arg-not-quoted-isa-disjoint reln argnum arg))
                                   ;; missing-larkc 11280 likely notes wff-violations
                                   (note-at-violation (list :mal-arg-not-quoted-isa-disjoint reln argnum arg)))
                                 (setf result t)
                                 (setf done? (at-finished? result)))))))))))))
            ;; Non-Quote branch
            (let ((already-resourcing-p *resourcing-sbhl-marking-spaces-p*))
              (let* ((*resourced-sbhl-marking-space-limit* (determine-resource-limit already-resourcing-p 10))
                     (*resourced-sbhl-marking-spaces* (possibly-new-marking-resource already-resourcing-p))
                     (*resourcing-sbhl-marking-spaces-p* t))
                (applicable-arg-type-collections reln argnum :arg-quoted-isa)
                (when *at-applicable-arg-types*
                  (let ((quoted-isa-collections (arg-collections arg :quoted-isa *at-arg-type* (mt-info))))
                    (let ((*ignoring-sdc?* (not *at-check-not-sdc?*)))
                      (unless done?
                        (dolist (arg-quoted-isa *at-applicable-arg-types*)
                          (when done? (return))
                          (let ((*wff-violations* nil))
                            (cond
                              ((not (fort-p arg-quoted-isa)))
                              ((and (eq reln #$termOfUnit)
                                    (eql argnum 2)
                                    (eq arg-quoted-isa #$CycLReifiableNonAtomicTerm)
                                    ;; missing-larkc 5369 likely checks if the arg is a valid reifiable NAT
                                    ;; [Clyc] was (missing-larkc 5369)
                                    (reifiable-nat? arg)))
                              ;; [Clyc] The same for a reified term in any
                              ;; place typed so: its formula is a reifiable
                              ;; function term. Without this
                              ;; (#$natFunction <NART> F) was judged ill
                              ;; formed, the collections of a NART being
                              ;; disjoint from the type (probe for answers
                              ;; test modnegjoin).
                              ;; (and so is an instance of every genl of
                              ;; that type: the place is also held to
                              ;; #$CycLFormula)
                              ((and (nart-p arg)
                                    (or (eq arg-quoted-isa #$CycLReifiableNonAtomicTerm)
                                        (ignore-errors
                                         (genl? #$CycLReifiableNonAtomicTerm arg-quoted-isa
                                                #$EverythingPSC)))))
                              ((any-disjoint-with? quoted-isa-collections arg-quoted-isa)
                               (when *noting-at-violations?*
                                 ;; missing-larkc 11281 likely notes arg-not-quoted-isa-disjoint violations
                                 (note-at-violation (list :mal-arg-not-quoted-isa-disjoint reln argnum arg)))
                               (setf result t)
                               (setf done? (at-finished? result)))
                              ((and (eq :naut *at-arg-type*)
                                    (formula-find-if #'variable-term-wrt-arg-type? arg)))
                              ;; missing-larkc 5428 likely calls quoted-defns-reject?
                              ;; [Clyc] was (missing-larkc 5428), likely
                              ;; quoted-defns-reject?, which has no body
                              ;; either. RECONSTRUCTED 2026-12-29 for a
                              ;; constant, see CLYC-QUOTED-IFF-DEFN-REJECTS?.
                              ((clyc-quoted-iff-defn-rejects? arg-quoted-isa arg)
                               (when *noting-at-violations?*
                                 ;; missing-larkc 11282 likely notes quoted-defn-reject violations
                                 (note-at-violation (list :mal-arg-not-quoted-isa-disjoint reln argnum arg))
                                 ;; missing-larkc 11283 likely notes wff-violations
                                 (note-at-violation (list :mal-arg-not-quoted-isa-disjoint reln argnum arg)))
                               (setf result t)
                               (setf done? (at-finished? result))))))))))))))
      result)))

;; (defun arg-not-quoted-isa-disjoint-violations (reln arg argnum col) ...) -- no body, commented declareFunction

;; [Clyc] NEW. A fort is in (#$CollectionDifferenceFn A B) when it is in A and
;; not known to be in B. One microtheory types the arguments of #$equals
;; with (#$CollectionDifferenceFn #$Thing #$Relation), and with every
;; microtheory in view the strict check then refused any #$rewriteOf or
;; #$equalSymbols sentence about constants, which the server admits.
(defun collection-difference-admits? (col arg)
  (let ((formula (and (nart-p col) (nart-el-formula col))))
    (and (consp formula)
         (eq (car formula) #$CollectionDifferenceFn)
         (= (length formula) 3)
         (fort-p arg)
         (let ((in (second formula))
               (out (third formula)))
           (and (or (eq in #$Thing) (ignore-errors (isa? arg in)))
                (not (ignore-errors (isa? arg out))))))))

(defun mal-arg-genls? (reln arg argnum)
  "[Cyc] Do the arg-genl collections applicable to arg number ARGNUM of relation RELN include ARG?"
  (let ((result nil)
        (done? nil))
    (let* ((*at-applicable-arg-types* nil)
           (*at-applicable-arg-types-with-assertions* (new-dictionary #'equal)))
      (if (eq reln #$Quote)
          (let ((*within-quote-form* t))
            (let ((already-resourcing-p *resourcing-sbhl-marking-spaces-p*))
              (let* ((*resourced-sbhl-marking-space-limit* (determine-resource-limit already-resourcing-p 10))
                     (*resourced-sbhl-marking-spaces* (possibly-new-marking-resource already-resourcing-p))
                     (*resourcing-sbhl-marking-spaces-p* t))
                (applicable-arg-type-collections reln argnum :arg-genls)
                (if *at-applicable-arg-types*
                    (progn
                      (when (collection-p arg)
                        (setf *at-applicable-arg-types* (remove #$Thing *at-applicable-arg-types*)))
                      (unless done?
                        (dolist (col *at-applicable-arg-types*)
                          (when done? (return))
                          (when (and (fort-p col)
                                     (at-denotational-term-p arg))
                            (when (not (genl? arg col))
                              (when *noting-at-violations?*
                                ;; missing-larkc 11284 likely notes arg-genl violations
                                (note-at-violation (list :mal-arg-genls reln argnum arg)))
                              (setf result t)
                              (setf done? (at-finished? result)))))))
                    (setf result nil)))))
          ;; Non-Quote branch
          (let ((already-resourcing-p *resourcing-sbhl-marking-spaces-p*))
            (let* ((*resourced-sbhl-marking-space-limit* (determine-resource-limit already-resourcing-p 10))
                   (*resourced-sbhl-marking-spaces* (possibly-new-marking-resource already-resourcing-p))
                   (*resourcing-sbhl-marking-spaces-p* t))
              (applicable-arg-type-collections reln argnum :arg-genls)
              (if *at-applicable-arg-types*
                  (progn
                    (when (collection-p arg)
                      (setf *at-applicable-arg-types* (remove #$Thing *at-applicable-arg-types*)))
                    (unless done?
                      (dolist (col *at-applicable-arg-types*)
                        (when done? (return))
                        (when (and (fort-p col)
                                   (at-denotational-term-p arg))
                          ;; [Clyc] In lenient mode a constant is refused
                          ;; only when it is disjoint with the collection
                          ;; required, as the #$isa check is. Asked of the
                          ;; server with (#$arg1Genl P #$Animal): #$Dog, a new
                          ;; collection, an untyped constant, #$Thing,
                          ;; #$Organism-Whole and #$PlanetMars are accepted,
                          ;; #$Planet, #$PhysicalDevice and #$Collection are
                          ;; not. The port refused all but #$Dog.
                          ;; The same for a function term, which when
                          ;; new in the sentence has no #$genls yet; and
                          ;; nothing fails to be under #$Thing.
                          (when (and (not (genl? arg col))
                                     (not (eq col #$Thing))
                                     (or (not (wff-lenient?))
                                         ;; [Clyc] refitted (typefam): what counts is a
                                         ;; proper genl disjoint with the collection. A
                                         ;; collection asserted disjoint with it is
                                         ;; accepted, a spec of that one is not.
                                         (and (fort-p arg)
                                              (some (lambda (genl)
                                                      (and (fort-p genl)
                                                           (ignore-errors (disjoint-with? genl col))))
                                                    (remove arg (ignore-errors (all-genls arg)))))
                                         (and (consp arg)
                                              (some (lambda (genl)
                                                      (and (fort-p genl)
                                                           (ignore-errors (disjoint-with? genl col))))
                                                    (ignore-errors (naut-all-genls arg))))))
                            (when *noting-at-violations?*
                              (note-at-violations (arg-genl-violations reln arg argnum col)))
                            (setf result t)
                            (setf done? (at-finished? result)))))))
                  (setf result nil))))))
    result))

;; commented declareFunction, but body present in Java
(defun arg-genl-violations (reln arg argnum col)
  "[Cyc] Returns violations for arg-genl constraint COL on ARG at ARGNUM of RELN."
  (let ((constraints (gethash col *at-applicable-arg-types-with-assertions*))
        (violations nil))
    (dolist (constraint-details constraints)
      (push (arg-genl-violation reln arg argnum col constraint-details) violations))
    violations))

;; commented declareFunction, but body present in Java
(defun arg-genl-violation (reln arg argnum col constraint-details)
  "[Cyc] Construct a single arg-genl violation."
  (let ((mt *mt*)
        (module :mal-arg-wrt-arg-genl)
        (data nil))
    (destructuring-bind (constraint-reln via constraint-gaf) constraint-details
      (unless (eq via :self)
        (push (list via constraint-reln) data))
      (unless (wff-violation-data-terse?)
        (when (and *include-at-constraint-gaf?* constraint-gaf)
          (push (list :at-constraint-gaf constraint-gaf) data))
        (setf data (append data (wff-violation-verbose-data))))
      (list* module arg reln argnum col mt (append data nil)))))

;; [Clyc] 2026-12-29 (assertcount-test.sh asrtsweep1, asrtsweep4): in an assert
;; the server does not count sibling disjointness against an #$argGenl type.
;; (#$artificialOrganOfType #$ArtificialOrgan #$AorticValve) is asserted though
;; #$AorticValve and the wanted #$Organ are disjoint as siblings, and its
;; WHY-NOT-WFF-ASSERT is empty where WHY-NOT-WFF names the violation; #$Dog in
;; the first place, disjoint with #$ArtificialOrgan by an asserted
;; #$disjointWith, is refused in both.
(defun mal-arg-not-genls-disjoint? (reln arg argnum)
  "[Cyc] Are any arg-isa collections applicable to arg number ARGNUM of relation RELN known to not include ARG?"
  (when *at-check-not-genls-disjoint?*
    (let ((result nil)
          (done? nil))
      (let* ((*at-applicable-arg-types* nil)
             (*at-applicable-arg-types-with-assertions* (new-dictionary #'equal)))
        (if (eq reln #$Quote)
            (let ((*within-quote-form* t))
              (let ((already-resourcing-p *resourcing-sbhl-marking-spaces-p*))
                (let* ((*resourced-sbhl-marking-space-limit* (determine-resource-limit already-resourcing-p 10))
                       (*resourced-sbhl-marking-spaces* (possibly-new-marking-resource already-resourcing-p))
                       (*resourcing-sbhl-marking-spaces-p* t))
                  (applicable-arg-type-collections reln argnum :arg-genls)
                  (when *at-applicable-arg-types*
                    (let ((genl-collections (arg-collections arg :genls *at-arg-type* (mt-info))))
                      (let ((*ignoring-sdc?* (or *within-assert* (not *at-check-not-sdc?*))))
                        (unless done?
                          (dolist (arg-genl *at-applicable-arg-types*)
                            (when done? (return))
                            (when (fort-p arg-genl)
                              ;; [Clyc] 2026-12-29 (sweep binneg): a kind of the required collection
                              ;; is not refused for also having a genl disjoint with it (#$Bigfoot is
                              ;; an #$Organism-Whole and a #$MythologicalThing with every microtheory
                              ;; in view); the server takes it, as it does an instance.
                              (when (and (not (and (fort-p arg) (ignore-errors (genls? arg arg-genl))))
                                         (any-disjoint-with? genl-collections arg-genl))
                                (when *noting-at-violations?*
                                  ;; missing-larkc 11286 likely notes arg-not-genl-disjoint violations
                                  (note-at-violation (list :mal-arg-not-genls-disjoint reln argnum arg)))
                                (setf result t)
                                (setf done? (at-finished? result))))))))))))
            ;; Non-Quote branch
            (let ((already-resourcing-p *resourcing-sbhl-marking-spaces-p*))
              (let* ((*resourced-sbhl-marking-space-limit* (determine-resource-limit already-resourcing-p 10))
                     (*resourced-sbhl-marking-spaces* (possibly-new-marking-resource already-resourcing-p))
                     (*resourcing-sbhl-marking-spaces-p* t))
                (applicable-arg-type-collections reln argnum :arg-genls)
                (when *at-applicable-arg-types*
                  (let ((genl-collections (arg-collections arg :genls *at-arg-type* (mt-info))))
                    (let ((*ignoring-sdc?* (or *within-assert* (not *at-check-not-sdc?*))))
                      (unless done?
                        (dolist (arg-genl *at-applicable-arg-types*)
                          (when done? (return))
                          (when (fort-p arg-genl)
                            ;; [Clyc] 2026-12-29 (sweep binneg): a kind of the required collection
                            ;; is not refused for also having a genl disjoint with it (#$Bigfoot is
                            ;; an #$Organism-Whole and a #$MythologicalThing with every microtheory
                            ;; in view); the server takes it, as it does an instance.
                            (when (and (not (and (fort-p arg) (ignore-errors (genls? arg arg-genl))))
                                       (any-disjoint-with? genl-collections arg-genl))
                              (when *noting-at-violations?*
                                ;; missing-larkc 11287 likely notes arg-not-genl-disjoint violations
                                (note-at-violation (list :mal-arg-not-genls-disjoint reln argnum arg)))
                              (setf result t)
                              (setf done? (at-finished? result)))))))))))))
      result)))

;; (defun arg-not-genl-disjoint-violations (reln arg argnum col) ...) -- no body, commented declareFunction

;; [Clyc] NEW. True when an open format among the applicable ones is declared
;; for RELN itself. One that is inherited from a more general predicate does
;; not lift a single-entry format: #$prettyString-Canonical is single-entry
;; in its second place though #$prettyString is open there, and the server
;; affirms (#$not (#$prettyString-Canonical X "another string")) (sampneg).
(defun clyc-open-format-declared-on-reln? (reln argnum)
  (and (intersection *at-applicable-arg-types*
                     (list #$SetTheFormat #$openEntryFormatInArgs))
       (or (not (fort-p reln))
           (let ((open (list #$SetTheFormat #$openEntryFormatInArgs))
                 (binary (find-constant (format nil "arg~dFormat" argnum)))
                 (*mt* #$EverythingPSC)
                 (*relevant-mt-function* #'relevant-mt-is-everything))
             (or (and binary
                      (intersection open (ignore-errors (pred-values reln binary))))
                 (dolist (assertion (ignore-errors (gather-gaf-arg-index reln 1 #$argFormat)) nil)
                   (let ((formula (gaf-formula assertion)))
                     (when (and (eql argnum (third formula))
                                (member (fourth formula) open))
                       (return t)))))))))

;; [Clyc] NEW. (#$singleEntryFormatInArgs RELN N) declares the same thing as
;; (#$argFormat RELN N #$SingleEntry), and the server holds a predicate to it:
;; after (P a b) it refuses (P a c) and affirms (#$not (P a c)) (steps test
;; sefneg). #$strictlyFunctionalInArgs and #$functionalInArgs do neither.
(defun clyc-note-single-entry-format-in-args (reln argnum)
  ;; Any open format lifts it, one inherited from a genl-pred too: the server
  ;; does not deny (#$collectionUnion A S) beside a stored (#$collectionUnion
  ;; B S), where #$covering above it is open in that place (answers test
  ;; sampnegnat). A #$SingleEntry given by #$argFormat is lifted only by an
  ;; open format on the predicate itself (see below).
  ;; Not #$equals and what is beneath it (#$rewriteOf): the KB declares both
  ;; places of #$equals single-entry, and the server accepts (#$equals a c)
  ;; beside (#$equals a b) all the same (steps test eqscen).
  ;; Not #$collectionIntersection: the server takes any number of collections
  ;; for one set, (#$collectionIntersection #$Line (#$TheSet #$RingFinger
  ;; #$LeftObject)) beside a stored one and two new ones after it, and so a
  ;; stored fact can be asserted again after its removal (sampassert2,
  ;; sampassert3, sampcount). Why is not found: it holds
  ;; #$collectionIntersection2 and a new predicate with the same declarations
  ;; (a set format or an open format in the other place, the same types, the
  ;; same genl-pred) to one entry (probed 2026-12-25).
  (when (and (fort-p reln)
             (not (eq reln #$equals))
             (not (eq reln #$collectionIntersection))
             (not (ignore-errors (genl-predicate? reln #$equals #$EverythingPSC)))
             ;; (the constant #$openEntryFormatInArgs given as a format by a
             ;; genl-pred does not lift it: #$functionCorrespondingPredicate
             ;; under #$functionCorrespondingPredicate-Generic stays
             ;; single-entry in its third place, answers test sampneg2)
             (not (member #$SetTheFormat *at-applicable-arg-types*))
             (member argnum (ignore-errors
                             (pred-values-in-any-mt reln #$singleEntryFormatInArgs))))
    (pushnew #$SingleEntry *at-applicable-arg-types*)))

(defun mal-arg-format? (reln arg argnum)
  "[Cyc] Check arg format constraints for ARGNUM of RELN against ARG."
  (when *at-check-arg-format?*
    (let ((result nil)
          (done? nil))
      (let* ((*at-applicable-arg-types* nil)
             (*at-applicable-arg-types-with-assertions* (new-dictionary #'equal)))
        (if (eq reln #$Quote)
            (let ((*within-quote-form* t))
              (let ((already-resourcing-p *resourcing-sbhl-marking-spaces-p*))
                (let* ((*resourced-sbhl-marking-space-limit* (determine-resource-limit already-resourcing-p 10))
                       (*resourced-sbhl-marking-spaces* (possibly-new-marking-resource already-resourcing-p))
                       (*resourcing-sbhl-marking-spaces-p* t))
                  (applicable-arg-type-collections reln argnum :format)
                (clyc-note-single-entry-format-in-args reln argnum)
                  ;; [Clyc] ASSUMPTION: a place declared open is not held to a
                  ;; narrower format declared for it as well. The KB has
                  ;; both for argument 2 of #$argFormat, and two #$argFormat
                  ;; facts about one predicate, which the interval format
                  ;; alone would forbid.
                  (when (clyc-open-format-declared-on-reln? reln argnum)
                    (setf *at-applicable-arg-types* nil))
                  (when *at-applicable-arg-types*
                    (unless done?
                      (dolist (format *at-applicable-arg-types*)
                        (when done? (return))
                        (let ((*gather-at-format-violations?* t)
                              (*at-format-violations* nil))
                          (when (not (memoized-format-ok? format *at-formula* argnum *mt*))
                            (when *noting-at-violations?*
                              ;; missing-larkc 11288 likely notes arg-format violations
                              (note-at-violation (list :mal-arg-format reln argnum arg)))
                            (setf result t)
                            (setf done? (at-finished? result))))))))))
            ;; Non-Quote branch
            (let ((already-resourcing-p *resourcing-sbhl-marking-spaces-p*))
              (let* ((*resourced-sbhl-marking-space-limit* (determine-resource-limit already-resourcing-p 10))
                     (*resourced-sbhl-marking-spaces* (possibly-new-marking-resource already-resourcing-p))
                     (*resourcing-sbhl-marking-spaces-p* t))
                (applicable-arg-type-collections reln argnum :format)
                (clyc-note-single-entry-format-in-args reln argnum)
                  ;; [Clyc] ASSUMPTION: a place declared open is not held to a
                  ;; narrower format declared for it as well. The KB has
                  ;; both for argument 2 of #$argFormat, and two #$argFormat
                  ;; facts about one predicate, which the interval format
                  ;; alone would forbid.
                  (when (clyc-open-format-declared-on-reln? reln argnum)
                    (setf *at-applicable-arg-types* nil))
                (when *at-applicable-arg-types*
                  (unless done?
                    (dolist (format *at-applicable-arg-types*)
                      (when done? (return))
                      (let ((*gather-at-format-violations?* t)
                            (*at-format-violations* nil))
                        (when (not (memoized-format-ok? format *at-formula* argnum *mt*))
                          (when *noting-at-violations?*
                            ;; missing-larkc 11289 likely notes arg-format violations
                            (note-at-violation (list :mal-arg-format reln argnum arg)))
                          (setf result t)
                          (setf done? (at-finished? result)))))))))))
      result)))

;; (defun arg-format-violations (reln arg argnum format) ...) -- no body, commented declareFunction

(defun mal-inter-arg-isa? (reln ind-arg ind-argnum dep-arg dep-argnum)
  "[Cyc] The inter-arg-isa collections applicable to arg number ARGNUM of relation RELN that do not include ARG."
  (unless (and *at-check-inter-arg-isa?*
               reln ind-arg dep-arg
               (integerp ind-argnum))
    (return-from mal-inter-arg-isa? nil))
  (unless (or (not (inter-arg-isa-cache-initialized?))
              (some-inter-arg-isa-constraint-somewhere? reln))
    (return-from mal-inter-arg-isa? nil))
  (let ((result nil)
        (done? nil))
    (let* ((*at-applicable-arg-types* nil)
           (*at-applicable-arg-types-with-assertions* (new-dictionary #'equal)))
      (if (eq reln #$Quote)
          (let ((*within-quote-form* t))
            (let ((already-resourcing-p *resourcing-sbhl-marking-spaces-p*))
              (let* ((*resourced-sbhl-marking-space-limit* (determine-resource-limit already-resourcing-p 10))
                     (*resourced-sbhl-marking-spaces* (possibly-new-marking-resource already-resourcing-p))
                     (*resourcing-sbhl-marking-spaces-p* t))
                (applicable-inter-arg-type-collections reln ind-arg ind-argnum dep-argnum :inter-arg-isa *at-check-non-constant-inter-arg-isa?*)
                (when *at-applicable-arg-types*
                  (unless done?
                    (dolist (inter-arg-isas *at-applicable-arg-types*)
                      (when done? (return))
                      (let ((*wff-violations* nil)
                            (*permitting-denotational-terms-admitted-by-defn-via-isa?* nil))
                        (destructuring-bind (ind-arg-isa dep-arg-isa) inter-arg-isas
                          (declare (ignore ind-arg-isa))
                          (when (fort-p dep-arg-isa)
                            (cond
                              ((isa? dep-arg dep-arg-isa))
                              ((defns-admit? dep-arg-isa dep-arg))
                              (t
                               (when *noting-at-violations?*
                                 ;; missing-larkc 11290 likely notes inter-arg-isa violations -- [Clyc] RECONSTRUCTED below
                                 (note-at-violation (list :inter-arg-isa reln ind-argnum ind-arg dep-argnum dep-arg))
                                 ;; missing-larkc 11291 likely notes wff-violations -- [Clyc] RECONSTRUCTED below
                                 nil)
                               (setf result t)
                               (setf done? (at-finished? result)))))))))))))
          ;; Non-Quote branch
          (let ((already-resourcing-p *resourcing-sbhl-marking-spaces-p*))
            (let* ((*resourced-sbhl-marking-space-limit* (determine-resource-limit already-resourcing-p 10))
                   (*resourced-sbhl-marking-spaces* (possibly-new-marking-resource already-resourcing-p))
                   (*resourcing-sbhl-marking-spaces-p* t))
              (applicable-inter-arg-type-collections reln ind-arg ind-argnum dep-argnum :inter-arg-isa *at-check-non-constant-inter-arg-isa?*)
              (when *at-applicable-arg-types*
                (unless done?
                  (dolist (inter-arg-isas *at-applicable-arg-types*)
                    (when done? (return))
                    (let ((*wff-violations* nil)
                          (*permitting-denotational-terms-admitted-by-defn-via-isa?* nil))
                      (destructuring-bind (ind-arg-isa dep-arg-isa) inter-arg-isas
                        (declare (ignore ind-arg-isa))
                        (when (fort-p dep-arg-isa)
                          (cond
                            ((isa? dep-arg dep-arg-isa))
                            ((defns-admit? dep-arg-isa dep-arg))
                            (t
                             (when *noting-at-violations?*
                               ;; missing-larkc 11292 likely notes inter-arg-isa violations -- [Clyc] RECONSTRUCTED below
                               (note-at-violation (list :inter-arg-isa reln ind-argnum ind-arg dep-argnum dep-arg))
                               ;; missing-larkc 11293 likely notes wff-violations -- [Clyc] RECONSTRUCTED below
                               nil)
                             (setf result t)
                             (setf done? (at-finished? result))))))))))))))
    result))

;; (defun inter-arg-isa-violations (reln ind-arg ind-argnum dep-arg dep-argnum ind-arg-isa dep-arg-isa) ...) -- no body, commented declareFunction
;; (defun inter-arg-violations (reln ind-arg ind-argnum dep-arg dep-argnum ind-arg-type dep-arg-type module) ...) -- no body, commented declareFunction

(defun mal-inter-arg-not-isa? (reln ind-arg ind-argnum dep-arg dep-argnum)
  "[Cyc] The inter-arg-not-isa collections applicable to arg number ARGNUM of relation RELN that do not include ARG."
  (unless (and *at-check-inter-arg-not-isa?*
               reln ind-arg dep-arg
               (integerp ind-argnum))
    (return-from mal-inter-arg-not-isa? nil))
  (unless (some-inter-arg-not-isa-constraint-somewhere? reln)
    (return-from mal-inter-arg-not-isa? nil))
  (let ((result nil)
        (done? nil))
    (let* ((*at-applicable-arg-types* nil)
           (*at-applicable-arg-types-with-assertions* (new-dictionary #'equal)))
      (if (eq reln #$Quote)
          (let ((*within-quote-form* t))
            (let ((already-resourcing-p *resourcing-sbhl-marking-spaces-p*))
              (let* ((*resourced-sbhl-marking-space-limit* (determine-resource-limit already-resourcing-p 10))
                     (*resourced-sbhl-marking-spaces* (possibly-new-marking-resource already-resourcing-p))
                     (*resourcing-sbhl-marking-spaces-p* t))
                (applicable-inter-arg-type-collections reln ind-arg ind-argnum dep-argnum :inter-arg-not-isa t)
                (when *at-applicable-arg-types*
                  (unless done?
                    (dolist (inter-arg-not-isas *at-applicable-arg-types*)
                      (when done? (return))
                      (let ((*wff-violations* nil)
                            (*permitting-denotational-terms-admitted-by-defn-via-isa?* nil))
                        (destructuring-bind (ind-arg-isa dep-arg-isa) inter-arg-not-isas
                          (declare (ignore ind-arg-isa))
                          (when (fort-p dep-arg-isa)
                            (let ((module nil))
                              (cond
                                ((isa? dep-arg dep-arg-isa)
                                 (setf module :mal-arg-wrt-inter-arg-not-isa)
                                 (setf result t)
                                 (setf done? (at-finished? result)))
                                ((defns-admit? dep-arg-isa dep-arg)
                                 (setf module :mal-arg-wrt-inter-arg-not-defn)
                                 (setf result t)
                                 (setf done? (at-finished? result))))
                              (when module
                                (when *noting-at-violations?*
                                  ;; missing-larkc 11294 likely notes inter-arg-not-isa violations -- [Clyc] RECONSTRUCTED below
                                  (note-at-violation (list :inter-arg-not-isa reln ind-argnum ind-arg dep-argnum dep-arg))
                                  ;; missing-larkc 11295 likely notes wff-violations -- [Clyc] RECONSTRUCTED below
                                  nil))))))))))))
          ;; Non-Quote branch
          (let ((already-resourcing-p *resourcing-sbhl-marking-spaces-p*))
            (let* ((*resourced-sbhl-marking-space-limit* (determine-resource-limit already-resourcing-p 10))
                   (*resourced-sbhl-marking-spaces* (possibly-new-marking-resource already-resourcing-p))
                   (*resourcing-sbhl-marking-spaces-p* t))
              (applicable-inter-arg-type-collections reln ind-arg ind-argnum dep-argnum :inter-arg-not-isa t)
              (when *at-applicable-arg-types*
                (unless done?
                  (dolist (inter-arg-not-isas *at-applicable-arg-types*)
                    (when done? (return))
                    (let ((*wff-violations* nil)
                          (*permitting-denotational-terms-admitted-by-defn-via-isa?* nil))
                      (destructuring-bind (ind-arg-isa dep-arg-isa) inter-arg-not-isas
                        (declare (ignore ind-arg-isa))
                        (when (fort-p dep-arg-isa)
                          (let ((module nil))
                            (cond
                              ((isa? dep-arg dep-arg-isa)
                               (setf module :mal-arg-wrt-inter-arg-not-isa)
                               (setf result t)
                               (setf done? (at-finished? result)))
                              ((defns-admit? dep-arg-isa dep-arg)
                               (setf module :mal-arg-wrt-inter-arg-not-defn)
                               (setf result t)
                               (setf done? (at-finished? result))))
                            (when module
                              (when *noting-at-violations?*
                                ;; missing-larkc 11296 likely notes inter-arg-not-isa violations -- [Clyc] RECONSTRUCTED below
                                (note-at-violation (list :inter-arg-not-isa reln ind-argnum ind-arg dep-argnum dep-arg))
                                ;; missing-larkc 11297 likely notes wff-violations -- [Clyc] RECONSTRUCTED below
                                nil)))))))))))))
    result))

(defun some-inter-arg-not-isa-constraint-somewhere? (reln)
  "[Cyc] Check if there is any inter-arg-not-isa constraint somewhere for RELN."
  (or (some-pred-assertion-somewhere? #$interArgNotIsa1-2 reln 1)
      (some-pred-assertion-somewhere? #$interArgNotIsa2-1 reln 1)))

;; (defun some-inter-arg-genl-assertion-somewhere? (reln) ...) -- no body, commented declareFunction
;; (defun some-inter-arg-genl-constraint-somewhere? (reln) ...) -- no body, commented declareFunction
;; (defun mal-inter-arg-genl? (reln ind-arg ind-argnum dep-arg dep-argnum) ...) -- no body, commented declareFunction
;; (defun inter-arg-genl-violations (reln ind-arg ind-argnum dep-arg dep-argnum ind-arg-genl dep-arg-genl) ...) -- no body, commented declareFunction

(defun mal-inter-arg-not-isa-disjoint? (reln ind-arg ind-argnum dep-arg dep-argnum)
  "[Cyc] The inter-arg-isa collections applicable to arg number ARGNUM of relation RELN that are known to not include ARG."
  (unless (and *at-check-inter-arg-isa?*
               *at-check-not-isa-disjoint?*
               ind-arg
               (integerp ind-argnum))
    (return-from mal-inter-arg-not-isa-disjoint? nil))
  (unless (or (not (inter-arg-isa-cache-initialized?))
              (some-inter-arg-isa-constraint-somewhere? reln))
    (return-from mal-inter-arg-not-isa-disjoint? nil))
  (let ((result nil)
        (done? nil))
    (let* ((*at-applicable-arg-types* nil)
           (*at-applicable-arg-types-with-assertions* (new-dictionary #'equal)))
      (if (eq reln #$Quote)
          (let ((*within-quote-form* t))
            (let ((already-resourcing-p *resourcing-sbhl-marking-spaces-p*))
              (let* ((*resourced-sbhl-marking-space-limit* (determine-resource-limit already-resourcing-p 10))
                     (*resourced-sbhl-marking-spaces* (possibly-new-marking-resource already-resourcing-p))
                     (*resourcing-sbhl-marking-spaces-p* t))
                (applicable-inter-arg-type-collections reln ind-arg ind-argnum dep-argnum :inter-arg-isa *at-check-non-constant-inter-arg-isa?*)
                (when *at-applicable-arg-types*
                  (unless done?
                    (dolist (inter-arg-isas *at-applicable-arg-types*)
                      (when done? (return))
                      (destructuring-bind (ind-arg-isa dep-arg-isa) inter-arg-isas
                        (declare (ignore ind-arg-isa))
                        (when (fort-p dep-arg-isa)
                          (let ((isa-collections (arg-collections dep-arg :isa *at-arg-type* (mt-info))))
                            (when (any-disjoint-with? isa-collections dep-arg-isa)
                              (when *noting-at-violations?*
                                ;; missing-larkc 11298 likely notes inter-arg-not-isa-disjoint violations -- [Clyc] RECONSTRUCTED below
                                (note-at-violation (list :inter-arg-not-isa-disjoint reln ind-argnum ind-arg dep-argnum dep-arg)))
                              (setf result t)
                              (setf done? (at-finished? result))))
                          (let ((*wff-violations* nil))
                            (when (not done?)
                              (cond
                                ((and (eq :naut *at-arg-type*)
                                      (formula-find-if #'variable-term-wrt-arg-type? dep-arg)))
                                 ;; [Clyc] 2026-12-29 (steps test iargrule): a number or a
                                 ;; string must be an instance, by a defn if no other way;
                                 ;; the server refuses (P a 5) where the place wants an
                                 ;; instance of a collection with no defn. A term is refused
                                 ;; only for a type known to be disjoint.
                                 ((and (atom dep-arg)
                                       (not (fort-p dep-arg))
                                       (not (variable-term-wrt-arg-type? dep-arg))
                                       (not (ignore-errors (isa? dep-arg dep-arg-isa)))
                                       (not (ignore-errors (defns-admit? dep-arg-isa dep-arg))))
                                  (when *noting-at-violations?*
                                    (note-at-violation (list :inter-arg-isa reln ind-argnum ind-arg dep-argnum dep-arg)))
                                  (setf result t)
                                  (setf done? (at-finished? result)))
                                ((defns-reject? dep-arg-isa dep-arg)
                                 (when *noting-at-violations?*
                                   ;; missing-larkc 11299 likely notes defn-reject violations -- [Clyc] RECONSTRUCTED below
                                   (note-at-violation (list :defn-reject reln ind-argnum ind-arg dep-argnum dep-arg))
                                   ;; missing-larkc 11300 likely notes wff-violations -- [Clyc] RECONSTRUCTED below
                                   nil)
                                 (setf result t)
                                 (setf done? (at-finished? result))))))))))))))
          ;; Non-Quote branch
          (let ((already-resourcing-p *resourcing-sbhl-marking-spaces-p*))
            (let* ((*resourced-sbhl-marking-space-limit* (determine-resource-limit already-resourcing-p 10))
                   (*resourced-sbhl-marking-spaces* (possibly-new-marking-resource already-resourcing-p))
                   (*resourcing-sbhl-marking-spaces-p* t))
              (applicable-inter-arg-type-collections reln ind-arg ind-argnum dep-argnum :inter-arg-isa *at-check-non-constant-inter-arg-isa?*)
              (when *at-applicable-arg-types*
                (unless done?
                  (dolist (inter-arg-isas *at-applicable-arg-types*)
                    (when done? (return))
                    (destructuring-bind (ind-arg-isa dep-arg-isa) inter-arg-isas
                      (declare (ignore ind-arg-isa))
                      (when (fort-p dep-arg-isa)
                        (let ((isa-collections (arg-collections dep-arg :isa *at-arg-type* (mt-info))))
                          (when (any-disjoint-with? isa-collections dep-arg-isa)
                            (when *noting-at-violations?*
                              ;; missing-larkc 11301 likely notes inter-arg-not-isa-disjoint violations -- [Clyc] RECONSTRUCTED below
                              (note-at-violation (list :inter-arg-not-isa-disjoint reln ind-argnum ind-arg dep-argnum dep-arg)))
                            (setf result t)
                            (setf done? (at-finished? result))))
                        (let ((*wff-violations* nil))
                          (when (not done?)
                            (cond
                              ((and (eq :naut *at-arg-type*)
                                    (formula-find-if #'variable-term-wrt-arg-type? dep-arg)))
                               ;; [Clyc] 2026-12-29 (steps test iargrule): a number or a
                               ;; string must be an instance, by a defn if no other way;
                               ;; the server refuses (P a 5) where the place wants an
                               ;; instance of a collection with no defn. A term is refused
                               ;; only for a type known to be disjoint.
                               ((and (atom dep-arg)
                                     (not (fort-p dep-arg))
                                     (not (variable-term-wrt-arg-type? dep-arg))
                                     (not (ignore-errors (isa? dep-arg dep-arg-isa)))
                                     (not (ignore-errors (defns-admit? dep-arg-isa dep-arg))))
                                (when *noting-at-violations?*
                                  (note-at-violation (list :inter-arg-isa reln ind-argnum ind-arg dep-argnum dep-arg)))
                                (setf result t)
                                (setf done? (at-finished? result)))
                              ((defns-reject? dep-arg-isa dep-arg)
                               (when *noting-at-violations?*
                                 ;; missing-larkc 11302 likely notes defn-reject violations -- [Clyc] RECONSTRUCTED below
                                 (note-at-violation (list :defn-reject reln ind-argnum ind-arg dep-argnum dep-arg))
                                 ;; missing-larkc 11303 likely notes wff-violations -- [Clyc] RECONSTRUCTED below
                                 nil)
                               (setf result t)
                               (setf done? (at-finished? result)))))))))))))
          ))
    result))

;; (defun inter-arg-not-isa-disjoint-violations (reln ind-arg ind-argnum dep-arg dep-argnum ind-arg-isa dep-arg-isa) ...) -- no body, commented declareFunction
;; (defun mal-inter-arg-not-genl-disjoint? (reln ind-arg ind-argnum dep-arg dep-argnum) ...) -- no body, commented declareFunction
;; (defun inter-arg-not-genl-disjoint-violations (reln ind-arg ind-argnum dep-arg dep-argnum ind-arg-genl dep-arg-genl) ...) -- no body, commented declareFunction

(defun mal-inter-arg-format? (reln ind-arg ind-argnum dep-arg dep-argnum)
  "[Cyc] The inter-arg-format collections applicable to arg number ARGNUM of relation RELN that do not include ARG."
  (declare (ignore dep-arg))
  (unless (and *at-check-inter-arg-format?*
               ind-arg
               (integerp ind-argnum))
    (return-from mal-inter-arg-format? nil))
  (unless (or (not (inter-arg-format-cache-initialized?))
              (some-inter-arg-format-constraint-somewhere? reln))
    (return-from mal-inter-arg-format? nil))
  (let ((result nil)
        (done? nil))
    (let* ((*at-applicable-arg-types* nil)
           (*at-applicable-arg-types-with-assertions* (new-dictionary #'equal)))
      (if (eq reln #$Quote)
          (let ((*within-quote-form* t))
            (let ((already-resourcing-p *resourcing-sbhl-marking-spaces-p*))
              (let* ((*resourced-sbhl-marking-space-limit* (determine-resource-limit already-resourcing-p 10))
                     (*resourced-sbhl-marking-spaces* (possibly-new-marking-resource already-resourcing-p))
                     (*resourcing-sbhl-marking-spaces-p* t))
                (applicable-inter-arg-type-collections reln ind-arg ind-argnum dep-argnum :inter-arg-format *at-check-non-constant-inter-arg-format?*)
                (when *at-applicable-arg-types*
                  (unless done?
                    (dolist (inter-arg-format *at-applicable-arg-types*)
                      (when done? (return))
                      (destructuring-bind (ind-arg-isa dep-arg-format) inter-arg-format
                        (declare (ignore ind-arg-isa))
                        (when (not (memoized-format-ok? dep-arg-format *at-formula* dep-argnum *mt*))
                          (when *noting-at-violations?*
                            ;; missing-larkc 11304 likely notes inter-arg-format violations -- [Clyc] RECONSTRUCTED below
                            (note-at-violation (list :inter-arg-format reln ind-argnum ind-arg dep-argnum dep-arg)))
                          (setf result t)
                          (setf done? (at-finished? result))))))))))
          ;; Non-Quote branch
          (let ((already-resourcing-p *resourcing-sbhl-marking-spaces-p*))
            (let* ((*resourced-sbhl-marking-space-limit* (determine-resource-limit already-resourcing-p 10))
                   (*resourced-sbhl-marking-spaces* (possibly-new-marking-resource already-resourcing-p))
                   (*resourcing-sbhl-marking-spaces-p* t))
              (applicable-inter-arg-type-collections reln ind-arg ind-argnum dep-argnum :inter-arg-format *at-check-non-constant-inter-arg-format?*)
              (when *at-applicable-arg-types*
                (unless done?
                  (dolist (inter-arg-format *at-applicable-arg-types*)
                    (when done? (return))
                    (destructuring-bind (ind-arg-isa dep-arg-format) inter-arg-format
                      (declare (ignore ind-arg-isa))
                      (when (not (memoized-format-ok? dep-arg-format *at-formula* dep-argnum *mt*))
                        (when *noting-at-violations?*
                          ;; missing-larkc 11305 likely notes inter-arg-format violations -- [Clyc] RECONSTRUCTED below
                          (note-at-violation (list :inter-arg-format reln ind-argnum ind-arg dep-argnum dep-arg)))
                        (setf result t)
                        (setf done? (at-finished? result)))))))))))
    result))

;; (defun inter-arg-format-violations (reln ind-arg ind-argnum dep-arg dep-argnum ind-arg-isa dep-arg-format) ...) -- no body, commented declareFunction

(defun some-inter-arg-different-assertion-somewhere? (reln)
  "[Cyc] Check if there is any interArgDifferent assertion somewhere for RELN."
  (some-pred-assertion-somewhere? #$interArgDifferent reln 1))

(defun some-inter-arg-different-constraint-somewhere? (reln)
  "[Cyc] Check if there is any interArgDifferent constraint somewhere for RELN, via genl-preds."
  ;; Java body was a massive inline expansion of do-all-genl-preds + check.
  ;; Collapsed to iterate all-genl-predicates and check each.
  (let ((found-one? nil))
    (when (predicate? reln)
      (dolist (genl-pred (all-genl-predicates reln))
        (when found-one? (return))
        (when (some-inter-arg-different-assertion-somewhere? genl-pred)
          (setf found-one? t))))
    found-one?))

(defun clyc-inter-arg-different-via-inverse? (reln argnum-1 argnum-2)
  (and (fort-p reln)
       (member argnum-1 '(1 2)) (member argnum-2 '(1 2)) (not (eql argnum-1 argnum-2))
       (ignore-errors (predicate? reln))
       (some (lambda (inverse)
               (and (fort-p inverse)
                    (some-inter-arg-different-assertion-somewhere? inverse)
                    (some (lambda (assertion)
                            (and (eq :true (assertion-truth assertion))
                                 (ignore-errors (relevant-mt? (assertion-mt assertion)))
                                 (let ((n (gaf-arg2 assertion)) (m (gaf-arg3 assertion)))
                                   (and (member n '(1 2)) (member m '(1 2)) (not (eql n m))))))
                          (ignore-errors (gather-gaf-arg-index inverse 1 #$interArgDifferent)))))
             (ignore-errors (all-genl-inverses reln)))))

;; [Clyc] NEW 2027-01-02 (forms test quantcnt). Two terms that a #$rewriteOf
;; fact makes equal are not different for an #$interArgDifferent constraint:
;; the server does not admit (#$coExtensional #$List (#$ListOfTypeFn #$Thing))
;; (and so proves its negation by :ADMIT), as it does not admit
;; (#$coExtensional #$List #$List).
(defun clyc-inter-arg-same? (arg1 arg2)
  (or (equals? arg1 arg2)
      (and (or (fort-p arg1) (fort-p arg2))
           (ignore-errors (rewrite-equal? arg1 arg2)))))

(defun mal-inter-arg-different? (reln ind-arg ind-argnum dep-arg dep-argnum)
  "[Cyc] Are there any inter-arg-different constraints that ARG violates for relation RELN?"
  (unless *at-check-inter-arg-different?*
    (return-from mal-inter-arg-different? nil))
  ;; [Clyc] 2026-12-29 (sweep binneg): the constraint also comes down from a
  ;; predicate that RELN is the inverse of. (#$collectionSalientSpec #$Dog
  ;; #$Dog) is refused on the server with every microtheory in view
  ;; (:MAL-ARG-WRT-INTER-ARG-DIFFERENT ... (:VIA-GENL-INVERSE #$genls)); only
  ;; the genl predicates were looked at.
  (when (and (clyc-inter-arg-same? dep-arg ind-arg)
             (clyc-inter-arg-different-via-inverse? reln ind-argnum dep-argnum))
    (when *noting-at-violations?*
      (note-at-violation (list :inter-arg-different reln ind-argnum ind-arg dep-argnum dep-arg)))
    (return-from mal-inter-arg-different? t))
  (unless (some-inter-arg-different-constraint-somewhere? reln)
    (return-from mal-inter-arg-different? nil))
  (let ((result nil)
        (done? nil))
    (let* ((*at-applicable-arg-types* nil)
           (*at-applicable-arg-types-with-assertions* (new-dictionary #'equal)))
      (if (eq reln #$Quote)
          (let ((*within-quote-form* t))
            (let ((already-resourcing-p *resourcing-sbhl-marking-spaces-p*))
              (let* ((*resourced-sbhl-marking-space-limit* (determine-resource-limit already-resourcing-p 10))
                     (*resourced-sbhl-marking-spaces* (possibly-new-marking-resource already-resourcing-p))
                     (*resourcing-sbhl-marking-spaces-p* t))
                (applicable-inter-arg-type-pred-collections reln ind-arg ind-argnum dep-argnum :inter-arg-different t)
                (when *at-applicable-arg-types*
                  (unless done?
                    (dolist (inter-arg-different *at-applicable-arg-types*)
                      (when done? (return))
                      (destructuring-bind (argnum1 argnum2) inter-arg-different
                        (when (and (eq argnum1 dep-argnum)
                                   (eq argnum2 ind-argnum))
                          (when (clyc-inter-arg-same? dep-arg ind-arg)
                            (when *noting-at-violations?*
                              ;; missing-larkc 11306 likely notes inter-arg-different violations (Quote branch) -- [Clyc] RECONSTRUCTED below
                              (note-at-violation (list :inter-arg-different reln ind-argnum ind-arg dep-argnum dep-arg)))
                            (setf result t)
                            (setf done? (at-finished? result)))))))))))
          ;; Non-Quote branch
          (let ((already-resourcing-p *resourcing-sbhl-marking-spaces-p*))
            (let* ((*resourced-sbhl-marking-space-limit* (determine-resource-limit already-resourcing-p 10))
                   (*resourced-sbhl-marking-spaces* (possibly-new-marking-resource already-resourcing-p))
                   (*resourcing-sbhl-marking-spaces-p* t))
              (applicable-inter-arg-type-pred-collections reln ind-arg ind-argnum dep-argnum :inter-arg-different t)
              (when *at-applicable-arg-types*
                (unless done?
                  (dolist (inter-arg-different *at-applicable-arg-types*)
                    (when done? (return))
                    (destructuring-bind (argnum1 argnum2) inter-arg-different
                      (when (and (eq argnum1 dep-argnum)
                                 (eq argnum2 ind-argnum))
                        (when (clyc-inter-arg-same? dep-arg ind-arg)
                          (when *noting-at-violations?*
                            ;; missing-larkc 11307 likely notes inter-arg-different violations (non-Quote) -- [Clyc] RECONSTRUCTED below
                            (note-at-violation (list :inter-arg-different reln ind-argnum ind-arg dep-argnum dep-arg)))
                          (setf result t)
                          (setf done? (at-finished? result)))))))))))
      result)))

;; [Clyc] NEW. Whether the reified function term NART was given its
;; function's result types when it was made: its arguments meet the
;; function's argument types.
(defun clyc-nart-has-result-types? (nart)
  (let ((formula (ignore-errors (nart-el-formula nart))))
    (cond ((gethash nart *clyc-narts-made-without-result-types*) nil)
          ((not (consp formula)) t)
          ((not (fort-p (car formula))) t)
          ;; a term of the loaded KB: as it would be judged now
          (t (and (ignore-errors (naut-args-well-typed-anywhere? formula)) t)))))

(defun arg-collections-internal (arg constraint-type v-arg-type mt-info)
  "[Cyc] Compute the arg collections for ARG of CONSTRAINT-TYPE and V-ARG-TYPE; uncached."
  (declare (ignore mt-info))
  (case constraint-type
    (:isa
     (case v-arg-type
       ;; [Clyc] The stripped branches of this function (3657, 11258, 3722,
       ;; 11313, 11259, 4989, 11257) are RECONSTRUCTED from the two that
       ;; were left: a weak FORT gives what is asserted of it, so a strong
       ;; one gives everything that follows, and a function term that is not
       ;; reified gives what its function's result types give.
       ;; [Clyc] a function term reified a moment ago, in the sentence
       ;; being checked, has its result types only once its #$termOfUnit
       ;; hook has run: (#$isa X (F C)) for a new collection-denoting term
       ;; was refused. What its function gives is counted too.
       ;; [Clyc] 2027-01-01 (steps test fnres): but not for a reified term
       ;; whose arguments do not meet its function's argument types. The
       ;; server gives such a term no result types when it is made (see
       ;; ADD-TERM-OF-UNIT) and from then on holds nothing against it:
       ;; with (F4 E), E not known to be of F4's argument type, reified,
       ;; every sentence refused for the unreified term is well formed.
       (:strong-fort (if (nart-p arg)
                         (union (all-isa arg)
                                (and (clyc-nart-has-result-types? arg)
                                     (ignore-errors (naut-all-isa (nart-el-formula arg)))))
                         (all-isa arg)))
       (:weak-fort (if (nart-p arg)
                       (union (weak-fort-isa-collections arg)
                              (and (clyc-nart-has-result-types? arg)
                                   (ignore-errors (naut-all-isa (nart-el-formula arg)))))
                       (weak-fort-isa-collections arg)))
       (:naut (let ((nart (ignore-errors (find-nart arg))))
                (if (and nart (not (clyc-nart-has-result-types? nart)))
                    (all-isa nart)
                    (ignore-errors (naut-all-isa arg)))))))
    (:quoted-isa
     (case v-arg-type
       (:strong-fort (all-quoted-isa arg))
       (:weak-fort (let ((fort (if (fort-p arg) arg (ignore-errors (find-nart arg)))))
                     (and fort (pred-values fort #$quotedIsa 1 2))))
       (:naut nil)))
    (:genls
     (case v-arg-type
       (:strong-fort (all-genls arg))
       (:weak-fort (weak-fort-genls-collections arg))
       (:naut nil)))))

;; Globally cached: Java uses caching_state + sxhash_calc_4 with register_hl_store_cache_clear_callback.
;; defun-cached with :clear-when :hl-store-modified reproduces the same semantics and auto-generates
;; clear-arg-collections (matching Java's clear_arg_collections body).
(defun-cached arg-collections (arg constraint-type v-arg-type mt-info)
    (:test equal :capacity 1024 :initial-size 0 :clear-when :hl-store-modified)
  (arg-collections-internal arg constraint-type v-arg-type mt-info))

(defun weak-fort-isa-collections (v-term)
  "[Cyc] Return asserted-isa collections for V-TERM if it's a fort or reifiable nart."
  (cond
    ((fort-p v-term) (asserted-isa v-term))
    ;; missing-larkc 10324 likely calls find-ground-naut or similar
    ;; [Clyc] was (missing-larkc 10324): the NART for the formula, if there is one
    ((reifiable-nat? v-term)
     (let ((nart (ignore-errors (find-nart v-term))))
       (and nart (asserted-isa nart))))))

(defun weak-fort-genls-collections (v-term)
  "[Cyc] Return asserted-genls collections for V-TERM if it's a fort or reifiable nart."
  (cond
    ((fort-p v-term) (asserted-genls v-term))
    ;; missing-larkc 10327 likely calls find-ground-naut or similar
    ;; [Clyc] was (missing-larkc 10327)
    ((reifiable-nat? v-term)
     (let ((nart (ignore-errors (find-nart v-term))))
       (and nart (asserted-genls nart))))))

(defun applicable-arg-type-collections (reln argnum constraint-type)
  "[Cyc] Gather applicable arg-type collections for RELN at ARGNUM by CONSTRAINT-TYPE."
  (let ((constraint-pred (constraint-pred constraint-type argnum reln)))
    (applicable-arg-type-collections-int constraint-pred reln argnum constraint-type :self)
    (when (fort-p reln)
      (let ((asserted-genl-preds-or-inverse? (or (asserted-genl-predicates? reln)
                                                  (asserted-genl-inverses? reln))))
        (when (and *at-check-genl-preds?* asserted-genl-preds-or-inverse?)
          (dolist (reln-genl-pred (all-genl-preds reln))
            (unless (eq reln-genl-pred reln)
              (applicable-arg-type-collections-int constraint-pred reln-genl-pred argnum constraint-type :via-genl-pred))))
        (when (and *at-check-genl-inverses?*
                   asserted-genl-preds-or-inverse?
                   (or (eql argnum 1) (eql argnum 2)))
          (let ((inverse-constraint-pred (inverse-pred constraint-type argnum reln))
                (inverse-argnum (inverse-argnum argnum)))
            (dolist (inverse-reln (all-genl-inverses reln))
              (unless (eq inverse-reln reln)
                (applicable-arg-type-collections-int inverse-constraint-pred inverse-reln inverse-argnum constraint-type :via-genl-inverse))))))))
  *at-applicable-arg-types*)

(defun applicable-arg-type-collections-int (constraint-pred reln argnum constraint-type via)
  "[Cyc] Internal: collect applicable arg-type collections from the KB for this (pred, reln, argnum)."
  (unless (fort-p constraint-pred)
    (return-from applicable-arg-type-collections-int nil))
  (if (and (not *noting-at-violations?*)
           (at-cache-use-possible? constraint-pred argnum))
      (dolist (v-arg-type (cached-arg-isas-in-relevant-mts reln argnum))
        (pushnew v-arg-type *at-applicable-arg-types*))
      ;; Inline expansion of do-gaf-arg-index for (reln, 1, constraint-pred) -- gaf-arg assertions:
      (let ((constraint-argnum (constraint-pred-constraint-argnum constraint-pred)))
        (when (integerp constraint-argnum)
          (do-gaf-arg-index (assertion reln :index 1 :predicate constraint-pred :truth :true)
            (let ((v-arg-type (gaf-arg assertion constraint-argnum)))
              (pushnew v-arg-type *at-applicable-arg-types*)
              (when *noting-at-violations?*
                (dictionary-push *at-applicable-arg-types-with-assertions*
                                 v-arg-type (list reln via assertion))))))))
  ;; Second pass: multi-arg constraint predicates (e.g. argsIsa, argAndRestIsa)
  (when (consider-multiargs-at-pred?)
    (dolist (at-pred (constraint-preds constraint-type argnum reln))
      (when (and (not (eq at-pred constraint-pred))
                 (or (not (eq at-pred #$argsIsa))
                     (some-args-isa-assertion-somewhere? reln))
                 (or (not (eq at-pred #$argAndRestIsa))
                     (some-arg-and-rest-isa-assertion-somewhere? reln)))
        (let ((constraint-argnum (constraint-pred-constraint-argnum at-pred)))
          (do-gaf-arg-index (assertion reln :index 1 :predicate at-pred :truth :true)
            (let ((v-arg-type (gaf-arg assertion constraint-argnum)))
              (pushnew v-arg-type *at-applicable-arg-types*)
              (when *noting-at-violations?*
                (dictionary-push *at-applicable-arg-types-with-assertions*
                                 v-arg-type (list reln via assertion)))))))))
  *at-applicable-arg-types*)

(defun constraint-pred (constraint-type argnum reln)
  "[Cyc] Return the single arg-type constraint predicate for CONSTRAINT-TYPE."
  (case constraint-type
    (:arg-isa (arg-isa-pred argnum reln *mt*))
    (:arg-quoted-isa (arg-quoted-isa-pred argnum reln *mt*))
    (:arg-genls (arg-genl-pred argnum reln *mt*))
    (:format (argn-format-pred argnum))
    (otherwise (error "Unknown constraint-type ~s" constraint-type))))

(defun constraint-preds (constraint-type argnum reln)
  "[Cyc] Return the list of arg-type constraint predicates for CONSTRAINT-TYPE (multi-arg variants)."
  (case constraint-type
    (:arg-isa (arg-isa-preds argnum reln *mt*))
    (:arg-quoted-isa (arg-quoted-isa-preds argnum reln *mt*))
    (:arg-genls (arg-genl-preds argnum reln *mt*))
    (:format nil)
    (otherwise (error "Unknown constraint-type ~s" constraint-type))))

(defun inverse-pred (constraint-type argnum reln)
  "[Cyc] Return the inverse constraint predicate for the given constraint-type, argnum, and reln."
  (cond
    ((eql constraint-type :arg-isa)
     (arg-isa-inverse argnum reln *mt*))
    ((eql constraint-type :arg-quoted-isa)
     (arg-quoted-isa-inverse argnum reln *mt*))
    ((eql constraint-type :arg-genls)
     (arg-genl-inverse argnum reln *mt*))
    ((eql constraint-type :format)
     (argn-format-inverse argnum))
    (t
     (error "Unknown constraint-type ~s" constraint-type))))

(defun gather-ind-arg-relevant-constraints (ind-arg constraint-type)
  "[Cyc] Gather relevant constraints for the independent arg based on constraint-type."
  (cond
    ((eql constraint-type :inter-arg-isa)
     (setf *ind-arg-relevant-constraints* (all-isa ind-arg)))
    ((eql constraint-type :inter-arg-not-isa)
     (setf *ind-arg-relevant-constraints* (all-isa ind-arg)))
    ((eql constraint-type :inter-arg-genl)
     (setf *ind-arg-relevant-constraints* (all-genls ind-arg)))
    ((eql constraint-type :inter-arg-format)
     (setf *ind-arg-relevant-constraints* (all-isa ind-arg))))
  *ind-arg-relevant-constraints*)

(defun relevant-constraint? (ind-arg ind-arg-type ind-type constraint-type)
  "[Cyc] Check if ind-arg-type is relevant given the constraint-type."
  (when (eq constraint-type :inter-arg-different)
    (return-from relevant-constraint? t))
  (cond
    ((eql ind-type :fort)
     (member-eq? ind-arg-type *ind-arg-relevant-constraints*))
    ((eql ind-type :non-fort)
     (if (eql constraint-type :inter-arg-genl)
         (genl? ind-arg ind-arg-type)
         (quiet-has-type? ind-arg ind-arg-type)))))

(defun applicable-inter-arg-type-collections (reln ind-arg ind-argnum dep-argnum constraint-type check-non-constant?)
  "[Cyc] Gather applicable inter-arg-type collections for RELN."
  (let ((*ind-arg-relevant-constraints* nil))
    (cond
      ((fort-p ind-arg)
       (gather-ind-arg-relevant-constraints ind-arg constraint-type)
       (applicable-inter-arg-type-pred-collections reln ind-arg ind-argnum dep-argnum constraint-type :fort))
      ((variable-wrt-arg-type? ind-arg))
      (check-non-constant?
       (applicable-inter-arg-type-pred-collections reln ind-arg ind-argnum dep-argnum constraint-type :non-fort))))
  *at-applicable-arg-types*)

(defun applicable-inter-arg-type-pred-collections (reln ind-arg ind-argnum dep-argnum constraint-type &optional ind-type)
  "[Cyc] Gather applicable inter-arg-type pred collections for RELN."
  (let ((constraint-pred (inter-arg-constraint-pred constraint-type ind-argnum dep-argnum)))
    (unless (fort-p constraint-pred)
      (return-from applicable-inter-arg-type-pred-collections nil))
    (applicable-inter-arg-type-pred-collections-int constraint-pred reln ind-arg :self constraint-type ind-type)
    (when (fort-p reln)
      (let ((asserted-genl-preds-or-inverse? (or (asserted-genl-predicates? reln)
                                                  (asserted-genl-inverses? reln))))
        (when (and *at-check-genl-preds?* asserted-genl-preds-or-inverse?)
          (dolist (reln-genl-pred (all-genl-preds reln))
            (unless (eq reln-genl-pred reln)
              (applicable-inter-arg-type-pred-collections-int constraint-pred reln-genl-pred ind-arg :via-genl-pred constraint-type ind-type))))
        (when (and *at-check-genl-inverses?* asserted-genl-preds-or-inverse?)
          (let ((inverse-constraint-pred (inter-arg-inverse-pred constraint-type ind-argnum dep-argnum)))
            (dolist (inverse-reln (all-genl-inverses reln))
              (unless (eq inverse-reln reln)
                (applicable-inter-arg-type-pred-collections-int inverse-constraint-pred inverse-reln ind-arg :via-genl-inverse constraint-type ind-type))))))))
  *at-applicable-arg-types*)

(defun applicable-inter-arg-type-pred-collections-int (constraint-pred reln ind-arg via ind-type constraint-type)
  "[Cyc] Internal: gather applicable inter-arg-type collections from GAF index."
  (do-gaf-arg-index (assertion reln :index 1 :predicate constraint-pred)
    (let* ((ind-arg-type (gaf-arg2 assertion))
           (dep-arg-type (gaf-arg3 assertion))
           (inter-arg-type (list ind-arg-type dep-arg-type)))
      (when (relevant-constraint? ind-arg ind-arg-type constraint-type ind-type)
        (pushnew inter-arg-type *at-applicable-arg-types*)
        (when *noting-at-violations?*
          (dictionary-push *at-applicable-arg-types-with-assertions* inter-arg-type (list reln via))))))
  *at-applicable-arg-types*)

(defun inter-arg-constraint-pred (constraint-type ind-argnum dep-argnum)
  "[Cyc] Return the inter-arg constraint predicate for the given constraint-type."
  (cond
    ((eql constraint-type :inter-arg-isa)
     (inter-arg-isa-pred ind-argnum dep-argnum))
    ((eql constraint-type :inter-arg-not-isa)
     ;; [Clyc] was stripped (7195)
     (inter-arg-not-isa-pred ind-argnum dep-argnum))
    ((eql constraint-type :inter-arg-genl)
     ;; [Clyc] was stripped (7192)
     (inter-arg-genl-pred ind-argnum dep-argnum))
    ((eql constraint-type :inter-arg-format)
     (inter-arg-format-pred ind-argnum dep-argnum))
    ((eql constraint-type :inter-arg-different)
     #$interArgDifferent)))

(defun inter-arg-inverse-pred (constraint-type ind-arg dep-arg)
  "[Cyc] Return the inter-arg inverse constraint predicate for the given constraint-type."
  (cond
    ((eql constraint-type :inter-arg-isa)
     (inter-arg-isa-inverse ind-arg dep-arg))
    ((eql constraint-type :inter-arg-not-isa)
     ;; [Clyc] was stripped (7194)
     (inter-arg-not-isa-inverse ind-arg dep-arg))
    ((eql constraint-type :inter-arg-genl)
     ;; [Clyc] was stripped (7191)
     (inter-arg-genl-inverse ind-arg dep-arg))
    ((eql constraint-type :inter-arg-format)
     ;; missing-larkc 6878 likely calls inter-arg-format-inverse
     (missing-larkc 6878))
    ((eql constraint-type :inter-arg-different)
     nil)))

;; commented declareFunction, but body present in Java
(defun note-at-violations (at-violations)
  "[Cyc] Note each AT violation via at-utilities:note-at-violation."
  (dolist (at-violation at-violations)
    (note-at-violation at-violation))
  nil)

;;; Setup section

(toplevel
  (note-globally-cached-function 'arg-collections))

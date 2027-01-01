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

;; Functions in declareFunction order:

(defun removal-genlpreds-lookup-pos-cost (asent &optional sense)
  (declare (ignore sense))
  (if (fully-bound-p asent)
      *typical-hl-module-check-cost*
      (num-best-genlpreds-gaf-lookup-index asent :pos)))

(defun removal-genlpreds-lookup-pos-iterator (asent)
  (removal-genlpreds-lookup-iterator asent :pos))

;; (defun removal-genlpreds-lookup-neg-completeness (asent) ...) -- active declareFunction, no body
;; (defun removal-genlpreds-lookup-neg-cost (asent &optional sense) ...) -- active declareFunction, no body
;; (defun removal-genlpreds-lookup-neg-iterator (asent) ...) -- active declareFunction, no body

(defun removal-genlpreds-lookup-iterator (asent sense)
  (let* ((result nil)
         (lookup-index (best-genlpreds-gaf-lookup-index asent sense))
         (index-type (lookup-index-get-type lookup-index)))
    (let* ((*inference-literal* asent)
           (*relevant-pred-function* (determine-inference-genl-or-spec-pred-relevance sense))
           (*inference-sense* sense))
      (case index-type
        (:predicate-extent
         (let ((predicate
                 ;; Likely extracts the predicate from the lookup index for predicate-extent type
                 (missing-larkc 12760))
               (pred-var nil))
           (when (do-gaf-arg-index-key-validator predicate 0 pred-var)
             (let ((iterator-var (new-gaf-arg-final-index-spec-iterator predicate 0 pred-var))
                   (done-var nil)
                   (token-var nil))
               (until done-var
                 (let* ((final-index-spec (iteration-next-without-values-macro-helper iterator-var token-var))
                        (valid (not (eq token-var final-index-spec))))
                   (when valid
                     (let ((final-index-iterator nil))
                       (unwind-protect
                            (progn
                              (setf final-index-iterator
                                    (new-final-index-iterator final-index-spec :gaf (sense-truth sense) nil))
                              (let ((done-var-1 nil)
                                    (token-var-2 nil))
                                (until done-var-1
                                  (let* ((assertion (iteration-next-without-values-macro-helper final-index-iterator token-var-2))
                                         (valid-3 (not (eq token-var-2 assertion))))
                                    (when valid-3
                                      (let ((bindings-assertion (removal-genlpreds-gaf-iterator-internal assertion)))
                                        (when bindings-assertion
                                          (push bindings-assertion result))))
                                    (setf done-var-1 (not valid-3))))))
                         (when final-index-iterator
                           (destroy-final-index-iterator final-index-iterator)))))
                   (setf done-var (not valid))))))))
        (:gaf-arg
         (multiple-value-bind (v-term argnum predicate) (lookup-index-gaf-arg-values lookup-index)
           (declare (ignore predicate))
           (let ((pred-var nil))
             (when (do-gaf-arg-index-key-validator v-term argnum pred-var)
               (let ((iterator-var (new-gaf-arg-final-index-spec-iterator v-term argnum pred-var))
                     (done-var nil)
                     (token-var nil))
                 (until done-var
                   (let* ((final-index-spec (iteration-next-without-values-macro-helper iterator-var token-var))
                          (valid (not (eq token-var final-index-spec))))
                     (when valid
                       (let ((final-index-iterator nil))
                         (unwind-protect
                              (progn
                                (setf final-index-iterator
                                      (new-final-index-iterator final-index-spec :gaf (sense-truth sense) nil))
                                (let ((done-var-5 nil)
                                      (token-var-6 nil))
                                  (until done-var-5
                                    (let* ((assertion (iteration-next-without-values-macro-helper final-index-iterator token-var-6))
                                           (valid-7 (not (eq token-var-6 assertion))))
                                      (when valid-7
                                        (let ((bindings-assertion (removal-genlpreds-gaf-iterator-internal assertion)))
                                          (when bindings-assertion
                                            (push bindings-assertion result))))
                                      (setf done-var-5 (not valid-7))))))
                           (when final-index-iterator
                             (destroy-final-index-iterator final-index-iterator)))))
                     (setf done-var (not valid))))))))))
    (when result
      (new-list-iterator result)))))

;; Variable

(defglobal *unknown-el-variable* '?unknown)

(defun obfuscate-predicate (asent)
  (replace-formula-arg 0 *unknown-el-variable* asent))

(defun best-genlpreds-gaf-lookup-index (asent sense)
  (best-gaf-lookup-index (obfuscate-predicate asent) (sense-truth sense) '(:predicate-extent :gaf-arg)))

(defun num-best-genlpreds-gaf-lookup-index (asent sense)
  (num-best-genlpreds-or-inverse-gaf-lookup-index asent sense nil))

(defun num-best-genlpreds-or-inverse-gaf-lookup-index (asent sense inverse-mode?)
  (let* ((direction (if (eq sense :pos)
                        (get-sbhl-backward-search-direction)
                        (get-sbhl-forward-search-direction)))
         (pred (sentence-arg0 asent))
         (binary-predicate-mode? (binary-predicate? (sentence-arg0 asent)))
         (gaf-argnum (first (determine-term-argnums asent)))
         (v-term (sentence-arg asent gaf-argnum))
         (num 0)
         (module (get-sbhl-module #$genlPreds))
         (node-var pred)
         (deck-type :queue)
         (recur-deck (create-deck deck-type))
         (node-and-predicate-mode nil))
    (let ((*sbhl-space* (get-sbhl-marking-space)))
      (unwind-protect
           (progn
             (let* ((tv-var nil)
                    (*sbhl-tv* (if tv-var tv-var (get-sbhl-true-tv)))
                    (*relevant-sbhl-tv-function* (if tv-var
                                                     #'relevant-sbhl-tv-is-general-tv
                                                     *relevant-sbhl-tv-function*)))
               (when tv-var
                 (when (sbhl-object-type-checking-p)
                   (unless (sbhl-true-tv-p tv-var)
                     (case *sbhl-type-error-action*
                       (:error
                        (sbhl-error 1 "~A is not a ~A" tv-var 'sbhl-true-tv-p))
                       (:cerror
                        ;; Likely calls sbhl-cerror for continue-anyway error
                        (missing-larkc 2133))
                       (:warn
                        (warn "~A is not a ~A" tv-var 'sbhl-true-tv-p))
                       (otherwise
                        (warn "~A is not a valid *sbhl-type-error-action* value" *sbhl-type-error-action*)
                        (cerror "continue anyway" "~A is not a ~A" tv-var 'sbhl-true-tv-p))))))
               (let* ((*sbhl-search-module* module)
                      (*sbhl-search-module-type* (get-sbhl-module-type module))
                      (*sbhl-add-node-to-result-test* (get-sbhl-add-node-to-result-test module))
                      (*genl-inverse-mode-p* nil)
                      (*sbhl-module* module))
                 (if (or (suspend-sbhl-type-checking?)
                         (apply-sbhl-module-type-test pred (get-sbhl-module)))
                     (let* ((*sbhl-search-direction* direction)
                            (*sbhl-link-direction* (sbhl-search-direction-to-link-direction direction module))
                            (*genl-inverse-mode-p* nil))
                       (sbhl-mark-node-marked node-var)
                       (setf node-and-predicate-mode (list pred (genl-inverse-mode-p)))
                       (while node-and-predicate-mode
                         (let* ((node-var-15 (first node-and-predicate-mode))
                                (predicate-mode (second node-and-predicate-mode))
                                (spec-pred node-var-15))
                           (let ((*genl-inverse-mode-p* predicate-mode))
                             (let ((inverse? predicate-mode))
                               (unless (or (eq pred spec-pred)
                                           (not (eq inverse-mode? inverse?)))
                                 (if binary-predicate-mode?
                                     (incf num (num-gaf-arg-index v-term gaf-argnum spec-pred))
                                     (incf num (num-best-gaf-lookup-index
                                                (replace-formula-arg 0 spec-pred asent)
                                                (sense-truth sense)
                                                '(:predicate-extent :gaf-arg)))))
                               (dolist (module-var (get-sbhl-accessible-modules module))
                                 (let* ((*sbhl-module* module-var)
                                        (*genl-inverse-mode-p* (if (flip-genl-inverse-mode?)
                                                                   (not *genl-inverse-mode-p*)
                                                                   *genl-inverse-mode-p*)))
                                   (let ((node (naut-to-nart node-var-15)))
                                     (if (sbhl-node-object-p node)
                                         (let ((d-link (get-sbhl-graph-link node (get-sbhl-module))))
                                           (when d-link
                                             (let ((mt-links (get-sbhl-mt-links d-link (get-sbhl-link-direction) (get-sbhl-module))))
                                               (when mt-links
                                                 (do-hash-table (mt tv-links mt-links)
                                                   (when (relevant-mt? mt)
                                                     (let ((*sbhl-link-mt* mt))
                                                       (do-hash-table (tv link-nodes tv-links)
                                                         (when (relevant-sbhl-tv? tv)
                                                           (let ((*sbhl-link-tv* tv))
                                                             (let ((new-list (if (sbhl-randomize-lists-p)
                                                                                 ;; Likely randomizes the list for search diversity
                                                                                 (missing-larkc 9274)
                                                                                 link-nodes)))
                                                               (dolist (node-vars-link-node new-list)
                                                                 (unless (sbhl-search-path-termination-p node-vars-link-node)
                                                                   (sbhl-mark-node-marked node-vars-link-node)
                                                                   (deck-push (list node-vars-link-node (genl-inverse-mode-p)) recur-deck))))))))))))))
                                         (when (cnat-p node)
                                           (let ((new-list (if (sbhl-randomize-lists-p)
                                                               ;; Likely randomizes the list for search diversity
                                                               (missing-larkc 9275)
                                                               ;; Likely gets generating functions for the NART node
                                                               (missing-larkc 2603))))
                                             (dolist (generating-fn new-list)
                                               (let ((*sbhl-link-generator* generating-fn))
                                                 (let ((link-nodes (funcall generating-fn node)))
                                                   (let ((new-list-25 (if (sbhl-randomize-lists-p)
                                                                          ;; Likely randomizes the list for search diversity
                                                                          (missing-larkc 9276)
                                                                          link-nodes)))
                                                     (dolist (node-vars-link-node new-list-25)
                                                       (unless (sbhl-search-path-termination-p node-vars-link-node)
                                                         (sbhl-mark-node-marked node-vars-link-node)
                                                         (deck-push (list node-vars-link-node (genl-inverse-mode-p)) recur-deck)))))))))))))))
                         (setf node-and-predicate-mode (deck-pop recur-deck))))
                     (sbhl-warn 2 "Node ~a does not pass sbhl-type-test ~a~%" pred
                                (get-sbhl-type-test (get-sbhl-module)))))))
        (free-sbhl-marking-space *sbhl-space*)))
    num)))

(defun removal-genlpreds-gaf-iterator-internal (assertion)
  (when (direction-is-relevant assertion)
    (let* ((assertion-asent (gaf-formula assertion))
           (ass-pred (atomic-sentence-predicate assertion-asent))
           (inf-pred (atomic-sentence-predicate *inference-literal*)))
      (when (not (eq ass-pred inf-pred))
        (multiple-value-bind (v-bindings gaf-asent unify-justification)
            (gaf-asent-args-unify *inference-literal* assertion-asent)
          (declare (ignore gaf-asent unify-justification))
          (when v-bindings
            (list v-bindings assertion)))))))

(defun removal-genlpreds-lookup-supports (asent assertion sense)
  (let* ((ass-pred (atomic-sentence-predicate (gaf-formula assertion)))
         (inf-pred (atomic-sentence-predicate asent))
         (spec-pred (if (eq :pos sense) ass-pred inf-pred))
         (genl-pred (if (eq :pos sense) inf-pred ass-pred))
         (hl-support (make-genl-preds-support spec-pred genl-pred)))
    (multiple-value-bind (v-bindings gaf-asent unify-justification)
        (gaf-asent-args-unify asent (gaf-formula assertion) t t)
      (declare (ignore v-bindings gaf-asent))
      (append (list assertion hl-support) unify-justification))))

;; [Clyc] The bodies of the next two were stripped. RECONSTRUCTED from the
;; module's documentation: for a literal with no indexed argument, every true
;; assertion of a proper spec-pred of its predicate that unifies with it.
(defun removal-genlpreds-pred-index-pos-cost (asent &optional sense)
  (declare (ignore sense))
  (let ((pred (atomic-sentence-predicate asent)))
    (loop for spec in (inference-all-spec-predicates pred)
          unless (eq spec pred)
            sum (num-predicate-extent-index spec))))

(defun removal-genlpreds-pred-index-pos-iterator (asent)
  (let ((pred (atomic-sentence-predicate asent))
        (result nil))
    (dolist (spec (inference-all-spec-predicates pred))
      (unless (eq spec pred)
        (dolist (assertion (gather-predicate-extent-index spec))
          ;; [Clyc] 2026-12-29 (countforms test fwdcode3): by direction, as
          ;; the lookups with an indexed argument do. A :code or :backward
          ;; fact of a spec predicate triggered a new forward rule.
          (when (direction-is-relevant assertion)
            (let ((v-bindings (gaf-asent-args-unify asent (gaf-formula assertion))))
              (when v-bindings
                (push (list v-bindings assertion) result)))))))
    (nreverse result)))
;; (defun removal-genlpreds-pred-index-neg-completeness (asent) ...) -- active declareFunction, no body
;; (defun removal-genlpreds-pred-index-neg-cost (asent &optional sense) ...) -- active declareFunction, no body
;; (defun removal-genlpreds-pred-index-neg-iterator (asent) ...) -- active declareFunction, no body
;; (defun removal-genlpreds-pred-index-iterator (asent sense) ...) -- active declareFunction, no body

(defun removal-genlinverse-lookup-pos-cost (asent &optional sense)
  (declare (ignore sense))
  (if (fully-bound-p asent)
      *typical-hl-module-check-cost*
      (num-best-genlinverse-gaf-lookup-index asent :pos)))

(defun removal-genlinverse-lookup-pos-iterator (asent)
  (removal-genlinverse-lookup-iterator asent :pos))

;; (defun removal-genlinverse-lookup-neg-completeness (asent) ...) -- active declareFunction, no body
;; (defun removal-genlinverse-lookup-neg-cost (asent &optional sense) ...) -- active declareFunction, no body
;; (defun removal-genlinverse-lookup-neg-iterator (asent) ...) -- active declareFunction, no body

(defun removal-genlinverse-lookup-iterator (asent sense)
  (let* ((result nil)
         (lookup-index (best-genlinverse-gaf-lookup-index asent sense))
         (index-type (lookup-index-get-type lookup-index)))
    (let ((*relevant-pred-function* (determine-inference-genl-or-spec-inverse-relevance sense))
          (*inference-literal* asent)
          (*inference-sense* sense))
      (case index-type
        (:predicate-extent
         (let ((predicate
                 ;; Likely extracts the predicate from the lookup index for predicate-extent type
                 (missing-larkc 12761))
               (pred-var nil))
           (when (do-gaf-arg-index-key-validator predicate 0 pred-var)
             (let ((iterator-var (new-gaf-arg-final-index-spec-iterator predicate 0 pred-var))
                   (done-var nil)
                   (token-var nil))
               (until done-var
                 (let* ((final-index-spec (iteration-next-without-values-macro-helper iterator-var token-var))
                        (valid (not (eq token-var final-index-spec))))
                   (when valid
                     (let ((final-index-iterator nil))
                       (unwind-protect
                            (progn
                              (setf final-index-iterator
                                    (new-final-index-iterator final-index-spec :gaf (sense-truth sense) nil))
                              (let ((done-var-31 nil)
                                    (token-var-32 nil))
                                (until done-var-31
                                  (let* ((assertion (iteration-next-without-values-macro-helper final-index-iterator token-var-32))
                                         (valid-33 (not (eq token-var-32 assertion))))
                                    (when valid-33
                                      (let ((bindings-assertion
                                              ;; Likely processes an assertion for genl-inverse gaf iteration
                                              (removal-genlinverse-gaf-iterator-internal *inference-literal* assertion)))
                                        (when bindings-assertion
                                          (push bindings-assertion result))))
                                    (setf done-var-31 (not valid-33))))))
                         (when final-index-iterator
                           (destroy-final-index-iterator final-index-iterator)))))
                   (setf done-var (not valid))))))))
        (:gaf-arg
         (multiple-value-bind (v-term argnum predicate) (lookup-index-gaf-arg-values lookup-index)
           (declare (ignore predicate))
           (let ((pred-var nil))
             (when (do-gaf-arg-index-key-validator v-term argnum pred-var)
               (let ((iterator-var (new-gaf-arg-final-index-spec-iterator v-term argnum pred-var))
                     (done-var nil)
                     (token-var nil))
                 (until done-var
                   (let* ((final-index-spec (iteration-next-without-values-macro-helper iterator-var token-var))
                          (valid (not (eq token-var final-index-spec))))
                     (when valid
                       (let ((final-index-iterator nil))
                         (unwind-protect
                              (progn
                                (setf final-index-iterator
                                      (new-final-index-iterator final-index-spec :gaf (sense-truth sense) nil))
                                (let ((done-var-35 nil)
                                      (token-var-36 nil))
                                  (until done-var-35
                                    (let* ((assertion (iteration-next-without-values-macro-helper final-index-iterator token-var-36))
                                           (valid-37 (not (eq token-var-36 assertion))))
                                      (when valid-37
                                        (let ((bindings-assertion
                                                ;; Likely processes an assertion for genl-inverse gaf iteration
                                                (removal-genlinverse-gaf-iterator-internal *inference-literal* assertion)))
                                          (when bindings-assertion
                                            (push bindings-assertion result))))
                                      (setf done-var-35 (not valid-37))))))
                           (when final-index-iterator
                             (destroy-final-index-iterator final-index-iterator)))))
                     (setf done-var (not valid))))))))))
    (when result
      (new-list-iterator result)))))

(defun best-genlinverse-gaf-lookup-index (asent sense)
  (best-gaf-lookup-index (obfuscate-predicate (symmetric-asent asent))
                          (sense-truth sense)
                          '(:predicate-extent :gaf-arg)))

(defun num-best-genlinverse-gaf-lookup-index (asent sense)
  (num-best-genlpreds-or-inverse-gaf-lookup-index asent sense t))

;; [Clyc] The bodies of the next four were stripped. RECONSTRUCTED from the
;; #$genlPreds versions above: an assertion of a spec-inverse answers the
;; literal with its two arguments exchanged.
(defun removal-genlinverse-gaf-iterator-internal (asent assertion)
  (when (direction-is-relevant assertion)
    (let* ((assertion-asent (gaf-formula assertion))
           (ass-pred (atomic-sentence-predicate assertion-asent))
           (inf-pred (atomic-sentence-predicate asent)))
      (when (and (not (eq ass-pred inf-pred))
                 (= 2 (length (atomic-sentence-args assertion-asent))))
        (let ((v-bindings (gaf-asent-args-unify asent (symmetric-asent assertion-asent))))
          (when v-bindings
            (list v-bindings assertion)))))))

(defun removal-genlinverse-lookup-supports (asent assertion sense)
  (let* ((ass-pred (atomic-sentence-predicate (gaf-formula assertion)))
         (inf-pred (atomic-sentence-predicate asent))
         (spec-pred (if (eq :pos sense) ass-pred inf-pred))
         (genl-pred (if (eq :pos sense) inf-pred ass-pred))
         (hl-support (make-genl-inverse-support spec-pred genl-pred)))
    (multiple-value-bind (v-bindings gaf-asent unify-justification)
        (gaf-asent-args-unify asent (symmetric-asent (gaf-formula assertion)) t t)
      (declare (ignore v-bindings gaf-asent))
      (append (list assertion hl-support) unify-justification))))

(defun removal-genlinverse-pred-index-pos-cost (asent &optional sense)
  (declare (ignore sense))
  (let ((pred (atomic-sentence-predicate asent)))
    (loop for spec in (inference-all-spec-inverses pred)
          unless (eq spec pred)
            sum (num-predicate-extent-index spec))))

(defun removal-genlinverse-pred-index-pos-iterator (asent)
  (let ((pred (atomic-sentence-predicate asent))
        (result nil))
    (dolist (spec (inference-all-spec-inverses pred))
      (unless (eq spec pred)
        (dolist (assertion (gather-predicate-extent-index spec))
          (let ((assertion-asent (gaf-formula assertion)))
            (when (and (direction-is-relevant assertion) ; [Clyc] 2026-12-29, as above
                       (= 2 (length (atomic-sentence-args assertion-asent))))
              (let ((v-bindings (gaf-asent-args-unify asent (symmetric-asent assertion-asent))))
                (when v-bindings
                  (push (list v-bindings assertion) result))))))))
    (nreverse result)))
;; (defun removal-genlinverse-pred-index-neg-completeness (asent) ...) -- active declareFunction, no body
;; (defun removal-genlinverse-pred-index-neg-cost (asent &optional sense) ...) -- active declareFunction, no body
;; (defun removal-genlinverse-pred-index-neg-iterator (asent) ...) -- active declareFunction, no body
;; (defun removal-genlinverse-pred-index-iterator (asent sense) ...) -- active declareFunction, no body
;; [Clyc] The bodies of the eight negation functions were stripped. NEW, from
;; the meaning of the two predicates: (#$negationPreds Q P) says that Q of two
;; things rules out P of them, and (#$negationInverse Q P) that Q of them
;; rules out P of them the other way round. So (#$not (P a b)) holds when
;; some Q is asserted of a and b (or of b and a), where Q is, or is a spec-pred
;; of, a predicate with such a link to P or to a genl-pred of P.

(defun negation-lookup-predicates (pred meta-pred)
  "The predicates whose assertion rules out PRED by META-PRED, which is
#$negationPreds or #$negationInverse."
  (let ((result nil)
        (*mt* #$EverythingPSC)
        (*relevant-mt-function* #'relevant-mt-is-everything))
    (dolist (linked (negation-links-through-genls pred meta-pred))
      (dolist (spec (adjoin linked (ignore-errors (all-spec-predicates linked))))
        (pushnew spec result)))
    result))

;; [Clyc] NEW. A link of a genl-inverse counts the other way round: with
;; (#$genlInverse #$rewriteOf #$qaConflateCompletely) and (#$negationInverse
;; #$qaConflateCompletely #$qaConflateCompletely) the server's support for
;; (#$not (#$rewriteOf A A)), where (#$rewriteOf A A) is asserted, is
;; (#$negationInverse #$rewriteOf #$rewriteOf) (answers test sampneg).
(defun negation-links-through-genls (pred meta-pred)
  "The predicates linked by META-PRED to PRED or a genl-pred of it, and those
linked by the other of #$negationPreds and #$negationInverse to a
genl-inverse of PRED. Call with every microtheory in view."
  (let ((result nil)
        (other (if (eq meta-pred #$negationPreds) #$negationInverse #$negationPreds)))
    (flet ((note (genl link-pred)
             (dolist (linked (append (ignore-errors (pred-values genl link-pred 1 2))
                                     (ignore-errors (pred-values genl link-pred 2 1))))
               (when (fort-p linked)
                 (pushnew linked result)))))
      (dolist (genl (adjoin pred (ignore-errors (all-genl-predicates pred))))
        (note genl meta-pred))
      (dolist (genl (ignore-errors (all-genl-inverses pred)))
        (note genl other)))
    result))

(defun inference-some-negation-pred-or-inverse? (pred)
  (and (fort-p pred)
       (or (negation-lookup-predicates pred #$negationPreds)
           (negation-lookup-predicates pred #$negationInverse))
       t))

(defun negation-linked-predicates (pred meta-pred)
  "The predicates linked by META-PRED to PRED or to a genl-pred of PRED."
  (let ((result nil)
        (*mt* #$EverythingPSC)
        (*relevant-mt-function* #'relevant-mt-is-everything))
    (setf result (negation-links-through-genls pred meta-pred))
    result))

(defun negation-lookup-results (asent meta-pred)
  "A list of (BINDINGS SUPPORTS), one for each way a predicate that rules
ASENT out is known to hold of its arguments. Each such predicate is asked as a
query of its own, so what follows from its spec-preds and inverses counts as
well as what is asserted."
  (let* ((inverse? (eq meta-pred #$negationInverse))
         (args (atomic-sentence-args (if inverse? (symmetric-asent asent) asent)))
         (results nil))
    (when (or (not inverse?) (= 2 (length args)))
      (dolist (pred (negation-linked-predicates (atomic-sentence-predicate asent) meta-pred))
        (dolist (result (ignore-errors (removal-ask (cons pred args) *mt*)))
          (destructuring-bind (v-bindings supports) result
            ;; [Clyc] What a module computes does not count here, only what
            ;; is looked up: with (#$negationPreds #$equals
            ;; #$instancesOfDisjointCollections) the server does not deny
            ;; (#$rewriteOf A B) of two things of disjoint collections until
            ;; a transformation step is allowed (answers test sampneg).
            ;; [Clyc] 2027-01-01 (random scenarios mz14, mz27, mz29): nor
            ;; what holds by reflexivity. With R reflexive and
            ;; (#$negationPreds R P) the server gives nothing for
            ;; (#$not (P A ?Y)); Clyc answered A.
            (unless (some (lambda (support)
                            (and (hl-support-p support)
                                 ;; [Clyc] 2027-01-01 (random support
                                 ;; scenarios wz1): nor what holds by
                                 ;; transitivity; with R transitive,
                                 ;; (R B C), (R C A) and (#$negationInverse
                                 ;; P R) the server does not give B for
                                 ;; (#$not (P A ?Y)).
                                 (member (hl-support-module support) '(:opaque :reflexive :transitivity))))
                          supports)
            (push (list v-bindings
                        (append supports
                                ;; [Clyc] 2027-01-01: the module of the
                                ;; support is :NEGATIONPREDS on the server;
                                ;; :OPAQUE was written
                                (list (make-hl-support
                                       :negationpreds
                                       (list meta-pred pred (atomic-sentence-predicate asent))))))
                  results))))))
    (nreverse results)))

(defun removal-negationpreds-lookup-completeness (asent)
  (declare (ignore asent))
  :incomplete)

(defun removal-negationpreds-lookup-cost (asent &optional sense)
  (declare (ignore asent sense))
  *typical-hl-module-check-cost*)

(defun removal-negationpreds-lookup-iterator (asent)
  (negation-lookup-results asent #$negationPreds))

(defun removal-negationpreds-lookup-supports (asent supports)
  "The second item of a result is the list of supports already."
  (declare (ignore asent))
  supports)

(defun removal-negationinverse-lookup-iterator (asent)
  (negation-lookup-results asent #$negationInverse))

(defun removal-negationinverse-lookup-supports (asent supports)
  (declare (ignore asent))
  supports)

;; Setup / toplevel forms

(toplevel
  (declare-defglobal '*unknown-el-variable*))

(toplevel
  (inference-removal-module :removal-genlpreds-lookup-pos
    (list :sense :pos
          :arity nil
          :required-pattern '(:and ((:test non-hl-predicate-p) . :anything)
                                   (:test asent-has-indexed-term-arg-p)
                                   ((:test inference-some-spec-pred-or-inverse?) . :anything))
          :cost 'removal-genlpreds-lookup-pos-cost
          :completeness :incomplete
          :input-extract-pattern '(:template (:bind asent) (:value asent))
          :output-generate-pattern '(:call removal-genlpreds-lookup-pos-iterator :input)
          :output-decode-pattern '(:template ((:bind bindings) (:bind assertion))
                                             ((:value bindings) (:value assertion)))
          :output-construct-pattern '(:call subst-bindings (:value bindings) (:value asent))
          :support-pattern '(:call removal-genlpreds-lookup-supports (:value asent) (:value assertion) :pos)
          :documentation "(<predicate> ... <indexed-term> ... )
using true assertions using spec-preds of <predicate>"
          :example "(#$geopoliticalSubdivision #$France #$CityOfParisFrance)")))

(toplevel
  (inference-removal-module :removal-genlpreds-lookup-neg
    (list :sense :neg
          :arity nil
          :required-pattern '(:and ((:test non-hl-predicate-p) . :anything)
                                   (:test asent-has-indexed-term-arg-p)
                                   ((:test inference-some-genl-pred-or-inverse?) . :anything))
          :cost 'removal-genlpreds-lookup-neg-cost
          :completeness-pattern '(:call removal-genlpreds-lookup-neg-completeness :input)
          :input-extract-pattern '(:template (:bind asent) (:value asent))
          :output-generate-pattern '(:call removal-genlpreds-lookup-neg-iterator :input)
          :output-decode-pattern '(:template ((:bind bindings) (:bind assertion))
                                             ((:value bindings) (:value assertion)))
          :output-construct-pattern '(:call subst-bindings (:value bindings) (:value asent))
          :support-pattern '(:call removal-genlpreds-lookup-supports (:value asent) (:value assertion) :neg)
          :documentation "(#$not (<predicate> ... <indexed-term> ... ))
using false assertions using genl-preds of <predicate>")))

(toplevel
  (inference-removal-module :removal-genlpreds-pred-index-pos
    (list :sense :pos
          :arity nil
          :required-pattern '(:and ((:test non-hl-predicate-p) . :anything)
                                   (:not (:test asent-has-indexed-term-arg-p))
                                   ((:test inference-some-spec-pred-or-inverse?) . :anything))
          :cost 'removal-genlpreds-pred-index-pos-cost
          :completeness :incomplete
          :input-extract-pattern '(:template (:bind asent) (:value asent))
          :output-generate-pattern '(:call removal-genlpreds-pred-index-pos-iterator :input)
          :output-decode-pattern '(:template ((:bind bindings) (:bind assertion))
                                             ((:value bindings) (:value assertion)))
          :output-construct-pattern '(:call subst-bindings (:value bindings) (:value asent))
          :support-pattern '(:call removal-genlpreds-lookup-supports (:value asent) (:value assertion) :pos)
          :documentation "(<predicate> <non-indexed-term> ... <non-indexed-term>)
using true assertions using spec-preds of <predicate>"
          :example "(#$spatiallyIntersects ?WHAT ?WHAT-ELSE)")))

(toplevel
  (inference-removal-module :removal-genlpreds-pred-index-neg
    (list :sense :neg
          :arity nil
          :required-pattern '(:and ((:test non-hl-predicate-p) . :anything)
                                   (:not (:test asent-has-indexed-term-arg-p))
                                   ((:test inference-some-genl-pred-or-inverse?) . :anything))
          :cost 'removal-genlpreds-pred-index-neg-cost
          :completeness-pattern '(:call removal-genlpreds-pred-index-neg-completeness :input)
          :input-extract-pattern '(:template (:bind asent) (:value asent))
          :output-generate-pattern '(:call removal-genlpreds-pred-index-neg-iterator :input)
          :output-decode-pattern '(:template ((:bind bindings) (:bind assertion))
                                             ((:value bindings) (:value assertion)))
          :output-construct-pattern '(:call subst-bindings (:value bindings) (:value asent))
          :support-pattern '(:call removal-genlpreds-lookup-supports (:value asent) (:value assertion) :neg)
          :documentation "(#$not (<predicate> <non-indexed-term> ... <non-indexed-term> ))
using false assertions using genl-preds of <predicate>"
          :example "(#$not (#$spatiallyIntersects ?WHAT ?WHAT-ELSE))")))

(toplevel
  (inference-removal-module :removal-genlinverse-lookup-pos
    (list :sense :pos
          :arity 2
          :required-pattern '(:and ((:test non-hl-predicate-p) :anything :anything)
                                   (:test asent-has-indexed-term-arg-p)
                                   ((:test inference-some-spec-pred-or-inverse?) . :anything))
          :cost 'removal-genlinverse-lookup-pos-cost
          :completeness :incomplete
          :input-extract-pattern '(:template (:bind asent) (:value asent))
          :output-generate-pattern '(:call removal-genlinverse-lookup-pos-iterator :input)
          :output-decode-pattern '(:template ((:bind bindings) (:bind assertion))
                                             ((:value bindings) (:value assertion)))
          :output-construct-pattern '(:call subst-bindings (:value bindings) (:value asent))
          :support-pattern '(:call removal-genlinverse-lookup-supports (:value asent) (:value assertion) :pos)
          :documentation "(<predicate> <indexed-term> <whatever>) and
(<predicate> <whatever> <indexed-term>)
using true assertions using spec-inverses of <predicate>")))

(toplevel
  (inference-removal-module :removal-genlinverse-lookup-neg
    (list :sense :neg
          :arity 2
          :required-pattern '(:and ((:test non-hl-predicate-p) :anything :anything)
                                   (:test asent-has-indexed-term-arg-p)
                                   ((:test inference-some-genl-pred-or-inverse?) . :anything))
          :cost 'removal-genlinverse-lookup-neg-cost
          :completeness-pattern '(:call removal-genlinverse-lookup-neg-completeness :input)
          :input-extract-pattern '(:template (:bind asent) (:value asent))
          :output-generate-pattern '(:call removal-genlinverse-lookup-neg-iterator :input)
          :output-decode-pattern '(:template ((:bind bindings) (:bind assertion))
                                             ((:value bindings) (:value assertion)))
          :output-construct-pattern '(:call subst-bindings (:value bindings) (:value asent))
          :support-pattern '(:call removal-genlinverse-lookup-supports (:value asent) (:value assertion) :neg)
          :documentation "(#$not (<predicate> <indexed-term> <whatever>)) and
(#$not (<predicate> <whatever> <indexed-term>))
using false assertions using genl-inverses of <predicate>")))

(toplevel
  (inference-removal-module :removal-genlinverse-pred-index-pos
    (list :sense :pos
          :arity 2
          :required-pattern '(:and ((:test non-hl-predicate-p) :anything :anything)
                                   (:not (:test asent-has-indexed-term-arg-p))
                                   ((:test inference-some-spec-pred-or-inverse?) . :anything))
          :cost 'removal-genlinverse-pred-index-pos-cost
          :completeness :incomplete
          :input-extract-pattern '(:template (:bind asent) (:value asent))
          :output-generate-pattern '(:call removal-genlinverse-pred-index-pos-iterator :input)
          :output-decode-pattern '(:template ((:bind bindings) (:bind assertion))
                                             ((:value bindings) (:value assertion)))
          :output-construct-pattern '(:call subst-bindings (:value bindings) (:value asent))
          :support-pattern '(:call removal-genlinverse-lookup-supports (:value asent) (:value assertion) :pos)
          :documentation "(<predicate> <non-indexed-term> <non-indexed-term> )
using true assertions using spec-inverses of <predicate>")))

(toplevel
  (inference-removal-module :removal-genlinverse-pred-index-neg
    (list :sense :neg
          :arity 2
          :required-pattern '(:and ((:test non-hl-predicate-p) :anything :anything)
                                   (:not (:test asent-has-indexed-term-arg-p))
                                   ((:test inference-some-genl-pred-or-inverse?) . :anything))
          :cost 'removal-genlinverse-pred-index-neg-cost
          :completeness-pattern '(:call removal-genlinverse-pred-index-neg-completeness :input)
          :input-extract-pattern '(:template (:bind asent) (:value asent))
          :output-generate-pattern '(:call removal-genlinverse-pred-index-neg-iterator :input)
          :output-decode-pattern '(:template ((:bind bindings) (:bind assertion))
                                             ((:value bindings) (:value assertion)))
          :output-construct-pattern '(:call subst-bindings (:value bindings) (:value asent))
          :support-pattern '(:call removal-genlinverse-lookup-supports (:value asent) (:value assertion) :neg)
          :documentation "(#$not (<predicate> <non-indexed-term> <non-indexed-term> ))
using false assertions using genl-inverses of <predicate>")))

(toplevel
  (inference-removal-module :removal-negationpreds-lookup
    (list :sense :neg
          :arity nil
          :required-pattern '(:and ((:test non-hl-predicate-p) . :anything)
                                   (:test asent-has-indexed-term-arg-p)
                                   ((:test inference-some-negation-pred-or-inverse?) . :anything))
          :cost 'removal-negationpreds-lookup-cost
          :completeness-pattern '(:call removal-negationpreds-lookup-completeness :input)
          :input-extract-pattern '(:template (:bind asent) (:value asent))
          :output-generate-pattern '(:call removal-negationpreds-lookup-iterator :input)
          :output-decode-pattern '(:template ((:bind bindings) (:bind assertion))
                                             ((:value bindings) (:value assertion)))
          :output-construct-pattern '(:call subst-bindings (:value bindings) (:value asent))
          :support-pattern '(:call removal-negationpreds-lookup-supports (:value asent) (:value assertion))
          :documentation "(#$not (<predicate> ... <indexed-term> ... ))
using true assertions using negation-preds of <predicate>")))

(toplevel
  (inference-removal-module :removal-negationinverse-lookup
    (list :sense :neg
          :arity nil
          :required-pattern '(:and ((:test non-hl-predicate-p) . :anything)
                                   (:test asent-has-indexed-term-arg-p)
                                   ((:test inference-some-negation-pred-or-inverse?) . :anything))
          :cost 'removal-negationpreds-lookup-cost
          :completeness-pattern '(:call removal-negationpreds-lookup-completeness :input)
          :input-extract-pattern '(:template (:bind asent) (:value asent))
          :output-generate-pattern '(:call removal-negationinverse-lookup-iterator :input)
          :output-decode-pattern '(:template ((:bind bindings) (:bind assertion))
                                             ((:value bindings) (:value assertion)))
          :output-construct-pattern '(:call subst-bindings (:value bindings) (:value asent))
          :support-pattern '(:call removal-negationinverse-lookup-supports (:value asent) (:value assertion))
          :documentation "(#$not (<predicate> ... <indexed-term> ... ))
    using true assertions using negation-inverses of <predicate>")))

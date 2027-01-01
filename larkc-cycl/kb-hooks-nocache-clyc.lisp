;;; -*- Mode: LISP; Package: CLYC -*-
;;;
;;; [Clyc] NEW (2027-01-01). Hooks the KB names (#$afterAdding,
;;; #$afterRemoving) whose whole work in Cyc is to keep a cache or a table
;;; of the engine in step with the KB, where Clyc keeps no such thing:
;;;
;;;   - the caches of #$transitiveViaArg, #$relationAllInstance,
;;;     #$relationInstanceAll, #$uniquelyIdentifiedInType, the TVA keys, the
;;;     exception, negation-predicate, temporal-relation, skolem and
;;;     merged-constant tables: Clyc reads the assertions when they are asked
;;;     for and clears its own caches on every change of the KB;
;;;   - the tables of the lexicon and of English generation by template:
;;;     Clyc's paraphrase reads the KB each time and has no such tables.
;;;
;;; So each of these has nothing left to do, and does nothing: what leaving
;;; it undefined did (an undefined hook is passed over), with the name
;;; defined for a client that asks for it. The step tests hookfam to
;;; hookfam5 compare, with the server, the answers after assertions that
;;; fire these hooks. Every one takes the argument and the assertion of a
;;; hook and gives NIL for everything; none reads a file, runs Lisp from the
;;; KB or reaches outside. Should Clyc get one of these caches, its hook is
;;; to be written in earnest and taken out of this list.

(in-package :clyc)

(defmacro clyc-define-nocache-hooks (&rest names)
  `(progn
     ,@(mapcar (lambda (name)
                 `(progn
                    (defun ,name (argument assertion)
                      "[Clyc] A hook with nothing to keep up in Clyc (kb-hooks-nocache-clyc.lisp): NIL."
                      (declare (ignore argument assertion))
                      nil)
                    (setf (get ',name :clyc-nocache-hook) t)
                    (register-api-predefined-function ',name)))
               names)))

(clyc-define-nocache-hooks
  ;; caches of the engine
  add-transitive-via-arg remove-transitive-via-arg
  add-transitive-via-arg-inverse remove-transitive-via-arg-inverse
  add-tva-cache-key remove-tva-cache-key
  add-relation-all-instance remove-relation-all-instance
  add-relation-instance-all remove-relation-instance-all
  add-uniquelyidentifiedintype remove-uniquelyidentifiedintype
  add-merged-constant-guid remove-merged-constant-guid
  add-sublidentifier remove-sublidentifier
  add-temporal-relation remove-temporal-relation
  cyc-except-added mdw-after-adding negation-predicate-after-adding skolem-after-removing
  cyc-add-known-antecedent-rule cyc-remove-known-antecedent-rule
  ;; an application the port does not include (scheduled queries)
  add-scheduled-query
  ;; tables of the lexicon and of generation
  add-pragmatic-assertion remove-pragmatic-assertion
  add-sub-word-indexed-assertion remove-sub-word-indexed-assertion
  remove-generation-assertion remove-lexicon-predicate remove-semantic-assertion
  add-gen-template remove-gen-template
  add-gen-template-expansion remove-gen-template-expansion
  add-gen-template-query-sentence remove-gen-template-query-sentence)

;;; The same for the hooks that api-hollow-clyc.lisp already holds as
;;; functions that give NIL for everything, or that were not defined at all:
;;; the rest of the lexicon's and the generation's table hooks, those of the
;;; reformulator (not ported), of the concept filters (an application the
;;; port does not include), and the remaining cache hooks of the engine
;;; (notes/kb-editing.md, "Every function the KB names, counted": Clyc's
;;; global caches are cleared on any change of the store). Each is marked
;;; :CLYC-NOCACHE-HOOK, and docs/kb-hooks.md counts a hook so marked as
;;; defined; one that had no definition gets the do-nothing one here.

(defmacro clyc-mark-nocache-hooks (&rest names)
  `(dolist (name ',names)
     (unless (fboundp name)
       (setf (symbol-function name)
             (lambda (argument assertion)
               (declare (ignore argument assertion))
               nil))
       (register-api-predefined-function name))
     (setf (get name :clyc-nocache-hook) t)))

(clyc-mark-nocache-hooks
  ;; tables of the lexicon and of generation
  add-affix-semantics remove-affix-semantics add-affix-string remove-affix-string
  add-basic-speech-part-pred remove-basic-speech-part-pred
  add-derivational-affix-base-pos remove-derivational-affix-base-pos
  add-determiner-agreement add-generation-assertion
  add-index-sub-words-for-arg remove-index-sub-words-for-arg
  add-lexicon-predicate add-regular-suffix remove-regular-suffix
  add-semantic-assertion add-speech-part-preds remove-speech-part-preds
  add-tiny-icon remove-tiny-icon add-to-contraction-ht remove-from-contraction-ht
  ;; the reformulator and the concept filters
  cyc-add-reformulation-assertion cyc-remove-reformulation-assertion
  nodes-for-concept-filter-after-adding
  ;; caches of the engine
  add-ist after-wff-constraint-satisfied clear-unit-multiplication-factor-caches
  clear-wff-constraint-dependent-caches cyc-add-element-of
  decache-some-equality-assertions-somewhere hl-prototypical-instance-after-removing
  pgia-after-adding-pgia remove-dependent-term)

;;; Evaluation functions (#$evaluationDefn) that give no value on the server
;;; for anything asked: (#$evaluate ?X (#$TermURIFn #$Dog)),
;;; (#$StateForCityFn #$CityOfAustinTX), (#$TransformRelationTuplesFn ...),
;;; (#$TimeIntervalOfSpecStringFn "[2008-08-15, 2010-02-27]") have no answer
;;; in #$BaseKB or #$EverythingPSC, and called through its API each of these
;;; throws :UNEVALUATABLE for what it was given. They do the same here, which
;;; is what an evaluation function with no definition does in a query: no
;;; value. None computes anything from its arguments.

(defmacro clyc-define-unevaluatable (&rest names)
  `(progn
     ,@(mapcar (lambda (name)
                 `(progn
                    (defun ,name (&rest arguments)
                      "[Clyc] No value, as on the OpenCyc 4.0 server (kb-hooks-nocache-clyc.lisp)."
                      (declare (ignore arguments))
                      (throw :unevaluatable t))
                    (register-api-predefined-function ',name)))
               names)))

(clyc-define-unevaluatable
  cyc-term-uri-fn state-or-province-for-city-defn cyc-time-interval-of-spec-string
  cyc-equals-quad-3d cyc-point-matches-quad-3d cyc-arbitrary-path-4d-ordering cyc-unique-ws)

;; [Clyc] The evaluation functions of the lexicon (2027-01-01). OpenCyc's
;; lexicon is empty, and its server gives no value for any argument tried
;; (NIL, strings, constants, sentences); GENERATE-GKE-GLOSS-WRT-MT ends there
;; in an error about a function its image lacks, which is no value either.
(clyc-define-unevaluatable
  cyc-strings-of-word-sequence cyc-substitute-nlte basic-datum-paraphrase-defn
  sem-trans-template-defn text-topic-structure generate-gke-gloss-wrt-mt)

(defun cyc-word-strings (word part-of-speech)
  "[Cyc] The strings of WORD as PART-OF-SPEECH. With OpenCyc's empty lexicon
the server gives the empty set for every pair (NIL, constants)."
  (declare (ignore word part-of-speech))
  #$TheEmptySet)
(register-api-predefined-function 'cyc-word-strings)

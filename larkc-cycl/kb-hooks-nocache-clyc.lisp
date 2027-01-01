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

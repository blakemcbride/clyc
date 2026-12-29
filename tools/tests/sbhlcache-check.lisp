(in-package :clyc)
;; sbhlcache-check.lisp: the SBHL caches (sbhl/sbhl-cache.lisp: which forts are
;; instances or specs of the cached collections, which predicates are specs of
;; the cached predicates) against the graph search they stand for. After each
;; step of a run of asserts, unasserts and a kill, every question
;; (isa? TERM NODE), (genl? TERM NODE), (genl-predicate? TERM NODE) and
;; (quoted-isa? TERM NODE) on the new
;; terms and all cached nodes is asked with the caches and with them
;; suspended, and looked up in the cache itself, in three microtheories.
;; Before that, the loaded caches against a recomputation, on a sample. Prints a line per step and (:TOTAL
;; questions differences).
(setf *print-pretty* nil)
;; an error in a hook (#$afterAdding, #$afterRemoving) is shown, not swallowed
(setf *debug-after-addings?* t)
(defparameter *total* 0) (defparameter *bad* 0)
;; First the caches as loaded: for every 37th constant the cached relations,
;; over all microtheories and by microtheory, are found again from the graph
;; and compared with what the dump holds (the server's own computation).
(defun sa-loaded (pred node)
  (let ((all (sort (mapcar #'princ-to-string (cached-all-mts-relations-for-node pred node)) #'string<))
        (per nil))
    (maphash (lambda (cached store) (let ((mts (and (hash-table-p store) (gethash node store)))) (when mts (push (cons (princ-to-string cached) (sort (mapcar #'princ-to-string mts) #'string<)) per))))
             (get-sbhl-cache-for-pred pred))
    (list all (sort per #'string< :key #'car))))
(defun sa-fresh (pred node)
  (let ((*suspend-sbhl-cache-use?* t))
    (let ((cached (sbhl-predicate-relation-to-which-cached-nodes pred node pred)))
      (list (sort (mapcar #'princ-to-string cached) #'string<)
            (sort (loop for c in cached for mts = (sbhl-max-floor-mts-of-predicate-paths (get-sbhl-module pred) node c)
                        when mts collect (cons (princ-to-string c) (sort (mapcar #'princ-to-string mts) #'string<)))
                  #'string< :key #'car)))))
(dolist (pred (list #$isa #$genls #$genlPreds #$genlInverse #$quotedIsa))
  (let ((n 0) (bad-all 0) (bad-per 0) (shown 0) (nonempty 0))
    (loop for id from 0 below 188111 by 37
          for node = (find-constant-by-internal-id id)
          do (when (and node (valid-constant? node))
               (let ((l (sa-loaded pred node)) (f (handler-case (sa-fresh pred node) (error (e) (list :error (princ-to-string e))))))
                 (incf n)
                 (when (first l) (incf nonempty))
                 (unless (equal (first l) (first f)) (incf bad-all))
                 (unless (equal (second l) (second f)) (incf bad-per))
                 (when (and (not (equal l f)) (< shown 3)) (incf shown) (print (list :differs pred node :loaded l :fresh f))))))
    (incf *total* n) (incf *bad* (+ bad-all bad-per))
    (print (list :sample pred n :nonempty nonempty :all-mts-differ bad-all :per-mt-differ bad-per))))

(defparameter *m* (cyc-create-new-ephemeral "ClycScM"))
(defparameter *m2* (cyc-create-new-ephemeral "ClycScM2"))
(defparameter *terms* (loop for i from 1 to 6 collect (cyc-create-new-ephemeral (format nil "ClycScT~d" i))))
(defun sc-ask (fn a b mt) (handler-case (if (funcall fn a b mt) t nil) (error () :error)))
(defun sc-step (tag)
  (let ((n 0) (bad 0) (yes 0))
    (dolist (mt (list #$BaseKB *m2* #$EverythingPSC))
      (dolist (term (list* *m* *m2* *terms*))
        (when (valid-constant? term)
          (loop for (fn pred nodes) in (list (list #'isa? #$isa *cached-isas*) (list #'genl? #$genls *cached-genls*) (list #'genl-predicate? #$genlPreds *cached-genl-predicates*) (list #'quoted-isa? #$quotedIsa *cached-quoted-isas*))
                do (dolist (node nodes)
                     (let ((with (sc-ask fn term node mt))
                           (without (let ((*suspend-sbhl-cache-use?* t)) (sc-ask fn term node mt)))
                           ;; the cache itself, not through the function that may fall back
                           (raw (handler-case (if (sbhl-cached-predicate-relation-p pred term node mt) t nil) (error () :error))))
                       (incf n)
                       (when (eq without t) (incf yes))
                       (unless (and (eq with without) (eq raw without))
                         (incf bad)
                         (when (<= bad 4) (print (list :differs tag term node mt :function with :cache raw :search without))))))))))
    (incf *total* n) (incf *bad* bad)
    (print (list :step tag n :true yes :differ bad))))
(defun sc-do (tag fn sentence mt) (unless (funcall fn sentence mt) (print (list :refused tag sentence))) (sc-step tag))
(destructuring-bind (a b c d e f) *terms*
  (sc-step :start)
  (sc-do :mt #'cyc-assert (list #$isa *m* #$Microtheory) #$UniversalVocabularyMt)
  (sc-do :genlmt #'cyc-assert (list #$genlMt *m* #$BaseKB) #$UniversalVocabularyMt)
  (sc-do :mt2 #'cyc-assert (list #$isa *m2* #$Microtheory) #$UniversalVocabularyMt)
  (sc-do :genlmt2 #'cyc-assert (list #$genlMt *m2* *m*) #$UniversalVocabularyMt)
  ;; a spec of the cached #$Microtheory, a spec of that, and an instance
  (sc-do :col #'cyc-assert (list #$isa a #$Collection) #$UniversalVocabularyMt)
  (sc-do :col-genls #'cyc-assert (list #$genls a #$Microtheory) *m*)
  (sc-do :col2 #'cyc-assert (list #$isa b #$Collection) #$UniversalVocabularyMt)
  (sc-do :col2-genls #'cyc-assert (list #$genls b a) *m2*)
  (sc-do :inst #'cyc-assert (list #$isa c b) *m2*)
  ;; the same fact in two microtheories, taken away one at a time
  (sc-do :inst-broad #'cyc-assert (list #$isa d #$BroadMicrotheory) *m*)
  (sc-do :inst-broad2 #'cyc-assert (list #$isa d #$BroadMicrotheory) *m2*)
  (sc-do :pred #'cyc-assert (list #$isa e #$BinaryPredicate) #$UniversalVocabularyMt)
  (sc-do :pred-reflexive #'cyc-assert (list #$isa e #$ReflexiveBinaryPredicate) *m*)
  (sc-do :pred-genl #'cyc-assert (list #$genlPreds e #$conceptuallyRelated) *m*)
  (sc-do :pred2 #'cyc-assert (list #$isa f #$BinaryPredicate) #$UniversalVocabularyMt)
  (sc-do :pred2-genl #'cyc-assert (list #$genlPreds f e) *m2*)
  ;; the fifth cache of the OpenCyc 4.0 dump, of quoted instances
  (sc-do :quoted #'cyc-assert (list #$quotedIsa d #$IndeterminateTerm) #$UniversalVocabularyMt)
  (sc-do :quoted-col #'cyc-assert (list #$quotedIsa d b) #$BaseKB)
  (sc-do :quoted-genls #'cyc-assert (list #$genls b #$LogicalFieldIndexical) *m*)
  (sc-do :un-quoted-genls #'cyc-unassert (list #$genls b #$LogicalFieldIndexical) *m*)
  (sc-do :un-quoted #'cyc-unassert (list #$quotedIsa d #$IndeterminateTerm) #$UniversalVocabularyMt)
  (sc-do :un-inst-broad #'cyc-unassert (list #$isa d #$BroadMicrotheory) *m*)
  (sc-do :un-inst-broad2 #'cyc-unassert (list #$isa d #$BroadMicrotheory) *m2*)
  (sc-do :un-col-genls #'cyc-unassert (list #$genls a #$Microtheory) *m*)
  (sc-do :re-col-genls #'cyc-assert (list #$genls a #$ProblemSolvingCntxt) *m*)
  (sc-do :un-pred-genl #'cyc-unassert (list #$genlPreds e #$conceptuallyRelated) *m*)
  (sc-do :re-pred-genl #'cyc-assert (list #$genlPreds e #$conceptuallyRelated) #$BaseKB)
  (sc-do :un-pred-reflexive #'cyc-unassert (list #$isa e #$ReflexiveBinaryPredicate) *m*)
  (sc-do :un-col2-genls #'cyc-unassert (list #$genls b a) *m2*)
  (sc-do :re-col2-genls #'cyc-assert (list #$genls b a) *m*)
  (cyc-kill a) (sc-step :kill-col)
  (sc-do :un-mt2 #'cyc-unassert (list #$genlMt *m2* *m*) #$UniversalVocabularyMt)
  (cyc-kill e) (sc-step :kill-pred))
(print (list :total *total* *bad*))
(dolist (x (list* *m* *m2* *terms*)) (when (valid-constant? x) (cyc-kill x)))

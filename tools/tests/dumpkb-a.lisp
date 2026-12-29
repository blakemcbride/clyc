(in-package :clyc)
;; dumpkb-a.lisp: first half of dumpkb-test.sh. Changes the KB (new terms, a
;; forward rule and its conclusions, a new string and a function term, kills
;; and an unassert, so that ids have holes), reports, writes a dump to the
;; directory named by the variable DUMPKB_DIR and the text export beside it.
(setf *print-pretty* nil)
(defparameter *dir* (sb-ext:posix-getenv "DUMPKB_DIR"))
(defparameter *m* (cyc-create-new-ephemeral "ClycDkM"))
(cyc-assert (list #$isa *m* #$Microtheory) #$UniversalVocabularyMt) (cyc-assert (list #$genlMt *m* #$BaseKB) #$UniversalVocabularyMt)
(defparameter *c* (loop for i from 1 to 6 collect (cyc-create-new-ephemeral (format nil "ClycDkC~d" i))))
(defparameter *p* (cyc-create-new-ephemeral "clycDkP")) (defparameter *q* (cyc-create-new-ephemeral "clycDkQ"))
(dolist (p (list *p* *q*)) (cyc-assert (list #$isa p #$BinaryPredicate) #$UniversalVocabularyMt) (cyc-assert (list #$arg1Isa p #$Thing) #$UniversalVocabularyMt) (cyc-assert (list #$arg2Isa p #$Thing) #$UniversalVocabularyMt))
(dolist (c *c*) (cyc-assert (list #$isa c #$Individual) *m*))
(cyc-assert (list #$implies (list *p* '?X '?Y) (list *q* '?Y '?X)) *m* '(:direction :forward))
(cyc-assert (list *p* (first *c*) (second *c*)) *m*)
(cyc-assert (list *p* (third *c*) (fourth *c*)) *m*)
(cyc-assert (list #$comment (fifth *c*) "a string that is new to the KB, 7731") *m*)
(cyc-assert (list *p* (fifth *c*) '(#$YearFn 2031)) *m*)
(cyc-kill (sixth *c*)) (cyc-kill (cyc-create-new-ephemeral "ClycDkGone"))
(cyc-unassert (list *p* (third *c*) (fourth *c*)) *m*)
;; More kinds of thing, for the caches a dump carries (dumpserver-test.sh asks
;; the OpenCyc server about them): a function and its term, a collection used
;; as an argument type, a backward rule, a spec predicate, a symmetric and a
;; transitive predicate, disjoint collections.
(flet ((new (name &rest facts) (let ((c (cyc-create-new-ephemeral name))) (dolist (f facts c) (cyc-assert (subst c :it f) #$UniversalVocabularyMt)))))
  (let* ((col (new "ClycDkCol" '(#$isa :it #$Collection) '(#$genls :it #$Individual)))
         (col2 (new "ClycDkCol2" '(#$isa :it #$Collection) '(#$genls :it #$Individual)))
         (fn (new "ClycDkFn" '(#$isa :it #$UnaryFunction) '(#$isa :it #$ReifiableFunction) '(#$arg1Isa :it #$Thing) '(#$resultIsa :it #$Individual)))
         (r (new "clycDkR" '(#$isa :it #$BinaryPredicate) (list #$arg1Isa :it col) '(#$arg2Isa :it #$Thing)))
         (s (new "clycDkS" '(#$isa :it #$BinaryPredicate) '(#$arg1Isa :it #$Thing) '(#$arg2Isa :it #$Thing) (list #$genlPreds :it *p*)))
         (tt (new "clycDkT" '(#$isa :it #$SymmetricBinaryPredicate) '(#$arg1Isa :it #$Thing) '(#$arg2Isa :it #$Thing)))
         (u (new "clycDkU" '(#$isa :it #$TransitiveBinaryPredicate) '(#$arg1Isa :it #$Thing) '(#$arg2Isa :it #$Thing))))
    (cyc-assert (list #$disjointWith col col2) #$UniversalVocabularyMt)
    (cyc-assert (list #$isa (third *c*) col) *m*)
    (cyc-assert (list #$isa (fourth *c*) col2) *m*)
    (cyc-assert (list #$implies (list r '?X '?Y) (list *p* '?X '?Y)) *m* '(:direction :backward))
    (cyc-assert (list r (third *c*) (fourth *c*)) *m*)
    (cyc-assert (list s (fourth *c*) (first *c*)) *m*)
    (cyc-assert (list tt (first *c*) (third *c*)) *m*)
    (cyc-assert (list u (first *c*) (second *c*)) *m*) (cyc-assert (list u (second *c*) (third *c*)) *m*)
    (cyc-assert (list *p* (second *c*) (list fn (second *c*))) *m*)
    ;; things kept in the caches that the OpenCyc 4.0 dump has beyond the
    ;; LarKC lists: a quoted instance of a cached collection, #$arg1Genl
    (let ((g (new "clycDkG" '(#$isa :it #$BinaryPredicate) (list #$arg1Genl :it col) '(#$arg2Isa :it #$Thing)))
          (col3 (new "ClycDkCol3" '(#$isa :it #$Collection) (list #$genls :it col))))
      (cyc-assert (list #$quotedIsa (first *c*) #$IndeterminateTerm) *m*)
      (cyc-assert (list g col3 (first *c*)) *m*))))
(load (merge-pathnames "dumpkb-report.lisp" *load-truename*))
(dk-report :state)
(print (list :dump (let ((r (dump-kb (format nil "~a/dump/" *dir*)))) (list (getf r :constants) (getf r :assertions) (getf r :deductions)))))
(print (list :export (export-kb-text (format nil "~a/before.lisp" *dir*))))

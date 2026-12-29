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
(load (merge-pathnames "dumpkb-report.lisp" *load-truename*))
(dk-report :state)
(print (list :dump (let ((r (dump-kb (format nil "~a/dump/" *dir*)))) (list (getf r :constants) (getf r :assertions) (getf r :deductions)))))
(print (list :export (export-kb-text (format nil "~a/before.lisp" *dir*))))

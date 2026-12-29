(in-package :clyc)
;; dumpkb-b.lisp: second half of dumpkb-test.sh, run on the KB loaded from the
;; dump that dumpkb-a.lisp wrote. The same report, the text export again, then
;; changes on the loaded KB (truth maintenance over a deduction that came from
;; the dump, a new term) and a second dump, written from a KB that was itself
;; loaded from a dump of Clyc's.
(setf *print-pretty* nil)
(defparameter *dir* (sb-ext:posix-getenv "DUMPKB_DIR"))
(load (merge-pathnames "dumpkb-report.lisp" *load-truename*))
(dk-report :state)
(print (list :export (export-kb-text (format nil "~a/after.lisp" *dir*))))
(cyc-unassert (list (find-constant "clycDkP") (find-constant "ClycDkC1") (find-constant "ClycDkC2")) (find-constant "ClycDkM"))
(dk-report :after-unassert)
(let ((n (cyc-create-new-ephemeral "ClycDkNew")))
  (cyc-assert (list #$isa n #$Individual) (find-constant "ClycDkM"))
  (print (list :new (new-cyc-query (list #$isa n #$Individual) (find-constant "ClycDkM")))))
(dk-report :final)
(print (list :dump2 (let ((r (dump-kb (format nil "~a/dump2/" *dir*)))) (list (getf r :constants) (getf r :assertions) (getf r :deductions)))))

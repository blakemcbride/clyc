(in-package :clyc)
;; dumpkb-c.lisp: third part of dumpkb-test.sh, on the KB loaded from the second dump.
(setf *print-pretty* nil)
(load (merge-pathnames "dumpkb-report.lisp" *load-truename*))
(dk-report :final)
(print (list :new (new-cyc-query (list #$isa (find-constant "ClycDkNew") #$Individual) (find-constant "ClycDkM"))))

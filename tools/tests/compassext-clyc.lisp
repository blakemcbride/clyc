(in-package :clyc)
;; compassext-clyc.lisp: south, west, southeast and southwest read as the converses of north, east,
;; northwest and northeast (kb-extensions/qualitative.lisp). Run by compassext-test.sh with the group
;; :qualitative on and again with the extensions off. On the server (the same steps, 2026-12-28) the
;; lines are (:Q1 NIL (NIL) (((?X . B))) NIL) (:Q2 NIL (NIL) NIL (NIL) NIL) and
;; (:Q3 NIL (((?X . A) (?Y . B))) NIL NIL (NIL)): nothing crosses from south to north.
(setf *print-pretty* nil *print-circle* nil)
(defmacro csetq* (v x) `(defparameter ,v ,x))
(csetq* *m* (cyc-create-new-ephemeral "ClycCxM"))
(csetq* *a* (cyc-create-new-ephemeral "ClycCxA"))
(csetq* *b* (cyc-create-new-ephemeral "ClycCxB"))
(csetq* *c* (cyc-create-new-ephemeral "ClycCxC"))
(csetq* *d* (cyc-create-new-ephemeral "ClycCxD"))
(print (list :setup (cyc-assert (list #$isa *m* #$Microtheory) #$UniversalVocabularyMt) (cyc-assert (list #$genlMt *m* #$BaseKB) #$UniversalVocabularyMt) (cyc-assert (list #$isa *a* #$GeographicalRegion) *m*) (cyc-assert (list #$isa *b* #$GeographicalRegion) *m*) (cyc-assert (list #$isa *c* #$GeographicalRegion) *m*) (cyc-assert (list #$isa *d* #$GeographicalRegion) *m*)))
(print (list :facts (cyc-assert (list #$southOf *a* *b*) *m*) (cyc-assert (list #$westOf *a* *c*) *m*) (cyc-assert (list #$southeastOf *a* *d*) *m*) (cyc-assert (list #$northOf *c* *d*) *m*) (cyc-assert (list #$southwestOf *b* *d*) *m*)))
(print (list :q1 (new-cyc-query (list #$northOf *b* *a*) *m*) (new-cyc-query (list #$southOf *a* *b*) *m*) (new-cyc-query (list #$southOf *a* (quote ?X)) *m*) (new-cyc-query (list #$northOf (quote ?X) *a*) *m*)))
(print (list :q2 (new-cyc-query (list #$eastOf *c* *a*) *m*) (new-cyc-query (list #$westOf *a* *c*) *m*) (new-cyc-query (list #$northwestOf *d* *a*) *m*) (new-cyc-query (list #$southeastOf *a* *d*) *m*) (new-cyc-query (list #$northeastOf *d* *b*) *m*)))
(print (list :q3 (new-cyc-query (list #$southOf *d* *c*) *m*) (new-cyc-query (list #$southOf (quote ?X) (quote ?Y)) *m*) (new-cyc-query (list #$fartherNorthThan *b* *a*) *m*) (new-cyc-query (list #$not (list #$northOf *a* *b*)) *m*) (new-cyc-query (list #$not (list #$southOf *b* *a*)) *m*)))

(print (list :kill (cyc-kill *m*) (cyc-kill *a*) (cyc-kill *b*) (cyc-kill *c*) (cyc-kill *d*)))

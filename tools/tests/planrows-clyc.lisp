(in-package :clyc)
;; planrows-clyc.lisp: the questions of the table "Where Clyc stands today" in the plan of the
;; extensions (Enhancements.md), each of which had no answer before phases 1 to 3. Run by
;; planrows-test.sh with the groups units, event-dates and qualitative on: every value must be T.
(setf *print-pretty* nil *print-circle* nil)
(defparameter *m* (cyc-create-new-ephemeral "ClycPlM"))
(cyc-assert (list #$isa *m* #$Microtheory) #$UniversalVocabularyMt) (cyc-assert (list #$genlMt *m* #$BaseKB) #$UniversalVocabularyMt)
(defparameter *evs* (loop for i from 1 to 5 collect (let ((c (cyc-create-new-ephemeral (format nil "ClycPlE~d" i)))) (cyc-assert (list #$isa c #$Event) *m*) c)))
(defparameter *places* (loop for i from 1 to 3 collect (let ((c (cyc-create-new-ephemeral (format nil "ClycPlP~d" i)))) (cyc-assert (list #$isa c #$GeographicalRegion) *m*) c)))
(defparameter *dated* (loop for i from 1 to 3 collect (let ((c (cyc-create-new-ephemeral (format nil "ClycPlF~d" i)))) (cyc-assert (list #$isa c #$Event) *m*) c)))
(destructuring-bind (e1 e2 e3 e4 e5) *evs*
  (destructuring-bind (p1 p2 p3) *places*
    (destructuring-bind (f1 f2 f3) *dated*
      (flet ((yes (sentence) (and (new-cyc-query sentence *m* '(:max-transformation-depth 0)) t))
             (value (expression) (cdr (first (first (new-cyc-query (list #$evaluate '?X expression) *m*))))))
        (format t "~&(:ROW \"2 kg against 500 g\" ~s)~%" (yes '(#$greaterThan (#$Kilogram 2) (#$Gram 500))))
        (format t "~&(:ROW \"2 kg against 500 mg\" ~s)~%" (yes '(#$greaterThan (#$Kilogram 2) ((#$Milli #$Gram) 500))))
        (format t "~&(:ROW \"2 km against 500 m\" ~s)~%" (yes '(#$greaterThan ((#$Kilo #$Meter) 2) (#$Meter 500))))
        (format t "~&(:ROW \"1 hour + 30 minutes\" ~s)~%" (equal (value '(#$PlusFn (#$HoursDuration 1) (#$MinutesDuration 30))) '(#$HoursDuration 1.5d0)))
        (format t "~&(:ROW \"2 kg + 500 g\" ~s)~%" (equal (value '(#$PlusFn (#$Kilogram 2) (#$Gram 500))) '(#$Kilogram 2.5d0)))
        (cyc-assert (list #$dateOfEvent f1 '(#$YearFn 1999)) *m*) (cyc-assert (list #$dateOfEvent f2 '(#$YearFn 2005)) *m*)
        (format t "~&(:ROW \"dated 1999 and dated 2005, so the second is after the first\" ~s)~%" (yes (list #$startsAfterEndingOf f2 f1)))
        (cyc-assert (list #$startsDuring e2 e3) *m*) (cyc-assert (list #$temporallySubsumes e5 e3) *m*)
        (format t "~&(:ROW \"E2 starts during E3, E3 inside E5, so E2 starts during E5\" ~s)~%" (yes (list #$startsDuring e2 e5)))
        (cyc-assert (list #$cotemporal e4 e3) *m*) (cyc-assert (list #$startsAfterEndingOf e3 e1) *m*)
        (format t "~&(:ROW \"E4 at the same time as E3, E3 starts after E1, so E4 does too\" ~s)~%" (yes (list #$startsAfterEndingOf e4 e1)))
        (cyc-assert (list #$northOf p1 p2) *m*) (cyc-assert (list #$eastOf p2 p3) *m*)
        (format t "~&(:ROW \"P1 north of P2, so P2 south of P1\" ~s)~%" (yes (list #$southOf p2 p1)))
        (format t "~&(:ROW \"P1 north of P2, P2 east of P3, so P1 northeast of P3\" ~s)~%" (yes (list #$northeastOf p1 p3)))
        (format t "~&(:ROW \"and nothing is said of what is not known: E5 against E1\" ~s)~%" (not (or (yes (list #$startsAfterEndingOf e5 e1)) (yes (list #$not (list #$startsAfterEndingOf e5 e1))))))
        f3))))
(dolist (c (append (list *m*) *evs* *places* *dated*)) (cyc-kill c))

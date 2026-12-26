;;; assert-sweep.lisp: generic and ill-typed sentences are asserted and, when
;;; accepted, removed again, for about 250 predicates spread over the KB, in
;;; a microtheory made for the run. A sentence may be refused; what is
;;; reported is an assert or unassert that signals an error. Prints ASSERT
;;; totals and an ERR line for each kind of error.
(in-package :clyc)
(setf *print-pretty* nil)
(defvar *errs* (make-hash-table :test #'equal))
(defun note-error (e what)
  (let* ((s (remove #\Newline (princ-to-string e))) (msg (subseq s 0 (min 130 (length s)))))
    (push what (gethash msg *errs*))))
(let* ((mt (cyc-create-new-ephemeral "AssertSweepMt"))
       (tried 0) (accepted 0) (removed 0) (a0 nil) (preds nil)
       (fillers (list #$Dog #$isa #$BaseKB 5 -2.5 "abc" '(#$TheList 1 2) '(#$TheSet #$Dog) '(#$isa #$Dog #$Collection)
                      '(#$YearFn 2002) '(#$Meter 3) '(#$JuvenileFn #$Dog) #$PlanetMars #$Collection)))
  (cyc-assert `(#$isa ,mt #$Microtheory) #$UniversalVocabularyMt)
  (cyc-assert `(#$genlMt ,mt #$BaseKB) #$UniversalVocabularyMt)
  (setf a0 (assertion-count))
  (let ((seen (make-hash-table)))
    (loop for id from 7 below (assertion-count) by 97
          for a = (find-assertion-by-id id)
          when (and a (valid-assertion? a) (gaf-assertion? a))
            do (let ((p (gaf-arg a 0)))
                 ;; not #$rewriteOf: with a filler such as #$Collection as
                 ;; its source every fact about that term is carried over,
                 ;; which runs for many minutes and is no check of anything
                 ;; (and the time limit below does not interrupt it)
                 (when (and (constant-p p) (not (eq p #$rewriteOf))
                            (not (gethash p seen)) (< (hash-table-count seen) 250))
                   (setf (gethash p seen) t) (push p preds)))))
  (dolist (p preds)
    (let ((arity (or (ignore-errors (arity p)) 2)))
      (when (and (integerp arity) (<= 1 arity 5))
        (let ((sentences (append
                          (loop for f in fillers collect (cons p (make-list arity :initial-element f)))
                          (when (> arity 1)
                            (loop for f in fillers
                                  collect (cons p (cons #$Dog (make-list (1- arity) :initial-element f)))
                                  collect (cons p (append (make-list (1- arity) :initial-element f) (list #$PlanetMars)))))
                          (list (list #$not (cons p (make-list arity :initial-element #$Dog)))
                                (cons p (make-list (1+ arity) :initial-element #$Dog))
                                (list p)
                                `(#$implies (#$isa ?X #$Dog) ,(cons p (make-list arity :initial-element '?X)))))))
          (dolist (s sentences)
            (incf tried)
            (let* ((count0 (assertion-count))
                   ;; one assert may take 60 s: (#$rewriteOf #$Dog #$Collection)
                   ;; carries every fact about #$Collection over and ran for
                   ;; many minutes, which held up a whole regression
                   (ok (handler-case (sb-ext:with-timeout 60 (cyc-assert s mt))
                         (sb-ext:timeout () (format t "~&SLOW ~s~%" s) nil)
                         (error (e) (note-error e (list :assert s)) nil)))
                   (grew (- (assertion-count) count0)))
              (when ok
                (incf accepted)
                (let ((before (assertion-count)))
                  (if (handler-case (cyc-unassert s mt) (error (e) (note-error e (list :unassert s)) nil))
                      (incf removed)
                      (format t "~&STUCK ~s~%" s))
                  ;; an unassert must not take more than the assert added
                  (when (< (assertion-count) (- before grew))
                    (format t "~&LOST ~a by ~s~%" (- before grew (assertion-count)) s))))))))))
  (handler-case (cyc-kill mt) (error (e) (note-error e (list :kill mt))))
  (loop for id from a0 below (id-index-next-id *assertion-from-id*)
        for a = (find-assertion-by-id id)
        when (and a (valid-assertion? a))
          do (format t "~&LEFT ~s in ~s~%" (ignore-errors (assertion-el-formula a)) (assertion-mt a)))
  (format t "~&ASSERT preds ~a tried ~a accepted ~a removed ~a errkinds ~a left-behind ~a~%"
          (length preds) tried accepted removed (hash-table-count *errs*) (- (assertion-count) a0)))
(let ((*print-length* 8))
  (maphash (lambda (msg qs) (format t "~&ERR ~a | ~a | ~s~%" (length qs) msg (subseq qs 0 (min 3 (length qs))))) *errs*))

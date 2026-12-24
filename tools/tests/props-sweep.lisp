;;; props-sweep.lisp: six questions are asked with each query property set to
;;; each of about twenty values, sensible and not, with inference errors
;;; signalled. Reports the errors by message. (:browsable? and :block? are
;;; left out: a browsable inference is not supported and keeps its store.)
(in-package :clyc)
(defvar *errs* (make-hash-table :test #'equal))
(defvar *asked* 0)
(defun try-query (sentence props)
  (incf *asked*)
  (let ((*inference-debug?* t))
    (handler-case (new-cyc-query sentence #$EverythingPSC (append props '(:max-time 5)))
      (error (e)
        (let* ((s (remove #\Newline (princ-to-string e))) (msg (subseq s 0 (min 130 (length s)))))
          (push (list props sentence) (gethash msg *errs*)))))))
(let ((queries '((#$isa ?X #$Planet)
                 (#$isa #$PlanetMars #$Planet)
                 (#$and (#$isa ?X #$Planet) (#$genls ?Y #$Planet))
                 (#$and (#$arg2Genl ?W ?X) (#$requiredArg1Pred ?X #$subSituations))
                 (#$or (#$isa ?X #$GasGiant) (#$isa ?X #$DwarfPlanet))
                 (#$thereExists ?Y (#$and (#$isa ?X #$Planet) (#$comment ?X ?Y)))))
      (props '(:allow-abnormality-checking? :allowed-modules :allowed-rules
               :allow-evaluatable-predicate-transformation? :allow-hl-predicate-transformation?
               :allow-indeterminate-results? :allow-unbound-predicate-transformation?
               :answer-language :cache-inference-results? :conditional-sentence? :continuable?
               :disjunction-free-el-vars-policy :events :forbidden-rules :forget-extra-results?
               :forward-max-time :halt-conditions :inference-mode :maintain-term-working-set?
               :max-number :max-proof-depth :max-step :max-time :max-transformation-depth :metrics
               :non-explanatory-sentence :probably-approximately-done :problem-store
               :result-uniqueness :return :transitive-closure-mode :productivity-limit
               :removal-backtracking-productivity-limit :new-terms-allowed? :intermediate-step-validation-level
               :negation-by-failure? :completeness-minimization-allowed? :direction :equality-reasoning-method
               :equality-reasoning-domain :max-problem-count :transformation-allowed? :add-restriction-layer-of-indirection?
               :evaluate-subl-allowed? :rewrite-allowed? :abduction-allowed? :bogus-property))
      (values (list t nil 0 1 2 5 1000 -1 2.5 :positive-infinity :all :none :hl :el :bindings :supports
                    :bindings-and-supports :shallow :extended :minimal :proof :bindings-and-hypothetical-bindings
                    "abc" '(1 2) '(:template ?X) '(:answer-count :total-time) #$Dog)))
  (dolist (q queries)
    (dolist (p props)
      (dolist (v values)
        ;; an inference cannot be asked to wait for nothing
        (unless (and (eq p :max-time) (not (realp v)))
          (try-query q (list p v)))))))
(format t "~&ASKED ~a ERRKINDS ~a~%" *asked* (hash-table-count *errs*))
(let ((*print-right-margin* 100000) (*print-length* 8))
  (maphash (lambda (msg qs)
             (format t "~&ERR ~a | ~a | props ~s | ~s~%" (length qs) msg
                     (remove-duplicates (mapcar (lambda (x) (first (first x))) qs))
                     (subseq qs 0 (min 2 (length qs)))))
           *errs*))

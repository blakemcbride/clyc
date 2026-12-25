(in-package :clyc)
;;; cyclops-clyc.lisp: Cycorp's CycLOPs benchmark (system-benchmarks.lisp) as a
;;; self-check. It makes two microtheories, 25 collections, four predicates
;;; and 63 terms, asserts a tree of parent links, asks each term's parent
;;; (through #$genlMt), ancestors (transitivity and #$genlPreds) and siblings
;;; (by a backward rule, then by the same rule made forward), and kills all it
;;; made. A question with no answer is an error. Prints one line:
;;; CYCLOPS OK, or CYCLOPS ERROR and the message. The speed is not checked.
;;; Run with tools/run-forms.sh. The 4.0 server has no BENCHMARK-CYCLOPS.
(let* ((before (assertion-count))
       (result (handler-case (benchmark-cyclops 6 *null-output*)
                 (error (e) (remove #\Newline (princ-to-string e)))))
       ;; what stays behind: the prototypical instances Clyc makes for the
       ;; collections used (ThePrototypicalCollection and so on), on first use
       (left (- (assertion-count) before)))
  (format t "~&CYCLOPS ~:[ERROR ~a~;OK~*~] left-behind ~:[some~;few~]~%"
          (realp result) result (< left 60)))

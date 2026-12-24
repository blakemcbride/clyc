;;; refind.lisp: a check that needs no server and changes nothing. Every 97th
;;; assertion of the KB, about 19,500 of them, is looked up by its own formula
;;; in its own microtheory, and must be found. Run with tools/tests/refind.sh.
;;; Prints one REFIND line of totals, an ERR line for each kind of error, the
;;; predicates with the most misses, and a MISS line for a sample of them.
(in-package :clyc)
(setf *print-pretty* nil)
(defun short (e) (let ((s (remove #\Newline (princ-to-string e)))) (subseq s 0 (min 150 (length s)))))
(let ((n 0) (gafs 0) (rules 0) (ok 0) (miss-gaf 0) (miss-rule 0) (errors (make-hash-table :test #'equal)) (samples nil) (by-pred (make-hash-table)))
  (loop for id from 3 below (assertion-count) by 97
        for a = (find-assertion-by-id id)
        when (and a (valid-assertion? a))
          do (incf n)
             (let ((gaf? (gaf-assertion? a)))
               (if gaf? (incf gafs) (incf rules))
               (handler-case
                   (let* ((formula (assertion-el-formula a))
                          (found (and formula (find-kb-assertions formula (assertion-mt a)))))
                     (cond ((member a found) (incf ok))
                           (t (if gaf? (incf miss-gaf) (incf miss-rule))
                              (when gaf? (incf (gethash (gaf-arg a 0) by-pred 0)))
                              (when (and (< (length samples) 80) (not (and gaf? (eq (gaf-arg a 0) #$termOfUnit)))
                                         (< (count (and gaf? (gaf-arg a 0)) samples :key #'fifth) 9))
                                (push (list (if gaf? :gaf :rule) (length found) formula (assertion-mt a) (and gaf? (gaf-arg a 0))) samples)))))
                 (error (e) (incf (gethash (short e) errors 0))
                   (when (< (length samples) 60) (push (list :error (short e) (ignore-errors (assertion-el-formula a))) samples))))))
  (format t "~%REFIND tried ~d (gafs ~d rules ~d) found ~d missed-gafs ~d missed-rules ~d errors ~d~%" n gafs rules ok miss-gaf miss-rule
          (let ((c 0)) (maphash (lambda (k v) (declare (ignore k)) (incf c v)) errors) c))
  (maphash (lambda (k v) (format t "~%ERR ~d ~a" v k)) errors)
  (let (l) (maphash (lambda (k v) (push (cons v k) l)) by-pred) (format t "~%BYPRED ~s~%" (subseq (sort l #'> :key #'car) 0 (min 15 (length l)))))
  (dolist (m (reverse samples)) (format t "~%MISS ~s" m)))

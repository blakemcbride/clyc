;;; rulefind.lisp: a check that needs no server and changes nothing. Every
;;; stored assertion that is not a ground fact (the rules, and the facts with
;;; variables) is looked up by its own EL formula in its own microtheory, and
;;; must be found. refind.lisp takes every 97th assertion and so sees about a
;;; dozen rules; this one sees them all. Run with tools/tests/rulefind.sh.
(in-package :clyc)
(setf *print-pretty* nil)
(defun short (e) (let ((s (remove #\Newline (princ-to-string e)))) (subseq s 0 (min 150 (length s)))))
(let ((n 0) (ok 0) (miss 0) (errors (make-hash-table :test #'equal)) (samples nil))
  (loop for id from 0 below (assertion-count)
        for a = (find-assertion-by-id id)
        when (and a (valid-assertion? a) (not (gaf-assertion? a)))
          do (incf n)
             (handler-case
                 (let* ((formula (assertion-el-formula a))
                        (found (and formula (find-kb-assertions formula (assertion-mt a)))))
                   (cond ((member a found) (incf ok))
                         (t (incf miss)
                            (when (< (length samples) 300)
                              (push (list :rule id (length found) formula (assertion-mt a)) samples)))))
               (error (e) (incf (gethash (short e) errors 0))
                 (when (< (length samples) 300) (push (list :error id (short e) (ignore-errors (assertion-el-formula a))) samples)))))
  (format t "~%RULEFIND tried ~d found ~d missed ~d errors ~d~%" n ok miss
          (let ((c 0)) (maphash (lambda (k v) (declare (ignore k)) (incf c v)) errors) c))
  (maphash (lambda (k v) (format t "~%ERR ~d ~a" v k)) errors)
  (dolist (s (reverse samples)) (format t "~%MISS ~s" s))
  (terpri))

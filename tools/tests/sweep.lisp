;;; sweep.lisp: a check that needs no server. Up to six asserted facts are
;;; taken for each predicate; each is asked in its own microtheory with every
;;; argument open in turn, and the asserted value must be among the answers.
;;; Run with tools/tests/sweep.sh. Prints one SWEEP line of totals, an ERR line
;;; for each kind of error and a MISS line for each question that failed.
;;; Expected misses: collections so large that the cost limit stops the
;;; lookup ((#$isa ?X #$Person), as on the server), and assertions that
;;; themselves contain variables.
(in-package :clyc)
(setf *print-pretty* nil)
(defun short (e) (let ((s (remove #\Newline (princ-to-string e)))) (subseq s 0 (min 160 (length s)))))
(defun el-term (x) (nart-expand x))
(let ((by-pred (make-hash-table)) (n 0) (asked 0) (missed 0) (errors (make-hash-table :test #'equal)) (misses nil) (state (sb-ext:seed-random-state 7)))
  ;; up to 6 gafs for each predicate, spread over the assertion ids
  (loop for id from 0 below (assertion-count) by 37
        for a = (find-assertion-by-id id)
        when (and a (valid-assertion? a) (gaf-assertion? a) (eq :true (assertion-truth a)) (not (eq :code (assertion-direction a))))
          do (let ((p (gaf-arg a 0)))
               (when (and (fort-p p) (< (length (gethash p by-pred)) 6))
                 (push a (gethash p by-pred)))))
  (maphash (lambda (p as)
             (declare (ignore p))
             (dolist (a as)
               (incf n)
               (let* ((formula (el-term (gaf-formula a))) (mt (assertion-mt a)))
                 (when (and (listp formula) (<= 2 (length formula) 6) (not (tree-find-if #'assertion-p formula)))
                   (loop for i from 1 below (length formula)
                         do (let* ((var '?SWEEP) (q (substitute-if var (constantly t) formula :start i :end (1+ i))) (want (nth i formula)))
                              (incf asked)
                              (handler-case
                                  (let* ((*inference-debug?* t)
                                         (answers (new-cyc-query q mt '(:max-time 20))))
                                    (unless (member want answers :key (lambda (b) (el-term (cdr (first b)))) :test #'equal)
                                      (incf missed)
                                      (when (< (length misses) 400) (push (list q mt (length answers)) misses))))
                                (error (e) (incf (gethash (short e) errors 0))
                                  (when (< (length misses) 400) (push (list :error q mt) misses))))))))))
           by-pred)
  (ignore-errors (random 1 state))
  (format t "~%SWEEP preds ~d gafs ~d asked ~d missed ~d errors ~d~%" (hash-table-count by-pred) n asked missed (let ((c 0)) (maphash (lambda (k v) (declare (ignore k)) (incf c v)) errors) c))
  (maphash (lambda (k v) (format t "~%ERR ~d ~a" v k)) errors)
  (dolist (m (reverse misses)) (format t "~%MISS ~s" m)))

;;; joins-sweep.lisp: a check of conjunctions that needs no server. Pairs of
;;; stored facts that share a term, (P a c) and (Q c b), are made into the
;;; question (and (P a ?X) (Q ?X b)), asked across all microtheories; c must
;;; be among the answers. About 155 questions, at most two for each pair of
;;; predicates. Run with tools/tests/joins-sweep.sh. Prints one JOINS line of
;;; totals, an ERR line for each kind of error and a MISS line for each
;;; question that failed. Three misses are expected: questions about
;;; #$negationPreds and #$negationInverse, which give only the most general
;;; predicates and never a predicate paired with itself, as on the server.
(in-package :clyc)
(setf *print-pretty* nil)
(defun short (e) (let ((s (remove #\Newline (princ-to-string e)))) (subseq s 0 (min 160 (length s)))))
(let ((asked 0) (ok 0) (missed 0) (errors (make-hash-table :test #'equal)) (misses nil) (pairs-seen (make-hash-table :test #'equal)))
  (loop for id from 23 below (assertion-count) by 211
        for a = (find-assertion-by-id id)
        when (and a (valid-assertion? a) (gaf-assertion? a) (eq :true (assertion-truth a)) (not (eq :code (assertion-direction a)))
                  (= 3 (length (gaf-formula a))))
          do (let* ((f1 (gaf-formula a)) (p (first f1)) (shared (third f1)))
               (when (and (constant-p p) (fort-p (second f1)) (fort-p shared) (not (eq p #$termOfUnit))
                          (< (num-index shared) 400))
                 ;; a second fact with the shared term first
                 (let ((b (find-if (lambda (b) (and (gaf-assertion? b) (eq :true (assertion-truth b)) (not (eq :code (assertion-direction b)))
                                                    (= 3 (length (gaf-formula b)))
                                                    (constant-p (first (gaf-formula b)))
                                                    (not (member (first (gaf-formula b)) (list #$termOfUnit p)))
                                                    (eq (second (gaf-formula b)) shared)
                                                    (atom (third (gaf-formula b)))
                                                    (not (and (stringp (third (gaf-formula b))) (> (length (third (gaf-formula b))) 80)))))
                                   (with-every-mt-relevant (gather-index shared t)))))
                   (when (and b (< (gethash (list p (first (gaf-formula b))) pairs-seen 0) 2))
                     (incf (gethash (list p (first (gaf-formula b))) pairs-seen 0))
                     (let* ((f2 (gaf-formula b))
                            (q (list #$and (list p (nart-expand (second f1)) '?X) (list (first f2) '?X (third f2)))))
                       (incf asked)
                       (handler-case
                           (let ((answers (let ((*inference-debug?* t)) (new-cyc-query q #$EverythingPSC '(:max-time 30)))))
                             (if (member (nart-expand shared) answers :key (lambda (bindings) (nart-expand (cdr (first bindings)))) :test #'equal)
                                 (incf ok)
                                 (progn (incf missed)
                                        (when (< (length misses) 80) (push (list (length answers) q) misses)))))
                         (error (e) (incf (gethash (short e) errors 0))
                           (when (< (length misses) 80) (push (list :error (short e) q) misses))))))))))
  (format t "~%JOINS asked ~d ok ~d missed ~d errors ~d~%" asked ok missed (let ((c 0)) (maphash (lambda (k v) (declare (ignore k)) (incf c v)) errors) c))
  (maphash (lambda (k v) (format t "~%ERR ~d ~a" v k)) errors)
  (dolist (m (reverse misses)) (format t "~%MISS ~s" m)))

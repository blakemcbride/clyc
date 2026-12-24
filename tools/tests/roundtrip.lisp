;;; roundtrip.lisp: a check of changing the KB that needs no server. Up to
;;; three asserted facts are taken for each predicate; each is removed and
;;; asserted again in its own microtheory, and every step is checked. Run
;;; with tools/tests/roundtrip.sh. Prints one ROUND line of totals, an ERR line
;;; for each kind of error and a FAIL line for each fact that did not come
;;; through. A FAIL whose four flags are all T differs only in the number of
;;; assertions afterwards: forward conclusions that are drawn again are not
;;; always the ones the KB had. A fact asserted in two microtheories shows
;;; :GONE NIL.
(in-package :clyc)
(setf *print-pretty* nil)
(defun short (e) (let ((s (remove #\Newline (princ-to-string e)))) (subseq s 0 (min 170 (length s)))))
(let ((by-pred (make-hash-table)) (n 0) (ok 0) (fails nil) (errors (make-hash-table :test #'equal)) (a0 (assertion-count)) (conclusions 0) (conclusions-back 0) (lost nil))
  (loop for id from 5 below (assertion-count) by 41
        for a = (find-assertion-by-id id)
        when (and a (valid-assertion? a) (gaf-assertion? a) (eq :true (assertion-truth a))
                  (asserted-assertion? a) (not (deduced-assertion? a))
                  (member (assertion-direction a) '(:forward :backward)))
          do (let ((p (gaf-arg a 0)))
               (when (and (constant-p p) (< (length (gethash p by-pred)) 3)
                          (not (member p (list #$termOfUnit #$isa #$genls #$genlMt))))
                 (push a (gethash p by-pred)))))
  (maphash
   (lambda (p as)
     (declare (ignore p))
     (dolist (a as)
       (let* ((formula (assertion-el-formula a)) (mt (assertion-mt a))
              (strength (assertion-strength a)) (direction (assertion-direction a)))
         (when (and formula (not (tree-find-if #'assertion-p formula)))
           (incf n)
           (handler-case
               (let* ((before (assertion-count))
                      ;; what the KB has concluded from this fact, directly
                      (concluded (let ((l nil))
                                   (dolist (d (ignore-errors (assertion-dependents a)))
                                     (let ((c (and (deduction-p d) (deduction-assertion d))))
                                       (when (and (assertion-p c) (valid-assertion? c) (gaf-assertion? c)
                                                  (not (asserted-assertion? c))
                                                  (= 1 (length (assertion-arguments c))))
                                         (push (list (gaf-formula c) (assertion-mt c)
                                                     (mapcar (lambda (s) (cond ((eq s a) :the-fact)
                                                                               ((assertion-p s) (if (gaf-assertion? s) (list (assertion-direction s) (assertion-el-formula s)) (list :rule (assertion-mt s) (assertion-el-formula s))))
                                                                               (t s)))
                                                             (deduction-supports d)))
                                               l))))
                                   l))
                      (un (cyc-unassert formula mt))
                      (gone (null (find-assertion-cycl formula mt)))
                      (mid (assertion-count))
                      (re (cyc-assert formula mt (list :strength strength :direction direction)))
                      (back (and (find-assertion-cycl formula mt) t))
                      (after (assertion-count)))
                 (dolist (c concluded)
                   (incf conclusions)
                   (if (ignore-errors (let ((*mt* #$EverythingPSC) (*relevant-mt-function* #'relevant-mt-is-everything)) (find-gaf-any-mt (first c))))
                       (incf conclusions-back)
                       (when (< (length lost) 80) (push (list formula mt c) lost))))
                 (if (and un gone re back (= before after))
                     (incf ok)
                     (when (< (length fails) 300)
                       (push (list (list :un un :gone gone :re re :back back :delta (- after before) :removed (- before mid)) formula mt) fails))))
             (error (e) (incf (gethash (short e) errors 0))
               (when (< (length fails) 300) (push (list :error (short e) formula mt) fails))))))))
   by-pred)
  (format t "~%ROUND preds ~d tried ~d ok ~d drift ~d~%" (hash-table-count by-pred) n ok (- (assertion-count) a0))
  (format t "~%CONCLUSIONS ~d drawn-again ~d~%" conclusions conclusions-back)
  (dolist (l (reverse lost)) (format t "~%LOST ~s" l))
  (maphash (lambda (k v) (format t "~%ERR ~d ~a" v k)) errors)
  (dolist (f (reverse fails)) (format t "~%FAIL ~s" f)))

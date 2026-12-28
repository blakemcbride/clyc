;;; rules-sweep.lisp: a check of rule use that needs no server. For every
;;; fourth rule of the KB (about 190 of the form antecedent implies
;;; consequent) one case is looked for in which the antecedent holds, and the
;;; consequent for that case is then asked with one rule step allowed, in the
;;; rule's own microtheory. Run with tools/tests/rules-sweep.sh. Prints one
;;; RULES line of totals, an ERR line for each kind of error and a MISS line
;;; for each conclusion not proved. Rules whose direction is :CODE are not
;;; used in backward inference and are expected among the misses.
(in-package :clyc)
(setf *print-pretty* nil)
(defun short (e) (let ((s (remove #\Newline (princ-to-string e)))) (subseq s 0 (min 150 (length s)))))
(let ((rules nil) (tried 0) (no-case 0) (ok 0) (fail 0) (open 0) (errors (make-hash-table :test #'equal)) (samples nil) (total 0))
  (loop for id from 0 below (assertion-count)
        for a = (find-assertion-by-id id)
        when (and a (valid-assertion? a) (rule-assertion? a) (eq :true (assertion-truth a)))
          do (incf total) (when (zerop (mod total 4)) (push a rules)))
  (setf rules (nreverse rules))
  (setf rules (subseq rules 0 (min 320 (length rules))))
  (dolist (a rules)
    (handler-case
        (let ((formula (assertion-el-formula a)) (mt (assertion-mt a)))
          (when (and (consp formula) (eq (first formula) #$implies) (= 3 (length formula))
                     (not (tree-find-if #'assertion-p formula))
                     ;; (2026-12-27: an assertion among the arguments is read back as
                     ;; an #$ist sentence, so the stored clause is looked at as well)
                     (not (tree-find-if #'assertion-p (assertion-cnf a))))
            (incf tried)
            (let* ((antecedent (second formula)) (consequent (third formula))
                   (bindings (first (let ((*inference-debug?* nil)) (new-cyc-query antecedent mt '(:max-number 1 :max-time 8))))))
              (cond ((null bindings) (incf no-case) (format t "~%NOCASE ~d" (assertion-id a)))
                    (t (let ((instance (sublis bindings consequent)))
                         (if (sentence-free-variables instance)
                             (incf open)
                             (let ((answer (let ((*inference-debug?* t)) (new-cyc-query instance mt '(:max-transformation-depth 1 :max-time 15)))))
                               (if answer
                                   (incf ok)
                                   (progn (incf fail)
                                          (when (< (length samples) 60)
                                            (push (list (assertion-direction a) instance mt) samples))))))))))))
      (error (e) (incf (gethash (short e) errors 0))
        (when (< (length samples) 60) (push (list :error (short e) (ignore-errors (assertion-el-formula a))) samples)))))
  (format t "~%RULES in-kb ~d tried ~d no-case ~d open-consequent ~d proved ~d not-proved ~d errors ~d~%" total tried no-case open ok fail
          (let ((c 0)) (maphash (lambda (k v) (declare (ignore k)) (incf c v)) errors) c))
  (maphash (lambda (k v) (format t "~%ERR ~d ~a" v k)) errors)
  (dolist (m (reverse samples)) (format t "~%MISS ~s" m)))

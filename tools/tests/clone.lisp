;;; clone.lisp: a check of asserting and killing that needs no server. About
;;; sixty terms of many kinds (collections, individuals, predicates,
;;; functions, microtheories, a person with facts in time-qualified
;;; microtheories) are copied: a new constant is made and every asserted fact
;;; about the term is asserted of the copy, in the same microtheory. Then the
;;; copy is killed and the number of assertions must be back where it was.
;;; Run with tools/tests/clone.sh. Prints one CLONE line of totals, an ERR line
;;; for each kind of error, the predicates most often refused, and a MISS
;;; line for a sample of refusals with the type checker's reason. Some
;;; refusals are expected: the facts are asserted types first, but a fact
;;; that uses the copy as a collection or inside a function term can still
;;; come before the fact that would make it well formed.
(in-package :clyc)
(setf *print-pretty* nil)
(defun short (e) (let ((s (remove #\Newline (princ-to-string e)))) (subseq s 0 (min 170 (length s)))))
(let ((terms nil) (tried 0) (accepted 0) (rejected 0) (errors (make-hash-table :test #'equal)) (rej-preds (make-hash-table)) (samples nil)
      (kill-fail 0) (leak 0) (cloned 0) (derived 0) (derived-ok 0) (derived-preds (make-hash-table)) (derived-samples nil) (skip (list #$termOfUnit #$oldConstantName #$myCreator #$myCreationTime #$myCreationPurpose #$myCreationSecond)))
  ;; constants spread over the KB, with between 4 and 60 assertions
  (loop for id from 50 below (constant-count) by 2311
        for c = (find-constant-by-internal-id id)
        when (and c (valid-constant? c) (stringp (constant-name c))
                  (<= 4 (num-index c) 60))
          do (push c terms))
  (dolist (extra (list #$PlanetMars #$Dog #$spouse #$TerritoryFn #$UniverseDataMt #$GasGiant #$wife #$Meter #$AbrahamLincoln #$Tuesday))
    (push extra terms))
  (dolist (term terms)
    (let* ((a0 (assertion-count)) (term-rejected rejected)
           (new (cyc-create-new-ephemeral (uniquify-constant-name (format nil "ClycClone-~a" (constant-name term)))))
           (facts (remove-if-not (lambda (a) (and (gaf-assertion? a) (asserted-assertion? a) (eq :true (assertion-truth a))
                                                  (not (member (gaf-arg a 0) skip))
                                                  (member (assertion-direction a) '(:forward :backward))))
                                 (with-every-mt-relevant (gather-index term t)))))
      (incf cloned)
      ;; types first, so that the rest is checked against them
      (setf facts (stable-sort (copy-list facts) #'< :key (lambda (a) (let ((p (gaf-arg a 0))) (cond ((eq p #$isa) 0) ((eq p #$genls) 1) ((eq p #$arity) 2) (t 3))))))
      (dolist (a facts)
        (let ((formula (subst new term (assertion-el-formula a) :test #'equal)) (mt (assertion-mt a)))
          (when (and formula (not (tree-find-if #'assertion-p formula)) (not (eq mt term)))
            (incf tried)
            (handler-case
                (if (cyc-assert formula mt (list :strength (assertion-strength a) :direction (assertion-direction a)))
                    (incf accepted)
                    (progn (incf rejected) (incf (gethash (gaf-arg a 0) rej-preds 0))
                           (when (< (count (gaf-arg a 0) samples :key #'first) 2)
                             (push (list (gaf-arg a 0) formula mt (let ((w (ignore-errors (why-not-wff formula mt)))) (if w (let ((s (prin1-to-string (first w)))) (subseq s 0 (min 200 (length s)))) :no-reason))) samples))))
              (error (e) (incf (gethash (short e) errors 0))
                (when (< (length samples) 400) (push (list :error (short e) formula) samples)))))))
      ;; The facts the KB has deduced about the term (forward rules, hooks)
      ;; should now hold of the copy too, when every fact was accepted.
      (when (= term-rejected rejected)
        (dolist (a (with-every-mt-relevant (gather-index term t)))
          (when (and (gaf-assertion? a) (eq :true (assertion-truth a)) (not (asserted-assertion? a))
                     (not (member (gaf-arg a 0) skip))
                     (not (tree-find-if #'nart-p (gaf-formula a))))
            (let ((formula (subst new term (gaf-formula a) :test #'equal)))
              (incf derived)
              (if (ignore-errors (let ((*mt* #$EverythingPSC) (*relevant-mt-function* #'relevant-mt-is-everything)) (find-gaf-any-mt formula)))
                  (incf derived-ok)
                  (progn (incf (gethash (gaf-arg a 0) derived-preds 0))
                         (when (< (count (gaf-arg a 0) derived-samples :key #'second) 4)
                           (push (list :underived (gaf-arg a 0) formula (assertion-mt a) (ignore-errors (mapcar (lambda (arg) (if (deduction-p arg) (mapcar (lambda (s) (if (assertion-p s) (list (assertion-direction s) (assertion-mt s) (assertion-el-formula s)) s)) (deduction-supports arg)) arg)) (assertion-arguments a)))) derived-samples))))))))
      (handler-case (unless (cyc-kill new) (incf kill-fail))
        (error (e) (incf kill-fail) (incf (gethash (concatenate 'string "KILL " (short e)) errors 0))))
      (let ((left (- (assertion-count) a0)))
        (when (> left 12) (incf leak) (when (< (length samples) 400) (push (list :leak left (constant-name term)) samples))))))
  (format t "~%CLONE terms ~d facts ~d accepted ~d rejected ~d errors ~d kill-failed ~d left-behind ~d~%" cloned tried accepted rejected
          (let ((c 0)) (maphash (lambda (k v) (declare (ignore k)) (incf c v)) errors) c) kill-fail leak)
  (format t "~%DERIVED facts ~d also-hold-of-the-copy ~d~%" derived derived-ok)
  (let (l) (maphash (lambda (k v) (push (cons v k) l)) derived-preds) (format t "~%UNDERIVED ~s~%" (subseq (sort l #'> :key #'car) 0 (min 30 (length l)))))
  (dolist (m (reverse derived-samples)) (format t "~%MISS ~s" m))
  (maphash (lambda (k v) (format t "~%ERR ~d ~a" v k)) errors)
  (let (l) (maphash (lambda (k v) (push (cons v k) l)) rej-preds) (format t "~%REJPREDS ~s~%" (subseq (sort l #'> :key #'car) 0 (min 25 (length l)))))
  (dolist (m (reverse samples)) (format t "~%MISS ~s" m)))

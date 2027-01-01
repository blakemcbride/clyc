;;; [Clyc] EXTENSION test: English to CycL. From CycL to English and back.
;;; Facts are drawn from the KB (300 at random, then one for each predicate
;;; not yet seen), written in English by GENERATE-PHRASE and read back by
;;; PARSE-ENGLISH. The reckoning apart from the parser is the KB itself: the
;;; first reading must be the fact the sentence was written from.
;;; Run by tools/tests/english-test.sh.
(in-package :clyc)
(setf *print-pretty* nil)
(defun rt-readable? (x)
  (cond ((consp x) (and (rt-readable? (car x)) (rt-readable? (cdr x))))
        ((null x) t) ((constant-p x) t)
        ((stringp x) (every (lambda (c) (< 31 (char-code c) 127)) x))
        ((numberp x) t) ((symbolp x) t) (t nil)))
(defun rt-formula (assertion)
  (let ((formula (and assertion (gaf-assertion? assertion)
                      (ignore-errors (assertion-el-formula assertion)))))
    (and formula (rt-readable? formula) (< (length (prin1-to-string formula)) 240) formula)))
(let ((facts nil) (seen (make-hash-table :test #'eq)) (state 12345)
      (limit (let ((text (sb-ext:posix-getenv "ENGLISH_FACTS"))) (if text (parse-integer text) 300))))
  (flet ((rnd (k) (setf state (mod (+ (* state 1103515245) 12345) 2147483648)) (mod (ash state -8) k)))
    (loop while (< (length facts) limit)
          do (let ((formula (rt-formula (find-assertion-by-id (rnd 1889000)))))
               (when formula (incf (gethash (car formula) seen 0)) (push formula facts))))
    (loop for tries from 0 below 300000
          do (let ((formula (rt-formula (find-assertion-by-id (rnd 1889000)))))
               (when (and formula (constant-p (car formula)) (zerop (gethash (car formula) seen 0)))
                 (incf (gethash (car formula) seen 0)) (push formula facts)))))
  (setf facts (nreverse facts))
  (let ((first 0) (among 0) (none 0) (start (get-internal-real-time)))
    (dolist (fact facts)
      (let* ((english (ignore-errors (generate-phrase fact)))
             (began (get-internal-real-time))
             (readings (and (stringp english) (ignore-errors (parse-english english)))))
        (when (> (- (get-internal-real-time) began) 4000000)
          (format t "~&(:RT :slow ~,1f ~s)~%" (/ (- (get-internal-real-time) began) 1000000.0) english))
        (cond ((equal (first readings) fact) (incf first))
              ((member fact readings :test #'equal) (incf among)
               (format t "~&(:RT :second ~s ~s ~s)~%" fact english (first readings)))
              (t (incf none)
                 (format t "~&(:RT :lost ~s ~s ~s)~%" fact english (first readings))))))
    (format t "~&(:RT :facts ~d :first ~d :among ~d :lost ~d :seconds ~,1f)~%"
            (length facts) first among none (/ (- (get-internal-real-time) start) 1000000.0))))

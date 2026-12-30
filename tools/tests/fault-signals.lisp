;;; fault-signals.lisp: evaluate the forms of the file named by the environment
;;; variable CLYC_FAULT_FORMS and report every undefined function, unbound
;;; variable or uncompilable form that was SIGNALLED on the way, also when a
;;; handler inside Clyc caught it (the evaluation functions turn any error
;;; into "cannot be evaluated", inference into no answer, a hook into
;;; nothing). See fault-signals.sh.
(in-package :clyc)

(defvar *fault-signals* (make-hash-table :test #'equal))
(defvar *fault-signal-form* nil)

(defun fault-signal-note (condition)
  (let ((key (format nil "~a ~a" (type-of condition)
                     (typecase condition
                       (cell-error (cell-error-name condition))
                       (t (let ((text (substitute #\Space #\Newline (princ-to-string condition))))
                            (subseq text 0 (min 150 (length text)))))))))
    (unless (gethash key *fault-signals*)
      (setf (gethash key *fault-signals*) *fault-signal-form*))))

(let ((file (sb-ext:posix-getenv "CLYC_FAULT_FORMS"))
      (count 0))
  (with-open-file (stream file)
    (let ((*package* (find-package :clyc)))
      (loop for form = (read stream nil :eof)
            until (eq form :eof)
            do (incf count)
               (setf *fault-signal-form* count)
               (let ((*break-on-signals* '(or undefined-function unbound-variable
                                           sb-int:compiled-program-error))
                     (sb-ext:*invoke-debugger-hook*
                       (lambda (condition hook)
                         (declare (ignore hook))
                         (fault-signal-note condition)
                         (let ((restart (find-restart 'continue)))
                           (if restart (invoke-restart restart) (abort)))))
                     (*standard-output* (make-broadcast-stream))
                     (*error-output* (make-broadcast-stream)))
                 (with-simple-restart (abort "next form")
                   (ignore-errors (sb-ext:with-timeout 60 (eval form))))))))
  (maphash (lambda (key form) (format t "~&FAULTSIG form ~d: ~a~%" form key)) *fault-signals*)
  (format t "~&FAULTSIG-SUMMARY ~d forms, ~d kinds of fault signalled~%" count
          (hash-table-count *fault-signals*)))

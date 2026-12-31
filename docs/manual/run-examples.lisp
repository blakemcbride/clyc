;;;; run-examples.lisp: run the examples of the manual and write their output
;;;; back into the chapter files. Loaded by run-examples.sh; see there.
;;;;
;;;; A chapter's examples are its "clyc" environments. In one, a line that
;;;; begins with "* " starts a form, as at the prompt; everything after the
;;;; form, up to the next such line, is output and is replaced by what the form
;;;; prints and returns now. \begin{clyc}[lines=8] keeps only the first eight
;;;; lines of each output, and [full] shows all four values of a query, where
;;;; otherwise a third and fourth value of NIL are left out. A comment line
;;;; "%run: FORM" outside an example is evaluated and leaves no trace.

(in-package :clyc)

(cl:defvar *manual-full?* nil
  "T in a block marked {full}: show all four values of a query. Otherwise a
third and fourth value that are both NIL are left out.")

(defun manual-eval (form)
  "Evaluate FORM as the prompt would; return the text it prints and its values."
  (let* ((*print-pretty* t) (*print-right-margin* 76) (*print-circle* nil)
         (values nil)
         (text (with-output-to-string (out)
                 (let ((*standard-output* out) (*trace-output* out))
                   (handler-case
                       (handler-bind ((warning #'muffle-warning))
                         (setf values (multiple-value-list
                                       (sb-ext:with-timeout 20 (eval form)))))
                     (sb-ext:timeout () (format out "~&error: no result within 20 seconds"))
                     (error (e) (format out "~&error: ~a" e)))
                   (when (and (not *manual-full?*) (= (length values) 4) (null (third values)) (null (fourth values)))
                     (setf values (subseq values 0 2)))
                   (dolist (v values) (format out "~&~s" v))))))
    (string-trim '(#\Newline) text)))

(defun manual-lines (text)
  (loop with start = 0 for end = (position #\Newline text :start start)
        collect (string-right-trim " " (subseq text start end))
        while end do (setf start (1+ end))))

(defun manual-elide (text limit)
  (let ((lines (manual-lines text)))
    (if (and limit (> (length lines) limit))
        (format nil "~{~a~%~}..." (subseq lines 0 limit))
        (format nil "~{~a~^~%~}" lines))))

(defun manual-block (text limit)
  "TEXT, the inside of a block, with the output of each form renewed."
  (with-output-to-string (out)
    (let ((pos 0) (*package* (find-package :clyc)))
      (loop
        (let ((at (if (and (= pos 0) (eql 0 (search "* " text))) 0
                      (let ((n (search (format nil "~%* ") text :start2 pos))) (and n (1+ n))))))
          (unless at (return))
          (multiple-value-bind (form end) (read-from-string text t nil :start (+ at 2) :preserve-whitespace t)
            (let* ((eol (or (position #\Newline text :start end) (length text)))
                   (rest (subseq text end eol))
                   (stop (if (find #\; rest) eol end))
                   (result (manual-elide (manual-eval form) limit)))
              (format out "~a~%" (string-right-trim " " (subseq text at stop)))
              (when (plusp (length result)) (format out "~a~%" result))
              (setf pos (max at (1- stop))))))))))

(defun manual-run-file (file)
  (let ((lines (with-open-file (in file :external-format :utf-8)
                 (loop for l = (read-line in nil) while l collect l)))
        (out (make-string-output-stream)))
    (loop while lines do
      (let ((l (pop lines)))
        (format out "~a~%" l)
        (cond
          ((eql 0 (search "%run: " l))
           (let ((r (manual-eval (let ((*package* (find-package :clyc)))
                                   (read-from-string l t nil :start 6)))))
             (when (search "error: " r) (format t "~&;;; ~a: hidden form: ~a~%" (file-namestring file) r))))
          ((eql 0 (search "\\begin{clyc}" l))
           (let ((body (loop until (or (null lines) (string= (first lines) "\\end{clyc}")) collect (pop lines)))
                 (p (search "lines=" l)))
             (let* ((*manual-full?* (search "full" l))
                    (new (manual-block (format nil "~{~a~%~}" body)
                                      (and p (parse-integer l :start (+ p 6) :junk-allowed t)))))
               (when (search "error: " new)
                 (format t "~&;;; ~a: an example signals an error:~%~a~%" (file-namestring file) new))
               (write-string new out)))))))
    (with-open-file (o file :direction :output :if-exists :supersede :external-format :utf-8)
      (write-string (get-output-stream-string out) o))
    (format t "~&;;; ~a done~%" (file-namestring file))
    (finish-output)))

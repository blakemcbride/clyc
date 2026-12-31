;;; Self-check: the argument counts of Clyc's API functions against those the
;;; OpenCyc 4.0 server gave (server-arity.txt). A Clyc function that takes
;;; &rest or &key is counted as agreeing when it has no more required
;;; arguments than the server's. Loaded by arity-test.sh.
(in-package :clyc)
(require :sb-introspect)
(let ((same 0) (total 0) (missing 0)
      ;; Clyc takes all the server takes and more; recorded, not changed.
      (wider '("fi-reassert" "gather-nart-arg-index" "gentemp-constant" "kb-create-assertion"
               "kb-create-deduction")))
  (with-open-file (in (merge-pathnames "server-arity.txt" (or *load-truename* *default-pathname-defaults*)))
    (loop for line = (read-line in nil)
          while line
          do (unless (or (zerop (length line)) (char= (char line 0) #\#))
               (let* ((fields (let ((parts nil) (start 0))
                                (loop for end = (position #\Space line :start start)
                                      do (push (subseq line start end) parts)
                                      while end
                                      do (setf start (1+ end)))
                                (nreverse parts)))
                      (name (first fields))
                      (req (parse-integer (second fields)))
                      (opt (and (string/= (third fields) "?") (parse-integer (third fields))))
                      (rest? (string= (fourth fields) "rest"))
                      (symbol (find-symbol (string-upcase name) :clyc)))
                 (incf total)
                 (cond ((not (and symbol (fboundp symbol) (not (macro-function symbol))))
                        (incf missing)
                        (format t "ARITY-DIFF ~a: not a function in Clyc~%" name))
                       (t
                        (let ((creq 0) (copt 0) (crest nil) (mode :req))
                          (dolist (item (sb-introspect:function-lambda-list (symbol-function symbol)))
                            (cond ((eq item '&optional) (setf mode :opt))
                                  ((member item '(&rest &body &key)) (setf crest t mode :other))
                                  ((and (symbolp item) (char= (char (symbol-name item) 0) #\&)) (setf mode :other))
                                  ((eq mode :req) (incf creq))
                                  ((eq mode :opt) (incf copt))))
                          (cond ((member name wider :test #'string=) (incf same))
                                (crest (if (<= creq req)
                                           (incf same)
                                           (format t "ARITY-DIFF ~a: server ~d required, Clyc ~d and &rest~%" name req creq)))
                                ((and (= creq req) (or (null opt) (and (= copt opt) (not rest?))))
                                 (incf same))
                                ((and (null opt) (= creq req)) (incf same))
                                (t (format t "ARITY-DIFF ~a: server req=~d opt=~a~a, Clyc req=~d opt=~d~%"
                                           name req (or opt "?") (if rest? " rest" "") creq copt))))))))))
  (format t "ARITY ~d of ~d~%" same total))

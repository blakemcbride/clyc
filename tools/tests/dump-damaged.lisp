;;; dump-damaged.lisp: CLYC-VERIFY-KB-DUMP on each damaged dump directory that
;;; dump-damaged-test.sh has made. DD_CASES names a file of lines
;;; DIRECTORY|WORD: the check must refuse the directory with a KB-DUMP-ERROR
;;; whose message holds WORD (WORD "whole": it must accept it).
(in-package :clyc)
(with-open-file (cases (sb-ext:posix-getenv "DD_CASES"))
  (loop for line = (read-line cases nil)
        while line
        do (let* ((bar (position #\| line))
                  (directory (subseq line 0 bar))
                  (word (subseq line (1+ bar)))
                  (result (handler-case (progn (clyc-verify-kb-dump directory) "whole")
                            (kb-dump-error (e) (princ-to-string e))
                            (serious-condition (e) (format nil "ANOTHER ERROR ~a: ~a" (type-of e) e)))))
             (format t "~&(:DD ~a ~a) ~a~%"
                     (if (and (search word result) (not (search "ANOTHER ERROR" result))) "ok" "FAIL")
                     (subseq directory (1+ (position #\/ directory :from-end t :end (1- (length directory)))))
                     (remove #\Newline result)))))

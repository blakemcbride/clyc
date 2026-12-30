;;; cfasl-fuzz.lisp: writes the binary (CFASL) form of a few harmless requests
;;; to the files CFASL_FUZZ_DIR/req-N.bin. See cfasl-fuzz-test.sh.
(in-package :clyc)
(let ((dir (sb-ext:posix-getenv "CFASL_FUZZ_DIR"))
      (n 0))
  (dolist (request (list '(+ 1 2)
                         '(find-constant "Dog")
                         (list 'constant-name #$Dog)
                         (list 'all-genls #$Dog #$BaseKB)
                         (list 'new-cyc-query (list 'quote (list #$isa '?x #$Planet)) #$UniverseDataMt
                               (list 'quote '(:max-number 3 :max-time 5)))
                         (list 'cyc-evaluate (list 'quote (list #$PlusFn 1 2.5 "x" #\a 123456789012345678901234567890)))
                         (list 'el-wff? (list 'quote (list #$isa (list #$JuvenileFn #$Dog) #$Collection)))
                         (list 'length (list 'quote (list :a 'b "c" 1.5d0 -7 (vector 1 2 3) nil t)))))
    (with-open-file (stream (format nil "~a/req-~d.bin" dir (incf n))
                            :direction :output :element-type '(unsigned-byte 8) :if-exists :supersede)
      (cfasl-output request stream)))
  (print (list :cfasl-fuzz-requests n)))

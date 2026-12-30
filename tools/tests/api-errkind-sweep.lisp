;;; api-errkind-sweep.lisp: call every registered API function that only reads
;;; with ill-typed arguments and report the errors that show a fault in Clyc
;;; itself and not a refusal of the argument: an undefined function, an
;;; unbound variable, a form the compiler could not compile, a stack that ran
;;; out. See api-errkind-sweep.sh.
(in-package :clyc)
(require :sb-introspect)

(defparameter *errkind-skip*
  '("SAVE" "DUMP" "WRITE" "LOAD" "WORLD" "JOURNAL" "TRANSCRIPT" "SERVER" "TCP"
    "PROCESS" "HALT" "EXIT" "QUIT" "GC" "ROOM" "OPEN" "CLOSE" "DELETE" "FILE"
    "DIRECTORY" "SLEEP" "KILL" "DESTROY" "CLEAR" "RESET" "INIT" "REBUILD"
    "MAKE-" "RUN-" "START" "STOP" "BENCHMARK" "CYCLOPS" "TEST" "BROWSER"
    "THREAD" "LOCK" "PRINT" "READ" "STREAM" "UNASSERT" "ASSERT" "MERGE"
    "RENAME" "REWRITE" "CREATE" "REMOVE" "EDIT" "ADD-" "KE-" "FI-" "TMS"
    "FORWARD" "RECREATE" "SET-" "REGISTER" "DECLARE" "DEFINE" "NOTE-" "CSETQ"
    "PUSH" "POP" "ENTER" "INTERN" "PACKAGE" "GENSYM" "GENTEMP" "MAP" "DO-"
    "WITH-" "SOME-" "EVAL" "APPLY" "FUNCALL" "BREAK" "ERROR" "WARN" "TRACE"
    "MEMOIZ" "CACHE" "REPROPAGATE" "RECONSIDER" "REPLACE" "NREVERSE" "SORT"
    "NCONC" "RPLAC" "FILL" "SETHASH" "REMHASH" "CLRHASH" "PUT" "SWAP" "FINALIZE"
    "INCREMENT" "ABORT" "INTERRUPT" "CONTINUE" "QUERY" "ASK" "PROVE" "INFERENCE"
    "TIMESTAMP" "UNINTERN" "MAKUNBOUND" "FMAKUNBOUND" "CFASL" "SEND" "MAIL"
    "NOTIFY" "USER" "CYCLIST" "PURPOSE" "FORMAT" "TERPRI" "FRESH" "FORCE"
    "FINISH" "PEEK" "LISTEN" "Y-OR-N" "YES-OR-NO" "SEIZE" "RELEASE" "WAIT"
    "YIELD" "RANDOM" "SEED" "GENERATE" "PARAPHRASE" "PHRASE"))

(defun errkind-skip? (name)
  (some (lambda (word) (search word name)) *errkind-skip*))

;;; The functions that change the KB are called too, but only with arguments
;;; that are no term at all, so that each call is one of their refusals (the
;;; paths where fifteen RETURN-FROM forms named a block that was gone,
;;; 2026-12-30) and nothing in the KB changes.
(defparameter *errkind-changers*
  '("UNASSERT" "ASSERT" "MERGE" "RENAME" "REWRITE" "CREATE" "REMOVE" "EDIT"
    "ADD-" "KE-" "FI-" "TMS" "KILL" "RECREATE" "REPROPAGATE" "RECONSIDER"))

(defparameter *errkind-never*
  '("SAVE" "DUMP" "WRITE" "LOAD" "WORLD" "JOURNAL" "TRANSCRIPT" "SERVER" "TCP"
    "PROCESS" "HALT" "EXIT" "QUIT" "OPEN" "CLOSE" "DELETE" "FILE" "DIRECTORY"
    "STREAM" "THREAD" "LOCK" "SLEEP" "MAIL" "SEND" "USER" "CYCLIST" "PRINT"
    "FORMAT" "READ" "EVAL" "APPLY" "FUNCALL" "PACKAGE" "MAP" "DO-" "WITH-"
    "CACHE" "MEMOIZ" "INFERENCE" "QUERY" "ASK" "PROVE" "PUSH" "HASH" "DUPLICATES"
    "-IF" "PROPERTY" "LISTENER" "FILTER" "TEMPLATE"))

(defun errkind-changer? (name)
  (and (some (lambda (word) (search word name)) *errkind-changers*)
       (notany (lambda (word) (search word name)) *errkind-never*)))

(defun errkind-ill-tuples (count)
  (let ((values (list nil 5 :foo)))
    (loop for start from 0 below (if (zerop count) 0 3)
          collect (loop for i from 0 below count
                        collect (nth (mod (+ start i) (length values)) values)))))

(defun errkind-arg-tuples (count)
  (let ((values (list nil 5 #$Dog :foo (list #$isa #$Dog #$Collection)
                      (find-nart (list #$JuvenileFn #$Dog)) #$BaseKB)))
    (append
     (loop for start from 0 below (min 5 (max 1 (if (zerop count) 1 5)))
           collect (loop for i from 0 below count
                         collect (nth (mod (+ start (* i 3)) (length values)) values)))
     ;; one ill argument among good ones, in each place
     ;; ((gt-max-inferiors nil #$Dog) did not come back, 2026-12-30)
     (when (>= count 2)
       (loop for ill in (list nil 5 "abc")
             append (loop for place from 0 below (min count 3)
                          collect (loop for i from 0 below count
                                        collect (if (= i place) ill #$Dog))))))))

(defun errkind-required-count (function)
  (let ((lambda-list (ignore-errors (sb-introspect:function-lambda-list function))))
    (cond ((eq lambda-list :unknown) 0)
          ;; a function wrapped at the end of api-functions5-clyc.lisp
          ((eq (first lambda-list) '&rest) 2)
          (t
        (loop for parameter in lambda-list
              until (member parameter lambda-list-keywords)
              count t)))))

(let ((names nil) (called 0) (faults 0) (timeouts 0))
  (maphash (lambda (symbol value) (declare (ignore value)) (pushnew symbol names))
           *api-predefined-function-table*)
  (dolist (symbol *api-symbols*) (pushnew symbol names))
  (setf names (sort names #'string< :key #'symbol-name))
  (dolist (symbol names)
    (when (and (fboundp symbol)
               (not (macro-function symbol))
               (not (special-operator-p symbol))
               (eq (symbol-package symbol) (find-package :clyc))
               (or (not (errkind-skip? (symbol-name symbol)))
                   (errkind-changer? (symbol-name symbol))))
      (dolist (args (if (errkind-skip? (symbol-name symbol))
                        (errkind-ill-tuples (errkind-required-count (symbol-function symbol)))
                        (errkind-arg-tuples (errkind-required-count (symbol-function symbol)))))
        (incf called)
        (handler-case
            (sb-ext:with-timeout 3
              (let ((*standard-output* (make-broadcast-stream))
                    (*error-output* (make-broadcast-stream)))
                (apply symbol args)))
          (sb-ext:timeout () (incf timeouts)
            (format t "~&ERRKIND-TIMEOUT ~(~a~)~%" symbol))
          (undefined-function (c)
            ;; an argument that was to be a function and is none is a refusal
            (unless (member (cell-error-name c) '(nil :foo 5))
              (incf faults)
              (format t "~&ERRKIND undefined-function ~(~a~): ~a~%" symbol (cell-error-name c))))
          (unbound-variable (c)
            (incf faults)
            (format t "~&ERRKIND unbound-variable ~(~a~): ~a~%" symbol (cell-error-name c)))
          (sb-int:compiled-program-error (c)
            (incf faults)
            (format t "~&ERRKIND compile-error ~(~a~): ~a~%" symbol
                    (subseq (substitute #\Space #\Newline (princ-to-string c)) 0
                            (min 160 (length (princ-to-string c))))))
          (storage-condition (c)
            (incf faults)
            (format t "~&ERRKIND storage ~(~a~): ~a~%" symbol (type-of c)))
          (error () nil)))))
  (format t "~&ERRKIND-SUMMARY ~d functions in the table, ~d calls, ~d faults, ~d timeouts~%"
          (length names) called faults timeouts))

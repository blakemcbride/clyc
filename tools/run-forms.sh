#!/bin/bash
# run-forms.sh forms.lisp [seconds] [width]: rebuild Clyc, load the 4.0 KB, then load forms.lisp. Errors show a short backtrace.
# Clyc's extensions are off (the line ";;; Clyc extensions: none" says so) unless CLYC_EXTENSIONS names groups, as in CLYC_EXTENSIONS=units.
core=${CLYC_FROZEN_CORE:-/tmp/clyc.core.$USER}; dbg=$(mktemp /tmp/clyc-dbg.XXXXXX.lisp)
/home/blake/Backup/Cyc/clyc/tools/build-core.sh $core > /tmp/clyc-build.$USER.log 2>&1 || { tail /tmp/clyc-build.$USER.log; exit 1; }
cat > $dbg <<L
(in-package :clyc)
(handler-bind ((warning #'muffle-warning))
 (setf *dump-verbose* nil *silent-progress?* t)
 (system-code-initializations)
 (handler-case (load-kb "${CLYC_KB:-/home/blake/Backup/Cyc/opencyc-4.0/server/cyc/run/units/5022/}") (error (e) (format t "~&[load-kb stopped: ~a]~%" (remove #\Newline (subseq (princ-to-string e) 0 (min 260 (length (princ-to-string e))))))))
 (format t "~&;;; Load of KB done~%") (setf *print-circle* nil)
 ;; extensions are off unless CLYC_EXTENSIONS names groups: a comparison with the server never has them
 (set-clyc-extensions "${CLYC_EXTENSIONS:-none}") (load-clyc-extension-facts) (clyc-extensions-report)
 (handler-bind ((error (lambda (e) (format t "~&*** ERROR: ~a~%" e) (sb-debug:print-backtrace :count 12) (sb-ext:exit :code 3 :abort t))))
   (load "$1")))
L
systemd-run --user --scope -q -p MemoryMax=20G -p MemorySwapMax=0 timeout -k 15 ${2:-90} sbcl --core $core --dynamic-space-size 16GB --noinform --non-interactive --load $dbg 2>&1 | sed -n '/load-kb stopped\|^;;; Load of KB/,$p' | grep -v ': (SB-\|: ((FLET\|: ((LAMBDA\|: (EVAL\|: (LOAD' | cut -c1-${3:-300}
rm -f "${dbg:?}"

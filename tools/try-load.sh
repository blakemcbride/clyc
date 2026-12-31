#!/bin/bash
# Rebuild the Clyc image, run load-kb on the OpenCyc 4.0 KB, then evaluate the
# forms in an optional Lisp file. Shows the first error with a short backtrace.
#   try-load.sh [forms.lisp] [seconds] [lines-of-output]
here=$(cd "$(dirname "$0")" && pwd); top=$(dirname "$(dirname "$here")"); core=${CLYC_FROZEN_CORE:-/tmp/clyc.core.$USER}
kb=$("$here/kb-dir.sh") || exit 1
log=/tmp/clyc-try.$USER.log
"$here/build-core.sh" "$core" > /tmp/clyc-build.$USER.log 2>&1 || { tail -20 /tmp/clyc-build.$USER.log; exit 1; }
systemd-run --user --scope -q -p MemoryMax=20G -p MemorySwapMax=0 timeout "${2:-100}" \
  sbcl --core "$core" --dynamic-space-size 16GB --noinform --non-interactive \
  --eval '(in-package :clyc)' \
  --eval '(setf *dump-verbose* t *silent-progress?* nil)' \
  --eval '(handler-bind ((warning (function muffle-warning))
             (error (lambda (e) (format t "~&~%*** ERROR: ~a~%" e)
                      (sb-debug:print-backtrace :count 30) (finish-output)
                      (sb-ext:exit :code 3 :abort t))))
            (system-code-initializations)
            (load-kb "'"$kb"'")
            (format t "~&KB LOADED~%")
            (set-clyc-extensions "none") (clyc-extensions-report)
            (when (plusp (length "'"$1"'")) (load "'"$1"'")))' > "$log" 2>&1
echo "rc=$?  (full log: $log)"
grep -v '^ *[0-9]*: (SB-\|^ *[0-9]*: ((LA\|^ *[0-9]*: ((FLET\|^ *[0-9]*: (LOAD\|^ *[0-9]*: ((LABELS SB' "$log" | cut -c1-260 | tail -"${3:-24}"

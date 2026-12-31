#!/bin/bash
# Recompile all of Clyc (a few seconds; inlined functions make partial rebuilds unsafe) and load it (with cfasl-sexpr.lisp) and save an SBCL image for quick restarts.
#   build-core.sh [image]      default image: /tmp/clyc.core.$USER
# A form the compiler cannot compile (a RETURN-FROM that names no block, say)
# becomes a call that signals an error when it is reached, and the build goes
# on. Each one is printed as a line ";;; CLYC COMPILE ERROR: ..."; after a
# build check with   grep -a -c "CLYC COMPILE ERROR" LOG   (0 is right).
here=$(cd "$(dirname "$0")" && pwd); top=$(dirname "$(dirname "$here")"); out=${1:-/tmp/clyc.core.$USER}
# CLYC_FROZEN_CORE: an image built earlier that the callers use as it is, so a
# long test run builds once and is not disturbed by later edits to the source
# (tools/tests/gen/all.sh sets it). Asked to build that file, do nothing.
if [ -n "$CLYC_FROZEN_CORE" ] && [ "$out" = "$CLYC_FROZEN_CORE" ] && [ -s "$out" ]; then exit 0; fi
# The KB is kept packed in kb/; a build unpacks it (once) so that it is there to load.
"$here/kb-dir.sh" > /dev/null || exit 1
exec timeout 900 sbcl --dynamic-space-size 8GB --non-interactive \
  --eval '(load "~/quicklisp/setup.lisp")' \
  --eval "(push #p\"$top/clyc/\" asdf:*central-registry*)" \
  --eval '(handler-bind ((sb-c::compiler-error (lambda (c) (format t "~&;;; CLYC COMPILE ERROR: ~a~%" c))) (warning (function muffle-warning))) (ql:quickload (quote (alexandria bordeaux-threads flexi-streams named-readtables usocket-server)) :silent t) (setf asdf:*compile-file-failure-behaviour* :warn) (asdf:load-system "clyc" :force t) (load "'"$top"'/clyc/cfasl-sexpr.lisp"))' \
  --eval "(sb-ext:save-lisp-and-die \"$out\")"

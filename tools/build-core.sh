#!/bin/bash
# Recompile all of Clyc (a few seconds; inlined functions make partial rebuilds unsafe) and load it (with cfasl-sexpr.lisp) and save an SBCL image for quick restarts.
#   build-core.sh [image]      default image: /tmp/clyc.core.$USER
here=$(cd "$(dirname "$0")" && pwd); top=$(dirname "$(dirname "$here")"); out=${1:-/tmp/clyc.core.$USER}
exec timeout 900 sbcl --dynamic-space-size 8GB --non-interactive \
  --eval '(load "~/quicklisp/setup.lisp")' \
  --eval "(push #p\"$top/clyc/\" asdf:*central-registry*)" \
  --eval '(handler-bind ((warning (function muffle-warning))) (ql:quickload (quote (alexandria bordeaux-threads flexi-streams named-readtables usocket-server)) :silent t) (setf asdf:*compile-file-failure-behaviour* :warn) (asdf:load-system "clyc" :force t) (load "'"$top"'/clyc/cfasl-sexpr.lisp"))' \
  --eval "(sb-ext:save-lisp-and-die \"$out\")"

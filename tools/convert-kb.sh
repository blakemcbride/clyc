#!/bin/bash
# Convert a CFASL KB directory to readable Lisp ke-assert forms with Clyc's
# cfasl-sexpr.lisp. Takes about 15 s for OpenCyc 4.0.
#   convert-kb.sh [units-dir/] [output.lisp]
here=$(cd "$(dirname "$0")" && pwd); top=$(dirname "$(dirname "$here")"); core=${CLYC_FROZEN_CORE:-/tmp/clyc.core.$USER}
in=${1:-$top/opencyc-4.0/server/cyc/run/units/5022/}; out=${2:-$top/opencyc-4.0-kb.lisp}
[ -e "$core" ] || "$here/build-core.sh" "$core" >/dev/null || exit 1
exec timeout 600 sbcl --core "$core" --dynamic-space-size 16GB --noinform --non-interactive \
  --eval '(in-package :clyc)' --eval '(system-code-initializations)' \
  --eval "(cfasl-kb-to-sexpr \"$in\" \"$out\")"

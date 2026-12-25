#!/bin/bash
# swallowed.sh [NAME ...]: run the Clyc side of the step and scenario tests
# (every tools/tests/*-clyc.lisp, or the ones named) and print, for each, the
# errors its inferences swallowed (message and count) and the stripped code
# the planner skipped. Needs no server. An inference that meets an error ends
# quietly with the halt reason :uninitialized; this shows what the error was.
# About 15 s a test on a frozen image.
C=/home/blake/Backup/Cyc; T=$C/clyc/tools/tests
. "$T/freeze.sh"
if [ -n "$1" ]; then list="$*"; else list=$(cd $T && ls *-clyc.lisp | sed 's/-clyc.lisp$//'); fi
for n in $list; do
  W=$(mktemp /tmp/clyc-swallowed.XXXXXX)
  { cat "$T/$n-clyc.lisp"; echo
    echo '(in-package :clyc)'
    echo '(maphash (lambda (k v) (format t "~%SWALLOWED ~d ~a" v k)) *clyc-swallowed-inference-errors*)'
    echo '(maphash (lambda (k v) (format t "~%SKIPPED ~d ~s" v k)) *missing-larkc-skipped*)'
  } > "$W"
  out=$($C/clyc/tools/run-forms.sh "$W" 400 100000 2>&1 | grep -a '^SWALLOWED \|^SKIPPED \|^\*\*\* ERROR' | cut -c1-220)
  rm -f "${W:?}"
  [ -n "$out" ] && { echo "== $n"; echo "$out"; }
done
echo "SWALLOWED-DONE"

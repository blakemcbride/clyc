#!/bin/bash
# hookerrs.sh [NAME ...]: load the Clyc side of the step and scenario tests
# (every tools/tests/*-clyc.lisp, or the ones named) with
# *debug-after-addings?* set, and print for each the errors that its
# #$afterAdding and #$afterRemoving hooks signalled. Without the switch such
# an error is swallowed and the rest of the hook is silently skipped, so a
# broken hook passes every other test. Needs no server. About 15 s a test on
# a frozen image.
T=$(cd "$(dirname "$0")" && pwd)
. "$T/freeze.sh"
if [ -n "$1" ]; then list="$*"; else list=$(cd $T && ls *-clyc.lisp | sed 's/-clyc.lisp$//'); fi
for n in $list; do
  W=$(mktemp /tmp/clyc-hookerrs.XXXXXX.lisp)
  printf '(in-package :clyc)\n(setf *debug-after-addings?* t)\n(load "%s/%s-clyc.lisp")\n' "$T" "$n" > $W
  out=$("$T/../run-forms.sh" $W 900 400 2>&1 | grep -a 'ERROR' | sed 's/#<[^>]*>/#<..>/g; s/[0-9][0-9][0-9][0-9]*/N/g' | sort | uniq -c | sort -rn | head -4)
  [ -n "$out" ] && printf '%s\n%s\n' "== $n" "$out"
  rm -f "${W:?}"
done
echo HOOKERRS-DONE

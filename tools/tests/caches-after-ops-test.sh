#!/bin/bash
# caches-after-ops-test.sh: the cache checks (the arity, rule and defn
# tables, the argument-type cache, the somewhere cache, the SBHL graph and
# the SBHL caches) run again after a run of the wider kernel operations:
# merges of function terms and of constants, renames, edits, added arguments,
# kills of microtheories and constants, recreates. Each check compares a cache
# with what it stands for, so it shows whether those operations keep the
# caches up. Needs no server. Prints one line a check; 0 differences is the
# pass. Then newfacts-check.lisp: every assertion the operations made is found
# by its formula and indexed under its terms, and the KB has no assertion
# without an argument (beyond the 5 of the dump) and no dead support. About 6
# minutes.
T=$(cd "$(dirname "$0")" && pwd); W=$(mktemp -d /tmp/clyc-cachesops.XXXXXX)
{ echo '(in-package :clyc)'
  echo '(defparameter *first-new-id* (id-index-next-id *assertion-from-id*))'
  head -30 $T/nartmerge1-cforms.txt; sed -n '1,5p;7,16p' $T/nartmerge2-cforms.txt
  head -10 $T/renamesweep1-cforms.txt; head -10 $T/editsweep3-cforms.txt
  head -8 $T/argsweep1-cforms.txt; head -12 $T/mtkill1-cforms.txt
  head -20 $T/mergesweep3-cforms.txt; head -12 $T/killsweep6-cforms.txt
  head -10 $T/recreatesweep1-cforms.txt
} > $W/prelude.lisp
for c in kbcaches atcache somewhere sbhlgraph sbhlcache; do
  cat $W/prelude.lisp $T/$c-check.lisp > $W/run.lisp
  out=$($T/../run-forms.sh $W/run.lisp 1500 600 2>&1 | grep -a '^(:CACHED-ONLY\|^(:BOTH-NON-FORT\|^(:WRONG\|^(:DIFFERS\|^(:TOTAL\|ERROR' | cut -c1-300)
  total=$(echo "$out" | grep -a '^(:TOTAL' | tail -1 | sed 's/^(:TOTAL \([0-9]*\) \([0-9]*\)).*/\1 compared, \2 differences/')
  echo "$out" | grep -a -v '^(:TOTAL' | head -6
  printf 'CACHESOPS %-10s %s\n' $c "${total:-no result}"
done
cat $W/prelude.lisp $T/newfacts-check.lisp > $W/run.lisp
$T/../run-forms.sh $W/run.lisp 1500 100000 2>&1 | grep -a '^NEWFACTS\|^TMSCHK\|^SAMPLE (:\(MISS\|UNINDEXED\|ERROR\|BADSUP\)' | cut -c1-300 | sed 's/^/CACHESOPS /'
rm -f "${W:?}"/prelude.lisp "${W:?}"/run.lisp; rmdir "${W:?}"

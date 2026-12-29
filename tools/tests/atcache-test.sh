#!/bin/bash
# atcache-test.sh: the argument-type cache against the index, as loaded and
# through a run of asserts, unasserts and kills (atcache-check.lisp). No
# server. Prints the lines that differ and ATCACHE entries differences; 0
# differences is the pass. About 40 s.
T=$(cd "$(dirname "$0")" && pwd)
$T/../run-forms.sh $T/atcache-check.lisp 900 700 2>&1 | grep -a '^(:DIFFERS\|^(:TOTAL\|ERROR\|^(:[-A-Z0-9]* NIL)' | sed 's/^(:TOTAL \([0-9]*\) \([0-9]*\)).*/ATCACHE \1 entries compared, \2 differences/'

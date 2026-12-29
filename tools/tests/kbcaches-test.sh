#!/bin/bash
# kbcaches-test.sh: the arity tables, the rule set and the defns tables
# against the KB, as loaded and through asserts, unasserts and kills
# (kbcaches-check.lisp). No server. Prints the lines that differ and
# KBCACHES entries differences; 0 differences is the pass. About 30 s.
T=$(cd "$(dirname "$0")" && pwd)
$T/../run-forms.sh $T/kbcaches-check.lisp 900 600 2>&1 | grep -a '^(:CACHED-ONLY\|^(:BOTH-NON-FORT\|^(:WRONG\|^(:TOTAL\|ERROR\|^(:A[0-9]* .*NIL' | sed 's/^(:TOTAL \([0-9]*\) \([0-9]*\)).*/KBCACHES \1 entries compared, \2 differences/'

#!/bin/bash
# somewhere-test.sh: the somewhere cache against the index, through a run of
# asserts, unasserts and kills (somewhere-check.lisp). No server. Prints the
# lines that differ and SOMEWHERE sets differences; 0 differences is the
# pass. About 20 s.
T=$(cd "$(dirname "$0")" && pwd)
$T/../run-forms.sh $T/somewhere-check.lisp 600 600 2>&1 | grep -a '^(:DIFFERS\|^(:TOTAL\|ERROR\|^(:[-A-Z0-9]* NIL)' | sed 's/^(:TOTAL \([0-9]*\) \([0-9]*\)).*/SOMEWHERE \1 sets compared, \2 differences/'

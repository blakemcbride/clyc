#!/bin/bash
# sbhlgraph-test.sh: the SBHL graphs against the assertions they are built
# from, for a sample of the KB as loaded and for new terms through a run of
# asserts, unasserts and kills (sbhlgraph-check.lisp). No server. Prints the
# lines that differ and SBHLGRAPH comparisons differences; 0 differences is
# the pass. About 30 s.
T=$(cd "$(dirname "$0")" && pwd)
$T/../run-forms.sh $T/sbhlgraph-check.lisp 900 700 2>&1 | grep -a '^(:DIFFERS\|^(:TOTAL\|ERROR\|^(:[-A-Z0-9]* NIL)' | sed 's/^(:TOTAL \([0-9]*\) \([0-9]*\)).*/SBHLGRAPH \1 comparisons, \2 differences/'

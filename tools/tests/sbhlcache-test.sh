#!/bin/bash
# sbhlcache-test.sh: the SBHL caches against the graph search they stand for,
# through a run of asserts, unasserts and kills (sbhlcache-check.lisp). No
# server. Prints the lines that differ and SBHLCACHE questions differences;
# 0 differences is the pass. About 40 s.
T=$(cd "$(dirname "$0")" && pwd)
$T/../run-forms.sh $T/sbhlcache-check.lisp 600 500 2>&1 | grep -a '^(:DIFFERS\|^(:REFUSED\|^(:TOTAL\|ERROR' | sed 's/^(:TOTAL \([0-9]*\) \([0-9]*\)).*/SBHLCACHE \1 questions, \2 differences/'

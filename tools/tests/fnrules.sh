#!/bin/bash
# fnrules.sh: rules with a function term that has a variable in it (see
# fnrules.lisp): assert two, ask them closed, open and chained. No server.
# Expect answers 1, 1, 0, 8, 1, 1 and the NART count unchanged but for one.
C=/home/blake/Backup/Cyc
$C/clyc/tools/run-forms.sh $C/clyc/tools/tests/fnrules.lisp 300 300 2>&1 | grep -a '^Q \|=> \|NARTS\|ERROR'

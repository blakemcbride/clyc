#!/bin/bash
# sweep.sh: two checks that need no server. First about 1,100 questions made
# from asserted facts, each in the microtheory of its fact with one argument
# open, whose asserted answer must come back (sweep.lisp); then about 700
# stored facts asked as closed questions, which must be true (closed.lisp).
# Prints the totals and the failures. About twenty minutes.
C=/home/blake/Backup/Cyc
$C/clyc/tools/run-forms.sh $C/clyc/tools/tests/sweep.lisp 1600 100000 2>&1 | grep -a '^SWEEP\|^ERR\|^MISS' | cut -c1-240
$C/clyc/tools/run-forms.sh $C/clyc/tools/tests/closed.lisp 1600 100000 2>&1 | grep -a '^CLOSED\|^ERR\|^MISS' | cut -c1-240

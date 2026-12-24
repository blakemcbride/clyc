#!/bin/bash
# logic-sweep.sh: about 300 stored facts, each asked in its own microtheory
# inside thirteen logical forms (not, not not, thereExists, and, or,
# knownSentence, unknownSentence, assertedSentence, ist, equals, different);
# each form has an answer it must give (logic-sweep.lisp). No server needed.
C=/home/blake/Backup/Cyc
$C/clyc/tools/run-forms.sh $C/clyc/tools/tests/logic-sweep.lisp 2400 100000 2>&1 | grep -a '^LOGIC\|^KIND\|^ERR\|^MISS' | cut -c1-260

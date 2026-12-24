#!/bin/bash
# joins-sweep.sh: ask about 155 two-part questions built from pairs of stored
# facts that share a term, and report those that do not return it (see
# joins-sweep.lisp). No server is needed. About five minutes.
C=/home/blake/Backup/Cyc
$C/clyc/tools/run-forms.sh $C/clyc/tools/tests/joins-sweep.lisp 2600 100000 2>&1 | grep -a '^JOINS\|^ERR\|^MISS' | cut -c1-240

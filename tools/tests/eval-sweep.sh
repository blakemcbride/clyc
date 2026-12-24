#!/bin/bash
# eval-sweep.sh: apply every evaluatable function to generic and ill-typed
# arguments and report any call that signals an error (see eval-sweep.lisp).
# No server is needed.
C=/home/blake/Backup/Cyc
$C/clyc/tools/run-forms.sh $C/clyc/tools/tests/eval-sweep.lisp 2900 100000 2>&1 | grep -a '^FUNCTIONS\|^ASKED\|^ERR' | sort -u | cut -c1-300

#!/bin/bash
# props-sweep.sh: ask six questions with every query property set to twenty
# sensible and senseless values and report any that signal an error (see
# props-sweep.lisp). No server is needed.
C=/home/blake/Backup/Cyc
$C/clyc/tools/run-forms.sh $C/clyc/tools/tests/props-sweep.lisp 5400 100000 2>&1 | grep -a '^ASKED\|^ERR' | sort -u | cut -c1-400

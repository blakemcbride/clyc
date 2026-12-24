#!/bin/bash
# module-sweep.sh: ask generic and malformed questions of every predicate that
# has removal modules of its own and report any that signal an error (see
# module-sweep.lisp). No server is needed. About eight minutes.
C=/home/blake/Backup/Cyc
$C/clyc/tools/run-forms.sh $C/clyc/tools/tests/module-sweep.lisp 2900 100000 2>&1 | grep -a '^ASKED\|^ERR' | sort -u | cut -c1-300

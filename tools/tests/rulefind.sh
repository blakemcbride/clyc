#!/bin/bash
# rulefind.sh: look up every stored rule (and fact with variables) by its own
# EL formula and report those that are not found (see rulefind.lisp). No
# server is needed and the KB is not changed. About two minutes.
C=/home/blake/Backup/Cyc
$C/clyc/tools/run-forms.sh $C/clyc/tools/tests/rulefind.lisp 1600 100000 2>&1 | grep -a '^RULEFIND\|^ERR\|^MISS' | cut -c1-${1:-400}

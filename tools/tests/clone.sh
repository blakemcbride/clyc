#!/bin/bash
# clone.sh: copy about sixty terms fact by fact onto new constants and kill
# the copies again, reporting every fact that is refused or fails and
# anything left behind (see clone.lisp). No server is needed. About eight
# minutes.
C=/home/blake/Backup/Cyc
$C/clyc/tools/run-forms.sh $C/clyc/tools/tests/clone.lisp 2300 100000 2>&1 | grep -a '^CLONE\|^DERIVED\|^UNDERIVED\|^ERR\|^REJPREDS\|^MISS' | cut -c1-900

#!/bin/bash
# refind.sh: look up about 19,500 stored assertions by their own formulas and
# report those that are not found (see refind.lisp). No server is needed and
# the KB is not changed. About three minutes.
C=/home/blake/Backup/Cyc
$C/clyc/tools/run-forms.sh $C/clyc/tools/tests/refind.lisp 1600 100000 2>&1 | grep -a '^REFIND\|^ERR\|^BYPRED\|^MISS' | cut -c1-240

#!/bin/bash
# rules-sweep.sh: apply about 190 of the KB's rules to cases where their
# antecedents hold and report the conclusions that are not proved (see
# rules-sweep.lisp). No server is needed. About fifteen minutes.
C=/home/blake/Backup/Cyc
$C/clyc/tools/run-forms.sh $C/clyc/tools/tests/rules-sweep.lisp 2600 100000 2>&1 | grep -a '^RULES\|^ERR\|^MISS' | cut -c1-240

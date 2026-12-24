#!/bin/bash
# forward-sweep.sh: for each rule of the KB that has drawn conclusions, remove
# and re-assert a fact one of them rests on and check that the conclusion is
# drawn again (forward-sweep.lisp). No server needed.
C=/home/blake/Backup/Cyc
$C/clyc/tools/run-forms.sh $C/clyc/tools/tests/forward-sweep.lisp 2600 100000 2>&1 | grep -a '^FORWARD\|^BIG\|^ERR\|^LOST' | cut -c1-700

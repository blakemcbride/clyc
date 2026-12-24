#!/bin/bash
# roundtrip.sh: remove and re-assert about 220 facts, up to three of each
# predicate, and report every step that fails (see roundtrip.lisp). No server
# is needed. About ten minutes.
C=/home/blake/Backup/Cyc
$C/clyc/tools/run-forms.sh $C/clyc/tools/tests/roundtrip.lisp 1600 100000 2>&1 | grep -a '^ROUND\|^CONCLUSIONS\|^LOST\|^ERR\|^FAIL' | cut -c1-700

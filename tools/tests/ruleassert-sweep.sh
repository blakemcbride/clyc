#!/bin/bash
# ruleassert-sweep.sh: assert, use and remove about thirty shapes of rule for
# pairs of predicates and report any step that signals an error (see
# ruleassert-sweep.lisp). No server is needed.
C=/home/blake/Backup/Cyc
$C/clyc/tools/run-forms.sh $C/clyc/tools/tests/ruleassert-sweep.lisp 3400 100000 2>&1 | grep -a '^RULEASSERT\|^ERR\|^STUCK\|^LEFT' | sort -u | cut -c1-400

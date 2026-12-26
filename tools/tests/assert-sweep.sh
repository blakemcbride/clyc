#!/bin/bash
# assert-sweep.sh: assert and remove generic and ill-typed sentences for about
# 250 predicates and report any that signal an error (see assert-sweep.lisp).
# No server is needed.
C=/home/blake/Backup/Cyc
$C/clyc/tools/run-forms.sh $C/clyc/tools/tests/assert-sweep.lisp 2900 100000 2>&1 | grep -a '^ASSERT\|^ERR\|^STUCK\|^LEFT\|^LOST\|^SLOW' | sort -u | cut -c1-330

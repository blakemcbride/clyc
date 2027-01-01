#!/bin/bash
cd /home/blake/Backup/Cyc/clyc/tools/tests
. ./freeze.sh
# every comparison with the server runs with Clyc's extensions off: say so
: > /tmp/clyc-empty.$USER.lisp; ../run-forms.sh /tmp/clyc-empty.$USER.lisp 200 200 2>&1 | grep -a '^;;; Clyc extensions' | sed 's/^;;; /== /'
# all.sh: the full regression.  all.sh sweeps NAME ...: only those self-checks.
if [ "$1" = sweeps ]; then shift; list="$*"; else
# The group run writes to a file as it goes, so that a run that is stopped or
# runs out of its time still leaves its scores (2027-01-01: all109 ran over
# 150 minutes beside other work and its output, held in a pipe, was lost).
timeout 21600 ./run-all.sh > gen/run-all-live.out 2>&1; tail -1200 gen/run-all-live.out
list="sweep roundtrip refind rulefind rules-sweep clone joins-sweep logic-sweep api-sweep forward-sweep module-sweep eval-sweep assert-sweep api-ill-sweep logic2-sweep ruleassert-sweep"; fi
for s in $list; do echo "== $s"; timeout 2700 ./$s.sh 2>&1 | grep -a '^SWEEP\|^FORWARD\|^CONCLUSIONS\|^CLOSED\|^ROUND\|^REFIND\|^RULEFIND\|^RULES\|^CLONE\|^DERIVED\|^UNDERIVED\|^JOINS\|^LOGIC\|^API\|^ASKED\|^RULEASSERT\|^ASSERT\|^FUNCTIONS\|^LOST\|^STUCK\|^ERR\|^KIND' | cut -c1-200; done
[ -n "$1" ] && exit
./fnrules.sh | grep '=>\|NARTS\|ERROR'
echo "== journal-test"; timeout 3000 /home/blake/Backup/Cyc/clyc/tools/tests/journal-test.sh 2>&1 | cut -c1-200

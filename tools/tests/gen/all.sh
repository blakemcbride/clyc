#!/bin/bash
cd /home/blake/Backup/Cyc/clyc/tools/tests
timeout 6000 ./run-all.sh 2>&1 | tail -300
for s in sweep roundtrip refind rules-sweep clone joins-sweep logic-sweep api-sweep forward-sweep module-sweep eval-sweep assert-sweep api-ill-sweep logic2-sweep ruleassert-sweep; do echo "== $s"; timeout 2700 ./$s.sh 2>&1 | grep -a '^SWEEP\|^FORWARD\|^CONCLUSIONS\|^CLOSED\|^ROUND\|^REFIND\|^RULES\|^CLONE\|^DERIVED\|^UNDERIVED\|^JOINS\|^LOGIC\|^API\|^ASKED\|^RULEASSERT\|^ASSERT\|^FUNCTIONS\|^LOST\|^STUCK\|^ERR\|^KIND' | cut -c1-200; done
./fnrules.sh | grep '=>\|NARTS\|ERROR'
echo "== journal-test"; timeout 3000 /home/blake/Backup/Cyc/clyc/tools/tests/journal-test.sh 2>&1 | cut -c1-200

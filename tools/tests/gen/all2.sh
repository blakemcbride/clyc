#!/bin/bash
cd /home/blake/Backup/Cyc/clyc/tools/tests
for s in sweep roundtrip refind rules-sweep clone; do echo "== $s"; timeout 2700 ./$s.sh 2>&1 | grep -a '^SWEEP\|^CLOSED\|^ROUND\|^REFIND\|^RULES\|^CLONE\|^ERR' | cut -c1-200; done
./fnrules.sh | grep '=>\|NARTS\|ERROR'

#!/bin/bash
# browser-index-test.sh: the whole index of 45 terms, count by count, against
# the OpenCyc 4.0 browser. browser-index-server.txt holds what the server's
# legacy index frame (cg?cb-legacy-index-frame&cID) shows for each term: one
# line for each link with its count (NAME kind keys count; a constant is c
# and its id, a function term nart and its id). Clyc's /index?c=NAME&out=text
# gives the same lines for its own index, and every server line must be
# there with the same count. Needs no server; base port 3730; the KB and
# journal are scratch. Prints the lines that differ and BROWSERINDEX n of m.
top=$(cd "$(dirname "$0")/../../.." && pwd); T=$top/clyc/tools/tests; base=${1:-3730}; port=$((base+2)); U=http://localhost:$port
W=$(mktemp -d /tmp/clyc-browseridx.XXXXXX)
(sleep 280 | CLYC_WORLD=$W/none.core CLYC_JOURNAL=$W/journal.lisp timeout 290 "$top/clyc/tools/clyc.sh" --no-extensions --browser=$base > $W/log 2>&1) &
for i in $(seq 1 90); do curl -s -o /dev/null $U/ && break; sleep 2; done
for name in $(cut -d' ' -f1 "$T/browser-index-server.txt" | sort -u); do
  curl -s -m 120 "$U/index?c=$name&out=text" | sed "s/^/$name /" >> $W/clyc.txt
done
python3 -I - "$T/browser-index-server.txt" $W/clyc.txt <<'PY'
import sys
def load(path):
    table={}
    for line in open(path, errors='replace'):
        parts=line.split()
        if len(parts)>=3: table[tuple(parts[:-1])]=parts[-1]
    return table
server=load(sys.argv[1]); clyc=load(sys.argv[2]); ok=0
for key,count in server.items():
    if clyc.get(key)==count: ok+=1
    else: print('BROWSERINDEX differs:', ' '.join(key), 'server', count, 'clyc', clyc.get(key))
print('BROWSERINDEX %d of %d'%(ok,len(server)))
PY
pid=$(ss -ltnpH "sport = :$port" 2>/dev/null | grep -o 'pid=[0-9]*' | head -1 | cut -d= -f2); [ -n "$pid" ] && kill "$pid"; sleep 2
pkill -P $$ sleep 2>/dev/null
rm -f "${W:?}"/journal.lisp "${W:?}"/none.core "${W:?}"/log "${W:?}"/clyc.txt; rmdir "${W:?}" 2>/dev/null

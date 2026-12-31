#!/bin/bash
# browser-lq-test.sh: literal queries, answer by answer, against the OpenCyc
# 4.0 browser. In the server's index frame each predicate of a term has a "+"
# link (cg?cb-lq&cTERM&ARG&cPRED[&cMT]) that asks for the other arguments of
# the predicate with the term in that place, in every microtheory or in one.
# browser-lq-server.txt holds what the server answered for the links of 45
# terms (NAME term arg pred mt-or-- count, then the answers: a constant as c
# and its id, anything else as x; "multi" when there are two or more
# variables). Clyc's /lq?t=&arg=&p=&mt= asks the same without rules, and the
# count and the answers must be the same. Needs no server; base port 3740;
# the KB and journal are scratch. Prints the lines that differ and
# BROWSERLQ n of m.
top=$(cd "$(dirname "$0")/../../.." && pwd); T=$top/clyc/tools/tests; base=${1:-3740}; port=$((base+2)); U=http://localhost:$port
W=$(mktemp -d /tmp/clyc-browserlq.XXXXXX)
(sleep 900 | CLYC_WORLD=$W/none.core CLYC_JOURNAL=$W/journal.lisp timeout 910 "$top/clyc/tools/clyc.sh" --no-extensions --browser=$base > $W/log 2>&1) &
for i in $(seq 1 90); do curl -s -o /dev/null $U/ && break; sleep 2; done
while read name t arg p mt rest; do
  url="$U/lq?t=$t&arg=$arg&p=$p"; [ "$mt" != "-" ] && url="$url&mt=$mt"
  { echo "== $name $t $arg $p $mt"; curl -s -m 100 "$url"; } >> $W/clyc.txt
done < "$T/browser-lq-server.txt"
python3 -I - "$T/browser-lq-server.txt" $W/clyc.txt <<'PY'
import sys
clyc={}; key=None
for line in open(sys.argv[2], errors='replace'):
    line=line.rstrip('\n')
    if line.startswith('== '):
        key=tuple(line.split()[1:]); clyc[key]=[]
    elif key is not None:
        clyc[key].append(line)
ok=0; n=0
for line in open(sys.argv[1]):
    parts=line.split()
    if len(parts)<6: continue
    n+=1
    key=tuple(parts[:5]); count=int(parts[5]); answers=parts[6:]
    got=clyc.get(key,[])
    if len(got)<2 or not got[1].isdigit():
        print('BROWSERLQ no answer from Clyc:', ' '.join(key), (got[0][:80] if got else '')); continue
    gcount=int(got[1]); gkeys=sorted(a.split()[0] for a in got[2:] if a.strip())
    if answers==['multi']:
        same=(gcount==count)
    else:
        same=(gcount==count and gkeys==sorted(answers))
    if same: ok+=1
    else:
        names={a.split()[0]:' '.join(a.split()[1:]) for a in got[2:] if a.strip()}
        extra=[names.get(k,k) for k in gkeys if k!='x' and k not in answers]
        missing=[k for k in answers if k!='x' and k not in gkeys]
        print('BROWSERLQ differs:', ' '.join(key), got[0][:70], 'server', count, 'clyc', gcount,
              'only-clyc', extra[:6], 'only-server', missing[:6])
print('BROWSERLQ %d of %d'%(ok,n))
PY
pid=$(ss -ltnpH "sport = :$port" 2>/dev/null | grep -o 'pid=[0-9]*' | head -1 | cut -d= -f2); [ -n "$pid" ] && kill "$pid"; sleep 2
pkill -P $$ sleep 2>/dev/null
rm -f "${W:?}"/journal.lisp "${W:?}"/none.core "${W:?}"/log "${W:?}"/clyc.txt; rmdir "${W:?}" 2>/dev/null

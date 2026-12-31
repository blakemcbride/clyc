#!/bin/bash
# sksiext-test.sh: the :sksi extension (larkc-cycl/clyc-sksi.lisp): questions
# answered from tables outside the KB. gen/mksksiext.py writes two CSV files,
# the forms that describe them in the KB's SKSI vocabulary and attach them,
# and the answer each question must have, worked out there from the tables
# and not by Clyc. Needs no server (the OpenCyc server has no SKSI). Prints
# the lines that differ and SKSIEXT n of m.
T=$(cd "$(dirname "$0")" && pwd); W=$(mktemp -d /tmp/clyc-sksiext.XXXXXX)
python3 -I "$T/gen/mksksiext.py" $W > /dev/null || exit 1
CLYC_EXTENSIONS=sksi "$T/../run-forms.sh" $W/sksiext.lisp 600 2>&1 | grep -a '^SK ' > $W/got
paste -d'\n' $W/sksiext.expected $W/got 2>/dev/null > /dev/null
python3 -I - $W/sksiext.expected $W/got <<'PY'
import sys
exp=[l.rstrip('\n') for l in open(sys.argv[1])]; got={}
extra=[]
for l in open(sys.argv[2], errors='replace'):
    p=l.rstrip('\n').split(' ',2)
    if len(p)>=2 and p[1]=='assert-failed': extra.append(l.rstrip()); continue
    if len(p)>=2: got[p[1]]=p[2] if len(p)>2 else ''
ok=0
for l in exp:
    p=l.split(' ',2); want=p[2] if len(p)>2 else ''
    if got.get(p[1])==want: ok+=1
    else: print('SKSIEXT differs: %s wanted %s got %s'%(p[1], want[:120], str(got.get(p[1]))[:160]))
for l in extra: print('SKSIEXT', l[:200])
print('SKSIEXT %d of %d'%(ok,len(exp)))
PY
rm -f "${W:?}"/people.csv "${W:?}"/cities.csv "${W:?}"/sksiext.lisp "${W:?}"/sksiext.expected "${W:?}"/got; rmdir "${W:?}" 2>/dev/null

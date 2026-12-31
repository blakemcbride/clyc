#!/bin/bash
# sksiext-test.sh: the :sksi extension (larkc-cycl/clyc-sksi.lisp): questions
# answered from tables outside the KB. gen/mksksiext.py writes two CSV files,
# the forms that describe them in the KB's SKSI vocabulary and attach them,
# and the answer each question must have, worked out there from the tables
# and not by Clyc. Needs no server (the OpenCyc server has no SKSI). Prints
# the lines that differ and SKSIEXT n of m.
T=$(cd "$(dirname "$0")" && pwd); W=$(mktemp -d /tmp/clyc-sksiext.XXXXXX)
python3 -I "$T/gen/mksksiext.py" $W > /dev/null || exit 1
CLYC_EXTENSIONS=sksi "$T/../run-forms.sh" $W/sksiext.lisp 600 4000 2>&1 | grep -a '^SK \|^SKSQL ' > $W/got
paste -d'\n' $W/sksiext.expected $W/got 2>/dev/null > /dev/null
python3 -I - $W/sksiext.expected $W/got $W/people.json <<'PY'
import sys, json, sqlite3
exp=[l.rstrip('\n') for l in open(sys.argv[1])]; got={}
extra=[]
# the SQL Clyc writes is run in SQLite on the same table (the test starts
# SQLite; Clyc does not) and must give the number of rows worked out apart
db=sqlite3.connect(':memory:'); db.execute('CREATE TABLE "people" ("id", "name", "age", "city", "salary")')
db.executemany('INSERT INTO "people" VALUES (?,?,?,?,?)', json.load(open(sys.argv[3])))
sqls=[]
for l in open(sys.argv[2], errors='replace'):
    if l.startswith('SKSQL '):
        p=l.rstrip('\n').split(' ',2); sqls.append((int(p[1]), p[2])); continue
    p=l.rstrip('\n').split(' ',2)
    if len(p)>=2 and p[1]=='assert-failed': extra.append(l.rstrip()); continue
    if len(p)>=2: got[p[1]]=p[2] if len(p)>2 else ''
ok=0
for l in exp:
    p=l.split(' ',2); want=p[2] if len(p)>2 else ''
    if got.get(p[1])==want: ok+=1
    else: print('SKSIEXT differs: %s wanted %s got %s'%(p[1], want[:120], str(got.get(p[1]))[:160]))
for l in extra: print('SKSIEXT', l[:200])
sqlok=0
for want, text in sqls:
    try: n=len(db.execute(text).fetchall())
    except Exception as e: n='error %s' % e
    if n==want: sqlok+=1
    else: print('SKSIEXT differs: SQL %s wanted %d rows got %s'%(text[:150], want, n))
if len(sqls)!=10: print('SKSIEXT differs: %d SQL statements, wanted 10'%len(sqls))
print('SKSIEXT %d of %d'%(ok+sqlok,len(exp)+10))
PY
rm -f "${W:?}"/triples.nt "${W:?}"/triples.csv "${W:?}"/people.json "${W:?}"/people.csv "${W:?}"/cities.csv "${W:?}"/sksiext.lisp "${W:?}"/sksiext.expected "${W:?}"/got; rmdir "${W:?}" 2>/dev/null

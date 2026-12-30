#!/bin/bash
# dump-damaged-test.sh: LOAD-KB on a KB dump that is incomplete or damaged.
# Makes directories of links to the real dump, each with one thing wrong:
# every file read through an index missing, cut to half and empty, its index
# missing and two bytes short; every file read whole missing; no directory
# at all. CLYC-VERIFY-KB-DUMP (the check LOAD-KB makes first) must refuse
# each with a KB-DUMP-ERROR that says what is wrong, and accept the whole
# dump. Then two real starts: LOAD-KB on a dump whose constant-shell.cfasl
# has 32 bytes changed must stop with a KB-DUMP-ERROR (the check cannot see
# that damage), and clyc.sh on a dump with a file missing must say so and
# not start. Needs no server. Prints the cases that fail and DUMPDAMAGED n of m.
T=$(cd "$(dirname "$0")" && pwd); top=$(cd "$T/../../.." && pwd)
O=${CLYC_KB:-$top/opencyc-4.0/server/cyc/run/units/5022/}; O=${O%/}
W=$(mktemp -d /tmp/clyc-dumpdamaged.XXXXXX)
links() { mkdir "$W/$1"; for f in "$O"/*; do ln -s "$f" "$W/$1/$(basename "$f")"; done; }
: > $W/cases.txt
links whole; echo "$W/whole/|whole" >> $W/cases.txt
echo "$W/no-such-directory/|no such directory" >> $W/cases.txt
for name in assertion deduction indices kb-hl-support nat-indices unrepresented-term-indices nart-hl-formula sbhl-module-graphs; do
  links $name-missing; rm "$W/$name-missing/$name.cfasl"; echo "$W/$name-missing/|missing: $name.cfasl" >> $W/cases.txt
  links $name-noindex; rm "$W/$name-noindex/$name-index.cfasl"; echo "$W/$name-noindex/|missing: $name-index.cfasl" >> $W/cases.txt
  links $name-half; rm "$W/$name-half/$name.cfasl"; head -c $(( $(stat -c %s "$O/$name.cfasl") / 2 )) "$O/$name.cfasl" > "$W/$name-half/$name.cfasl"; echo "$W/$name-half/|$name.cfasl is cut short" >> $W/cases.txt
  links $name-empty; rm "$W/$name-empty/$name.cfasl"; : > "$W/$name-empty/$name.cfasl"; echo "$W/$name-empty/|empty: $name.cfasl" >> $W/cases.txt
  links $name-shortindex; rm "$W/$name-shortindex/$name-index.cfasl"; head -c $(( $(stat -c %s "$O/$name-index.cfasl") - 2 )) "$O/$name-index.cfasl" > "$W/$name-shortindex/$name-index.cfasl"; echo "$W/$name-shortindex/|$name-index.cfasl is cut short" >> $W/cases.txt
done
for name in special constant-shell clause-struc misc sbhl-modules sbhl-cache bookkeeping-assertions bookkeeping-indices assertion-indices auxiliary-indices arity-cache defns-cache somewhere-cache unrepresented-terms kb-hl-support-indexing rule-set cardinality-estimates arg-type-cache; do
  links $name-missing; rm "$W/$name-missing/$name.cfasl"; echo "$W/$name-missing/|missing: $name.cfasl" >> $W/cases.txt
done
n=$(wc -l < $W/cases.txt); n=$((n+3))
DD_CASES=$W/cases.txt $T/../run-forms.sh $T/dump-damaged.lisp 300 400 > $W/out.txt 2>&1
ok=$(grep -a -c '^(:DD ok ' $W/out.txt)
grep -a '^(:DD FAIL' $W/out.txt | cut -c1-300
# a real load of a dump with bytes changed inside a file
links bytes; rm "$W/bytes/constant-shell.cfasl"
python3 - "$O/constant-shell.cfasl" "$W/bytes/constant-shell.cfasl" <<'P'
import sys, random
data = bytearray(open(sys.argv[1], 'rb').read()); rng = random.Random(7); start = len(data) // 3
for i in range(start, start + 32): data[i] = rng.randrange(256)
open(sys.argv[2], 'wb').write(bytes(data))
P
echo '(print (list :after-load (constant-count)))' > $W/after.lisp
CLYC_KB=$W/bytes/ $T/../run-forms.sh $W/after.lisp 300 400 > $W/bytes.txt 2>&1
if grep -a -q 'load-kb stopped: The KB dump in .* cannot be loaded: it is damaged' $W/bytes.txt; then ok=$((ok+1)); else echo "DUMPDAMAGED bytes changed in constant-shell.cfasl: $(grep -a 'load-kb stopped\|:AFTER-LOAD' $W/bytes.txt | head -2 | tr '\n' ' ' | cut -c1-250)"; fi
# clyc.sh on a dump with a file missing: it says so and does not start
CLYC_KB=$W/indices-missing/ CLYC_JOURNAL=$W/journal.lisp CLYC_WORLD=$W/none.core timeout 200 "$T/../clyc.sh" --no-extensions < /dev/null > $W/start.txt 2>&1; rc=$?
if grep -a -q 'incomplete (missing: indices.cfasl)' $W/start.txt && grep -a -q 'Clyc was not started' $W/start.txt; then ok=$((ok+1)); else echo "DUMPDAMAGED clyc.sh on an incomplete dump: $(tail -3 $W/start.txt | tr '\n' ' ' | cut -c1-250)"; fi
if [ $rc = 1 ] && ! grep -a -q 'KB loaded' $W/start.txt; then ok=$((ok+1)); else echo "DUMPDAMAGED clyc.sh on an incomplete dump ended with code $rc"; fi
echo "DUMPDAMAGED $ok of $n"
find "${W:?}" -type l -delete; find "${W:?}" -type f -delete; find "${W:?}" -mindepth 1 -type d -delete; rmdir "${W:?}"

#!/bin/bash
# dumpkb-test.sh: DUMP-KB (larkc-cycl/kb-dump-writer.lisp), the writer of the
# KB dump directory that LOAD-KB reads.
#   1. dumpkb-a.lisp changes the KB so that ids have holes, reports its state,
#      writes a dump and the text export of every assertion.
#   2. dumpkb-b.lisp runs on the KB loaded from that dump: the report must be
#      the same line, and the text export the same file but for its heading
#      (every assertion, in the same order). It then changes the loaded KB
#      and writes a second dump.
#   3. dumpkb-c.lisp runs on the KB loaded from the second dump: its report
#      must be the one step 2 printed after its changes.
# Prints the differences and a count of checks passed.
T=$(cd "$(dirname "$0")" && pwd); W=$(mktemp -d /tmp/clyc-dumpkb.XXXXXX); mkdir $W/dump $W/dump2; ok=0
export DUMPKB_DIR=$W
f() { grep -a '^(:' | sed 's/ *$//'; }
$T/../run-forms.sh $T/dumpkb-a.lisp 600 100000 2>&1 | f > $W/a.txt
CLYC_KB=$W/dump/ $T/../run-forms.sh $T/dumpkb-b.lisp 600 100000 2>&1 | f > $W/b.txt
CLYC_KB=$W/dump2/ $T/../run-forms.sh $T/dumpkb-c.lisp 600 100000 2>&1 | f > $W/c.txt
check() { if [ "$2" = "$3" ] && [ -n "$2" ]; then ok=$((ok+1)); else echo "DIFFERS $1"; printf '%s\n%s\n' "$2" "$3" | cut -c1-400; fi; }
check "state before the dump and after loading it" "$(grep '^(:STATE' $W/a.txt)" "$(grep '^(:STATE' $W/b.txt)"
check "text export before and after" "$(tail -n +3 $W/before.lisp | md5sum)" "$(tail -n +3 $W/after.lisp | md5sum)"
check "export count" "$(grep '^(:EXPORT' $W/a.txt)" "$(grep '^(:EXPORT' $W/b.txt)"
check "state after the changes and after loading the second dump" "$(grep '^(:FINAL' $W/b.txt)" "$(grep '^(:FINAL' $W/c.txt)"
check "the term made on the loaded KB" "$(grep '^(:NEW' $W/b.txt)" "$(grep '^(:NEW' $W/c.txt)"
grep -q '^(:DUMP (' $W/a.txt && grep -q '^(:DUMP2 (' $W/b.txt && ok=$((ok+1)) || echo "DIFFERS a dump was not written"
grep -q ':Q (((?A . #\$ClycDkC2) (?B . #\$ClycDkC1))' $W/b.txt && ok=$((ok+1)) || echo "DIFFERS the conclusion of the forward rule is not in the loaded KB"
echo "DUMPKB $ok of 7 ($(du -sh $W/dump | cut -f1) written)"
find "${W:?}" -type f -delete; rmdir "${W:?}"/dump "${W:?}"/dump2 "${W:?}"

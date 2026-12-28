#!/bin/bash
# browser-sweep.sh [BASE]: start Clyc with the KB browser on 127.0.0.1:BASE+2
# (BASE defaults to 3720) and fetch the pages of about 1,400 terms and
# assertions spread over the KB: every page must come back with status 200.
# Prints the pages that do not, and a count. Needs no server; about five
# minutes. Nothing may be listening on the port already.
top=$(cd "$(dirname "$0")/../../.." && pwd); base=${1:-3720}; port=$((base+2)); U=http://localhost:$port
W=$(mktemp -d /tmp/clyc-bsweep.XXXXXX)
(sleep 900 | CLYC_WORLD=$W/none.core CLYC_JOURNAL=$W/journal.lisp timeout 950 "$top/clyc/tools/clyc.sh" --no-extensions --browser=$base > $W/log 2>&1) &
for i in $(seq 1 60); do curl -s -o /dev/null $U/ && break; sleep 2; done
n=0; bad=0
fetch() { n=$((n+1)); got=$(curl -s -m 60 -o $W/page -w '%{http_code}' "$@"); if [ "$got" != 200 ]; then bad=$((bad+1)); echo "FAIL $got $* : $(sed 's/<[^>]*>/ /g' $W/page | tr '\n' ' ' | cut -c1-160)"; fi; }
for id in $(seq 3 97 48200); do fetch "$U/term?n=$id"; done
for name in $(grep -o '^(ke-assert .(#\$isa #\$[A-Za-z0-9-]* ' "$top/opencyc-4.0-kb.lisp" | awk 'NR%700==0{print $3}' | sed 's/#\$//' | head -450); do fetch "$U/term?c=$name"; done
for id in $(seq 11 4001 1889000); do fetch "$U/assertion?id=$id"; done
echo "BROWSER pages $n not-ok $bad"
pid=$(ss -ltnpH "sport = :$port" 2>/dev/null | grep -o 'pid=[0-9]*' | head -1 | cut -d= -f2)
[ -n "$pid" ] && kill "$pid" 2>/dev/null
rm -f "${W:?}"/page "${W:?}"/log "${W:?}"/journal.lisp; rmdir "${W:?}" 2>/dev/null

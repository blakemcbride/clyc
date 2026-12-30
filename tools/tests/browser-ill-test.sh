#!/bin/bash
# browser-ill-test.sh: every page of the KB browser with parameter values
# that are not what the page expects: missing, empty, a huge and a negative
# number, a name that is none, odd characters, a long string, text that is no
# sentence. No request may be answered 500 (an error inside Clyc) or not at
# all, and the home page must still come afterwards. Then the edit form is
# posted with the token, each action with ill text in each field. Needs no
# server of Cycorp's; base port 3780; the KB and journal are scratch. Prints the
# requests that fail and BROWSERILL n of m.
top=$(cd "$(dirname "$0")/../../.." && pwd); base=${1:-3780}; port=$((base+2)); U=http://localhost:$port
W=$(mktemp -d /tmp/clyc-browserill.XXXXXX)
(sleep 570 | CLYC_WORLD=$W/none.core CLYC_JOURNAL=$W/journal.lisp timeout 580 "$top/clyc/tools/clyc.sh" --no-extensions --rebuild --browser=$base > $W/log 2>&1) &
for i in $(seq 1 90); do curl -s -o /dev/null $U/ && break; sleep 2; done
long=$(printf 'A%.0s' $(seq 1 3000))
values=("" "0" "-5" "99999999999999999999" "NoSuchTermZz" "Dog" "PlanetMars" "%28%23%24isa+%3FX" "%28" "%29%29" "%22" "%00" "%zz" "a%20b" "<script>" "$long" "%28%23%24isa+%3FX+%23%24Planet%29" "isa" "UniverseDataMt" "3.5" "?X" "%23%24Dog" "%28%23%24JuvenileFn+%23%24Dog%29" "nil" "T")
n=0; ok=0
try() { n=$((n+1)); got=$(curl -s -m 40 -o /dev/null -w '%{http_code}' "$1"); case "$got" in 200|302|303|400|403|404|405|414) ok=$((ok+1));; *) echo "BROWSERILL $got ${1:0:150}";; esac; }
for page in "" all assertion edit gafs hier journal mt query rules search term nosuchpage; do
  try "$U/$page"
  for param in c id n mt q s sentence what arg pred depth max start action name newname why token; do
    for v in "${values[@]}"; do try "$U/$page?$param=$v"; done
  done
  # two parameters at once: a good term with an ill second parameter
  for param in mt what arg pred depth max start id n; do
    for v in "" "-5" "99999999999999999999" "NoSuchTermZz" "%28" "<script>"; do try "$U/$page?c=Dog&$param=$v"; done
  done
done
# The edit form with the token: every action (and one that is none) with ill
# text in each field. These are POSTs on the scratch KB of this run.
token=$(curl -s $U/edit | grep -o 'name=token value="[0-9a-f]*"' | head -1 | sed 's/.*value="//; s/"//')
tryp() { n=$((n+1)); got=$(curl -s -m 40 -o /dev/null -w '%{http_code}' -X POST $U/edit --data-urlencode "token=$token" "$@"); case "$got" in 200|302|303|400|403|404|405|414) ok=$((ok+1));; *) echo "BROWSERILL POST $got $(echo "$@" | cut -c1-150)";; esac; }
pvalues=("" "5" "-5" "(" "))" "\"" "#.(+ 1 2)" "NoSuchTermZz" "#\$NoSuchTermZz" "(#\$isa" "(#\$isa #\$Dog)" "(#\$isa #\$Dog #\$Collection) extra" "has space" "Dog" "#\$Dog" "(#\$JuvenileFn #\$Dog)" "$long" "<script>" "nil" "?X")
for action in assert unassert create kill rename merge bogus ""; do
  tryp --data-urlencode "action=$action"
  for field in sentence mt name newname c; do
    for v in "${pvalues[@]}"; do
      case "$action:$field:$v" in kill:*:Dog|kill:*:'#$Dog'|merge:*:Dog|merge:*:'#$Dog'|rename:*:Dog|rename:*:'#$Dog') continue;; esac
      tryp --data-urlencode "action=$action" --data-urlencode "$field=$v"
    done
  done
done
# No page may give back a script tag from a parameter as it came.
X='<script>alert(1)</script>"'"'"'><b>'
raw() { n=$((n+1)); if curl -s -m 30 "$@" | grep -q -F '<script>alert(1)'; then echo "BROWSERILL unescaped: $(echo "$@" | cut -c1-120)"; else ok=$((ok+1)); fi; }
for page in "" all assertion edit gafs hier journal mt query rules search term nosuchpage; do
  for param in c id n mt q s sentence what arg pred depth max start action name newname why; do raw -G "$U/$page" --data-urlencode "$param=$X"; done
done
for action in assert unassert create kill rename merge bogus; do
  for field in sentence mt name newname; do raw -X POST $U/edit --data-urlencode "token=$token" --data-urlencode "action=$action" --data-urlencode "$field=$X" --data-urlencode "name=$X"; done
done
home=$(curl -s -m 40 -o /dev/null -w '%{http_code}' $U/); [ "$home" = 200 ] || echo "BROWSERILL the home page afterwards: $home"
echo "BROWSERILL $ok of $n"
pid=$(ss -ltnpH "sport = :$port" 2>/dev/null | grep -o 'pid=[0-9]*' | head -1 | cut -d= -f2); [ -n "$pid" ] && kill "$pid"; sleep 3
pkill -P $$ sleep 2>/dev/null
rm -f "${W:?}"/journal.lisp "${W:?}"/none.core "${W:?}"/log; rmdir "${W:?}" 2>/dev/null

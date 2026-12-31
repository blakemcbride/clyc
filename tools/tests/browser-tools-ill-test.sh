#!/bin/bash
# browser-tools-ill-test.sh: the tool pages of the KB browser
# (larkc-cycl/kb-browser-tools.lisp) with parameter values that are not what
# the page expects, as browser-ill-test.sh does for the older pages. No
# request may be answered 500 or not at all, no page may give a script tag
# back as it came, and the home page must still come afterwards. Then the
# forms that change something are posted with the token and ill text. Base
# port 3790; the KB and journal are scratch. Prints the requests that fail and
# BROWSERTOOLSILL n of m. Takes about twelve minutes.
top=$(cd "$(dirname "$0")/../../.." && pwd); base=${1:-3790}; port=$((base+2)); U=http://localhost:$port
W=$(mktemp -d /tmp/clyc-browserill.XXXXXX)
(sleep 1180 | CLYC_WORLD=$W/none.core CLYC_JOURNAL=$W/journal.lisp timeout 1190 "$top/clyc/tools/clyc.sh" --no-extensions --browser=$base > $W/log 2>&1) &
for i in $(seq 1 90); do curl -s -o /dev/null $U/ && break; sleep 2; done
long=$(printf 'A%.0s' $(seq 1 3000))
values=("" "0" "-5" "99999999999999999999" "NoSuchTermZz" "Dog" "%28%23%24isa+%3FX" "%28" "%29%29" "%22" "%00" "%zz" "<script>" "$long" "%28%23%24isa+%3FX+%23%24Planet%29" "isa" "2010-07-21" "ALL")
pages="tools alpha complete history find wff overlap hb inherited chronology when applicable justify recreate options similarity sentence compose hypothesize toe system create similar describe diagnose doc facets inference"
n=0; ok=0
good() { case "$1" in 200|302|303|400|403|404|405|414) return 0;; *) return 1;; esac; }
try() { n=$((n+1)); got=$(curl -s -m 60 -o /dev/null -w '%{http_code}' "$1"); if good "$got"; then ok=$((ok+1)); else echo "BROWSERTOOLSILL $got ${1:0:150}"; fi; }
for page in $pages; do
  try "$U/$page"
  for param in c id n mt q s t date from by kind pred height at op template; do
    for v in "${values[@]}"; do try "$U/$page?$param=$v"; done
  done
  for param in mt pred index height depth inferior start kind; do
    for v in "" "-5" "99999999999999999999" "NoSuchTermZz" "%28" "<script>"; do try "$U/$page?c=Dog&$param=$v"; done
  done
done
token=$(curl -s $U/edit | grep -o 'name=token value="[0-9a-f]*"' | head -1 | sed 's/.*value="//; s/"//')
tryp() { page=$1; shift; n=$((n+1)); got=$(curl -s -m 60 -o /dev/null -w '%{http_code}' -X POST $U/$page --data-urlencode "token=$token" "$@"); if good "$got"; then ok=$((ok+1)); else echo "BROWSERTOOLSILL POST $page $got $(echo "$@" | cut -c1-150)"; fi; }
pvalues=("" "5" "-5" "(" "))" "\"" "#.(+ 1 2)" "NoSuchTermZz" "(#\$isa" "(#\$isa #\$Dog)" "(#\$isa ?X #\$NoSuchTermZz)" "has space" "isa: Dog." "Constant: (" "Constant: Dog. isa" "F: (isa Dog 3)." "Rename: Dog." "$long" "<script>" "nil" "?X" "Truth Value: sideways.")
for page in compose hypothesize toe options history; do
  tryp $page
  for field in text s mt op template tmt var page inline seconds create check; do
    for v in "${pvalues[@]}"; do tryp $page --data-urlencode "$field=$v"; done
  done
done
for action in change reassert blast tms repropagate createunder similar recreate; do
  for field in sentence mt oldsentence oldmt name from kind strength direction a; do
    for v in "" "5" "(" "#.(+ 1 2)" "NoSuchTermZz" "(#\$isa #\$Dog)" "<script>" "$long"; do tryp edit --data-urlencode "action=$action" --data-urlencode "$field=$v"; done
  done
done
X='<script>alert(1)</script>"'"'"'><b>'
raw() { n=$((n+1)); if curl -s -m 60 "$@" | grep -q -F '<script>alert(1)'; then echo "BROWSERTOOLSILL unescaped: $(echo "$@" | cut -c1-120)"; else ok=$((ok+1)); fi; }
for page in $pages; do
  for param in c id n mt q s t date from to by kind pred index height depth inferior start at op template tmt var out; do raw -G "$U/$page" --data-urlencode "$param=$X"; done
  raw -G "$U/$page" --data-urlencode "c=Dog" --data-urlencode "mt=$X" --data-urlencode "pred=$X"
done
for page in compose hypothesize toe options history; do
  for field in text s mt op template tmt var page; do raw -X POST $U/$page --data-urlencode "token=$token" --data-urlencode "$field=$X"; done
done
raw -X POST $U/compose --data-urlencode "token=$token" --data-urlencode "text=Constant: Dog. comment: \"$X\". $X: Dog." 
raw -X POST $U/toe --data-urlencode "token=$token" --data-urlencode 's=(#$isa ?X #$GasGiant)' --data-urlencode op=assert --data-urlencode 'template=(#$comment ?X "<script>alert(1)</script>")' 
raw -G $U/toe --data-urlencode 's=(#$isa ?X #$GasGiant)' --data-urlencode op=assert --data-urlencode 'template=(#$comment ?X "<script>alert(1)</script>")'
home=$(curl -s -m 40 -o /dev/null -w '%{http_code}' $U/); [ "$home" = 200 ] || echo "BROWSERTOOLSILL the home page afterwards: $home"
echo "BROWSERTOOLSILL $ok of $n"
pid=$(ss -ltnpH "sport = :$port" 2>/dev/null | grep -o 'pid=[0-9]*' | head -1 | cut -d= -f2); [ -n "$pid" ] && kill "$pid"; sleep 3
pkill -P $$ sleep 2>/dev/null
rm -f "${W:?}"/journal.lisp "${W:?}"/none.core "${W:?}"/log; rmdir "${W:?}" 2>/dev/null

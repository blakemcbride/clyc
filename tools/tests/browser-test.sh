#!/bin/bash
# browser-test.sh [BASE]: start Clyc with the KB browser on 127.0.0.1:BASE+2
# (BASE defaults to 3700), fetch each kind of page, run the edit forms against
# a scratch journal, and print one line per check. Takes about 40 s.
# Nothing may be listening on the port already.
top=$(cd "$(dirname "$0")/../../.." && pwd); base=${1:-3700}; port=$((base+2)); U=http://localhost:$port
W=$(mktemp -d /tmp/clyc-browser.XXXXXX)
(sleep 90 | CLYC_WORLD=$W/none.core CLYC_JOURNAL=$W/journal.lisp timeout 100 "$top/clyc/tools/clyc.sh" --no-extensions --browser=$base > $W/log 2>&1) &
for i in $(seq 1 60); do curl -s -o /dev/null $U/ && break; sleep 2; done
text() { curl -s -m 60 "$@" | sed 's/<style>[^<]*<\/style>//' | tr '\n' ' ' | sed 's/<[^>]*>/ /g; s/&quot;/"/g; s/  */ /g'; }
check() { name=$1; want=$2; shift 2; if text "$@" | grep -q -F "$want"; then echo "ok   $name"; else echo "FAIL $name (wanted: $want)"; fi; }
code() { name=$1; want=$2; shift 2; got=$(curl -s -m 30 -o /dev/null -w '%{http_code}' "$@"); [ "$got" = "$want" ] && echo "ok   $name" || echo "FAIL $name (got $got, wanted $want)"; }
check "home page" "1,889,842 assertions" $U/
check "term page" "The planet Mars" "$U/term?c=PlanetMars"
check "function term page" "GroupFn" "$U/term?n=100"
check "assertion list" "PlanetNeptune" "$U/gafs?c=Planet&arg=2&pred=isa"
check "rules page" "rules that mention" "$U/rules?c=genls"
check "hierarchy of a collection" "CanineAnimal" "$U/hier?c=Dog"
check "hierarchy of a predicate" "genlPreds" "$U/hier?c=biologicalMother"
check "hierarchy of a microtheory" "EarthObservationalAstronomyMt" "$U/hier?c=UniverseDataMt"
check "hierarchy of an individual" "no place in a hierarchy" "$U/hier?c=PlanetMars"
check "everything above a collection" "CanineAnimal" "$U/all?c=Dog&what=genls"
check "all instances" "PlanetMars" "$U/all?c=Planet&what=instances"
check "all spec predicates" "biologicalMother" "$U/all?c=relatives&what=specs"
check "term page seen from a microtheory" "TerrestrialPlanet" "$U/term?c=PlanetMars&mt=UniverseDataMt"
check "term page seen from a microtheory that does not see the facts" "Seen from microtheory" "$U/term?c=PlanetMars&mt=BaseKB"
code  "term page with an unknown microtheory" 404 "$U/term?c=PlanetMars&mt=NoSuchMtAtAll"
check "term page links to the hierarchy" "Its place in the hierarchy" "$U/term?c=Dog"
check "assertion page" "It was asserted" "$U/assertion?id=50061"
check "search" "PlanetMercury" "$U/search?q=PlanetM"
code  "search for an exact name redirects" 303 "$U/search?q=Dog"
code  "the link of generate-phrase-for-java redirects" 303 "$U/cg?CB-CF&1961"
check "and leads to the term" "Dog" -L "$U/cg?CB-CF&1961"
check "the same for a function term" "FruitFn" -L "$U/cgi-bin/cg?CB-CF&-1530"
code  "a link to no term" 404 "$U/cg?CB-CF&999999999"
check "query" "PlanetJupiter" -G "$U/query" --data-urlencode 's=(#$isa ?X #$GasGiant)'
check "query with reasons" "Because" -G "$U/query" --data-urlencode 's=(#$isa ?X #$GasGiant)' --data-urlencode why=1
check "closed query with reasons" "Because" -G "$U/query" --data-urlencode 's=(#$isa #$PlanetMars #$Individual)' --data-urlencode why=1
check "microtheory page" "It sees what is in" "$U/mt?c=UniverseDataMt"
check "broad microtheory page" "125,296 assertions" "$U/mt?c=BaseKB&start=300"
check "argument table" "Instance of" "$U/term?c=genlMt"
check "function result types" "Its value is an instance of" "$U/term?c=TerritoryFn"
check "unknown constant is refused" "There is no constant named NoSuchThing" -G "$U/query" --data-urlencode 's=(#$isa ?X #$NoSuchThing)'
check "reader evaluation is off" "*READ-EVAL*" -G "$U/query" --data-urlencode 's=#.(sb-ext:exit)'
code  "foreign Host header is refused" 403 -H 'Host: example.com' $U/
code  "unknown page" 404 $U/nope
token=$(curl -s $U/edit | grep -o 'name=token value="[0-9a-f]*"' | head -1 | sed 's/.*value="//; s/"//')
post() { name=$1; want=$2; shift 2; check "$name" "$want" -X POST $U/edit "$@"; }
post "edit without the token is refused" "token is missing or wrong" --data-urlencode action=create --data-urlencode name=BrowserTestThing
post "create" "Created" --data-urlencode "token=$token" --data-urlencode action=create --data-urlencode name=BrowserTestThing
post "assert" "Asserted" --data-urlencode "token=$token" --data-urlencode action=assert --data-urlencode 'sentence=(#$isa #$BrowserTestThing #$Planet)' --data-urlencode mt=UniverseDataMt
post "ill-formed assert is refused" "did not accept" --data-urlencode "token=$token" --data-urlencode action=assert --data-urlencode 'sentence=(#$genls #$BrowserTestThing #$Planet)' --data-urlencode mt=UniverseDataMt
post "a refused assert says why" "Because:" --data-urlencode "token=$token" --data-urlencode action=assert --data-urlencode 'sentence=(#$genls #$BrowserTestThing #$Planet)' --data-urlencode mt=UniverseDataMt
check "the new fact is on the term's page" "UniverseDataMt" "$U/term?c=BrowserTestThing"
post "unassert" "Unasserted" --data-urlencode "token=$token" --data-urlencode action=unassert --data-urlencode 'sentence=(#$isa #$BrowserTestThing #$Planet)' --data-urlencode mt=UniverseDataMt
post "rename" "Renamed" --data-urlencode "token=$token" --data-urlencode action=rename --data-urlencode name=BrowserTestThing --data-urlencode newname=BrowserTestThing2
post "create a second" "Created" --data-urlencode "token=$token" --data-urlencode action=create --data-urlencode name=BrowserTestThing
post "assert about the second" "Asserted" --data-urlencode "token=$token" --data-urlencode action=assert --data-urlencode 'sentence=(#$isa #$BrowserTestThing #$Planet)' --data-urlencode mt=UniverseDataMt
post "merge" "Merged" --data-urlencode "token=$token" --data-urlencode action=merge --data-urlencode name=BrowserTestThing --data-urlencode newname=BrowserTestThing2
check "the kept constant has the moved fact" "Planet" "$U/term?c=BrowserTestThing2"
post "merge with an unknown constant is refused" "There is no constant named" --data-urlencode "token=$token" --data-urlencode action=merge --data-urlencode name=BrowserTestThing --data-urlencode newname=BrowserTestThing2
check "changes page lists the journal" "BrowserTestThing2" "$U/journal"
post "kill" "Killed" --data-urlencode "token=$token" --data-urlencode action=kill --data-urlencode name=BrowserTestThing2
[ "$(grep -c . $W/journal.lisp)" = 8 ] && echo "ok   journal has the 8 changes" || echo "FAIL journal: $(grep -c . $W/journal.lisp) lines"
addr=$(hostname -I 2>/dev/null | awk '{print $1}')
[ -n "$addr" ] && code "not reachable on the network address" 000 http://$addr:$port/
# Stop the one process this script started: the one listening on its port.
pid=$(ss -ltnpH "sport = :$port" 2>/dev/null | grep -o 'pid=[0-9]*' | head -1 | cut -d= -f2)
[ -n "$pid" ] && kill "$pid" 2>/dev/null
rm -f "${W:?}"/journal.lisp "${W:?}"/log; rmdir "${W:?}"

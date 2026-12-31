#!/bin/bash
# browser-tools-test.sh [BASE]: start Clyc with the KB browser on
# 127.0.0.1:BASE+2 (BASE defaults to 3720) and check the pages of
# larkc-cycl/kb-browser-tools.lisp and the later additions to the term and
# assertion pages. One line per check. Takes about 40 s. Nothing may be
# listening on the port already.
top=$(cd "$(dirname "$0")/../../.." && pwd); base=${1:-3720}; port=$((base+2)); U=http://localhost:$port
W=$(mktemp -d /tmp/clyc-browser.XXXXXX)
(sleep 500 | CLYC_WORLD=$W/none.core CLYC_JOURNAL=$W/journal.lisp timeout 510 "$top/clyc/tools/clyc.sh" --no-extensions --browser=$base > $W/log 2>&1) &
for i in $(seq 1 60); do curl -s -o /dev/null $U/ && break; sleep 2; done
text() { curl -s -m 60 "$@" | sed 's/<style>[^<]*<\/style>//; s/<script>.*<\/script>//' | tr '\n' ' ' | sed 's/<[^>]*>/ /g; s/&quot;/"/g; s/  */ /g'; }
check() { name=$1; want=$2; shift 2; if text "$@" | grep -q -F "$want"; then echo "ok   $name"; else echo "FAIL $name (wanted: $want)"; fi; }
lacks() { name=$1; want=$2; shift 2; if text "$@" | grep -q -F "$want"; then echo "FAIL $name (not wanted: $want)"; else echo "ok   $name"; fi; }
code() { name=$1; want=$2; shift 2; got=$(curl -s -m 30 -o /dev/null -w '%{http_code}' "$@"); [ "$got" = "$want" ] && echo "ok   $name" || echo "FAIL $name (got $got, wanted $want)"; }
check "tool list" "Index overlap" $U/tools
check "header links to the tools" "History Tools" $U/
check "alphabetical index, top" "188,111 constants" $U/alpha
check "alphabetical index from a name" "DogBed" "$U/alpha?start=Dog"
check "alphabetical index by position" "Page up" "$U/alpha?at=5000"
code  "alphabetical index with a bad position" 400 "$U/alpha?at=x"
[ "$(curl -s "$U/complete?q=PlanetM" | head -1)" = PlanetMars ] && echo "ok   completion of a name" || echo "FAIL completion of a name"
[ -z "$(curl -s "$U/complete?q=Zqqqqq")" ] && echo "ok   completion with no match is empty" || echo "FAIL completion with no match"
curl -s $U/ | grep -q 'list=cn' && echo "ok   the search box names its list" || echo "FAIL the search box names its list"
check "find assertion in any microtheory" "1 assertion" -G "$U/find" --data-urlencode 's=(#$isa #$Dog #$BiologicalSpecies)'
check "find assertion in one microtheory" "1 assertion" -G "$U/find" --data-urlencode 's=(#$isa #$Dog #$BiologicalSpecies)' --data-urlencode mt=UniversalVocabularyMt
check "find assertion that is not there" "It is not asserted" -G "$U/find" --data-urlencode 's=(#$isa #$Dog #$Planet)'
check "find assertion with an unknown constant" "There is no constant named" -G "$U/find" --data-urlencode 's=(#$isa #$Dog #$NoSuchThing)'
check "WFF check, well formed" "Well formed." -G "$U/wff" --data-urlencode 's=(#$isa #$Dog #$Collection)'
check "WFF check, not well formed" "Not well formed." -G "$U/wff" --data-urlencode 's=(#$isa #$Dog 3)'
check "WFF check says why" "MAL-ARG-WRT-ARG-ISA" -G "$U/wff" --data-urlencode 's=(#$isa #$Dog 3)'
check "index overlap" "disjointWith Wolf Dog" "$U/overlap?t=Dog+Wolf"
check "index overlap needs two terms" "at least two" "$U/overlap?t=Dog"
code  "index overlap with an unknown name" 404 "$U/overlap?t=Dog+NoSuchThingAtAll"
check "term page: other references" "Other references" "$U/term?c=Dog"
check "term page: bookkeeping" "Created on 1987-10-11" "$U/term?c=Dog"
curl -s "$U/term?c=Dog" | grep -q 'query?s=%28%23%24isa%20%23%24Dog%20%3FB%29' && echo "ok   term page: literal query link" || echo "FAIL term page: literal query link"
curl -s -o /dev/null "$U/assertion?id=50061"; curl -s -o /dev/null -G "$U/query" --data-urlencode 's=(#$isa ?X #$GasGiant)'
check "history has the term" "Dog" $U/history
check "history has the assertion" "detail" $U/history
check "history has the sentence" "GasGiant" $U/history
check "clearing the history without the token is refused" "token is missing or wrong" -X POST $U/history
token=$(curl -s $U/history | grep -o 'name=token value="[0-9a-f]*"' | head -1 | sed 's/.*value="//; s/"//')
lacks "clearing the history" "GasGiant" -X POST $U/history --data-urlencode "token=$token"
check "assertion page: who asserted it" "Asserted by CycTermLearner-2010Edition" "$U/assertion?id=865911"
check "assertion page: when" "Asserted on 2010-07-21" "$U/assertion?id=865911"
check "assertion page: links to the tools" "Query similar" "$U/assertion?id=865911"
curl -s "$U/assertion?id=865911" | grep -q 'value="Change it"' && echo "ok   assertion page: change form" || echo "FAIL assertion page: change form"
post() { name=$1; want=$2; shift 2; check "$name" "$want" -X POST $U/edit --data-urlencode "token=$token" "$@"; }
post "create" "Created" --data-urlencode action=create --data-urlencode name=BrowserToolsThing
post "assert" "Asserted" --data-urlencode action=assert --data-urlencode 'sentence=(#$isa #$BrowserToolsThing #$Planet)' --data-urlencode mt=UniverseDataMt
post "change sentence, microtheory, strength and direction" "Changed to" --data-urlencode action=change --data-urlencode 'oldsentence=(#$isa #$BrowserToolsThing #$Planet)' --data-urlencode oldmt=UniverseDataMt --data-urlencode 'sentence=(#$isa #$BrowserToolsThing #$GasGiant)' --data-urlencode mt=BaseKB --data-urlencode strength=monotonic --data-urlencode direction=backward
id=$(curl -s "$U/term?c=BrowserToolsThing" | grep -o 'assertion?id=[0-9]*' | head -1 | cut -d= -f2)
check "the changed assertion is in the new microtheory" "Microtheory BaseKB" "$U/assertion?id=$id"
check "the changed assertion has the new strength and direction" "Strength monotonic Direction backward" "$U/assertion?id=$id"
lacks "the old assertion is gone" "UniverseDataMt" "$U/term?c=BrowserToolsThing"
post "a change the KB refuses leaves the old one" "did not accept" --data-urlencode action=change --data-urlencode 'oldsentence=(#$isa #$BrowserToolsThing #$GasGiant)' --data-urlencode oldmt=BaseKB --data-urlencode 'sentence=(#$genls #$BrowserToolsThing #$GasGiant)' --data-urlencode mt=BaseKB
check "the old one is still there" "GasGiant" "$U/term?c=BrowserToolsThing"
post "change of an assertion that is not there is refused" "no longer in the KB" --data-urlencode action=change --data-urlencode 'oldsentence=(#$isa #$BrowserToolsThing #$Planet)' --data-urlencode oldmt=BaseKB --data-urlencode 'sentence=(#$isa #$BrowserToolsThing #$Planet)' --data-urlencode mt=BaseKB
post "reassert" "Reasserted" --data-urlencode action=reassert --data-urlencode 'sentence=(#$isa #$BrowserToolsThing #$GasGiant)' --data-urlencode mt=BaseKB
check "a change without the token is refused" "token is missing or wrong" -X POST $U/edit --data-urlencode action=reassert --data-urlencode 'sentence=(#$isa #$BrowserToolsThing #$GasGiant)' --data-urlencode mt=BaseKB
curl -s $U/hb | grep -q 'value="Display hierarchy"' && echo "ok   hierarchy browser form" || echo "FAIL hierarchy browser form"
check "hierarchy browser, default predicate" "CanisGenus [ UniversalVocabularyMt ]" "$U/hb?c=Dog"
check "hierarchy browser, below" "AfghanHound" "$U/hb?c=Dog&height=NONE&depth=1&inferior=500"
check "hierarchy browser, another predicate with comments" "The genus which contains" "$U/hb?c=Dog&pred=superTaxons&height=2&depth=1&comments=1"
lacks "hierarchy browser, height 1 stops" "Carnivore" "$U/hb?c=Dog&height=1&depth=NONE"
check "hierarchy browser, the limit on terms below" "and more" "$U/hb?c=Dog&height=NONE&depth=1&inferior=3"
check "hierarchy browser, argument 1 as the higher" "AfghanHound" "$U/hb?c=Dog&index=1&height=1&depth=NONE"
check "hierarchy browser of a microtheory" "genlMt" "$U/hb?c=UniverseDataMt"
code  "hierarchy browser with an unknown predicate" 404 "$U/hb?c=Dog&pred=NoSuchPredAtAll"
code  "hierarchy browser with a term that is no binary predicate" 400 "$U/hb?c=Dog&pred=Dog"
check "hierarchy page links to the browser" "Hierarchy browser" "$U/hier?c=Dog"
check "inferred index of a collection" "disjointWith TameAnimal WildAnimal" "$U/inherited?c=Dog"
check "inferred index names what it comes by" "via Animal" "$U/inherited?c=Dog"
lacks "inferred index leaves out the hierarchy's own links" "( genls TameAnimal Animal )" "$U/inherited?c=Dog"
check "inferred index of a predicate" "negationPreds" "$U/inherited?c=biologicalMother"
check "inferred index of an individual" "no collection, predicate or microtheory" "$U/inherited?c=PlanetMars"
check "term page links to the inferred index" "What it has from what is above it" "$U/term?c=Dog"
check "query page has the inference parameters" "Inference engine mode" $U/query
check "query with inference parameters" "PlanetJupiter" -G "$U/query" --data-urlencode 's=(#$isa ?X #$GasGiant)' --data-urlencode time=5 --data-urlencode lang=hl --data-urlencode abn=no --data-urlencode mode=minimal --data-urlencode uniq=proof
check "query with a choice that is none" "is not a choice" -G "$U/query" --data-urlencode 's=(#$isa ?X #$GasGiant)' --data-urlencode mode=silly
code  "query with a bad number" 400 -G "$U/query" --data-urlencode 's=(#$isa ?X #$GasGiant)' --data-urlencode time=soon
curl -s -G "$U/query" --data-urlencode 's=(#$isa ?X #$GasGiant)' --data-urlencode mode=shallow | grep -q '<details open>' && echo "ok   a chosen parameter keeps the section open" || echo "FAIL a chosen parameter keeps the section open"
check "assertion history, the latest first" "2011-06-10 13:30:37 ( isa ThePrototypicalDog Dog )" "$U/chronology?c=Dog"
check "assertion history says who" "by CycTermLearner-2010Edition" "$U/chronology?c=Dog"
check "term page links to the history" "assertion history" "$U/term?c=Dog"
check "asserted on a day" "414 assertions on 2010-07-21" "$U/when?date=2010-07-21"
check "asserted on a day, in order of time" "08:24:36 ( isa Dubstep MusicalCompositionTypeByGenre )" "$U/when?date=20100721"
code  "asserted on a day with no date" 400 "$U/when?date=yesterday"
check "microtheory page, facts only" "53 facts in UniverseDataMt" "$U/mt?c=UniverseDataMt&kind=gafs"
check "microtheory page, rules only" "0 rules in UniverseDataMt" "$U/mt?c=UniverseDataMt&kind=rules"
post "assert one to blast" "Asserted" --data-urlencode action=assert --data-urlencode 'sentence=(#$isa #$BrowserToolsThing #$Planet)' --data-urlencode mt=UniverseDataMt
post "blast" "Blasted" --data-urlencode action=blast --data-urlencode 'sentence=(#$isa #$BrowserToolsThing #$Planet)' --data-urlencode mt=UniverseDataMt
lacks "the blasted fact is gone" "UniverseDataMt" "$U/term?c=BrowserToolsThing"
curl -s "$U/assertion?id=865911" | grep -q 'value="Blast"' && echo "ok   assertion page has Blast" || echo "FAIL assertion page has Blast"
check "compose page" "Reserved words" $U/compose
ke() { name=$1; want=$2; shift 2; check "$name" "$want" -X POST $U/compose --data-urlencode "token=$token" "$@"; }
check "KE text without the token is refused" "token is missing or wrong" -X POST $U/compose --data-urlencode 'text=Constant: Dog. isa: Collection.'
ke "KE text with an unknown name does nothing" "These names are no constants: BrowserKeRex" --data-urlencode 'text=Constant: BrowserKeRex. isa: Dog.'
code "the unknown name was not created" 404 "$U/term?c=BrowserKeRex"
ke "KE text: create and assert" "5 done, 0 not" --data-urlencode create=1 --data-urlencode 'text=Constant: BrowserKeRex.
; a comment. with a period
In Mt: UniversalVocabularyMt.
isa: Dog DomesticPet.
comment: "Rex is a dog; a \"good\" one. Weight 3.5 kg.".
D: forward.
F: (implies (isa ?X Dog) (likesAsFriend BrowserKeRex ?X)).'
check "the KE text facts are there" "DomesticPet" "$U/term?c=BrowserKeRex"
check "the comment kept its semicolon and quotes" 'a "good" one. Weight 3.5 kg.' "$U/term?c=BrowserKeRex"
ke "KE text: isa is asserted monotonic and forward" "asserted monotonic, forward" --data-urlencode 'text=Constant: BrowserKeRex. In Mt: UniversalVocabularyMt. isa: Individual.'
ke "KE text: says what is there already" "already in the KB" --data-urlencode check=1 --data-urlencode 'text=Constant: BrowserKeRex. In Mt: UniversalVocabularyMt. isa: Dog.'
ke "KE text: a refused assertion is reported" "the KB did not accept it" --data-urlencode 'text=Constant: BrowserKeRex. In Mt: UniversalVocabularyMt. genls: Dog.'
ke "KE text: delete" "unasserted" --data-urlencode 'text=Default Mt: UniversalVocabularyMt. Constant: BrowserKeRex. Delete. isa: DomesticPet.'
lacks "the deleted fact is gone" "DomesticPet" "$U/term?c=BrowserKeRex"
ke "KE text: a period is missing" "The last expression has no period" --data-urlencode 'text=Constant: Dog. isa: Dog'
ke "KE text: a predicate before any constant" "comes before any Constant: directive" --data-urlencode 'text=isa: Dog.'
ke "KE text is not read by the Lisp reader" "is not a constant name" --data-urlencode 'text=Constant: Dog. conceptuallyRelated: #.(cl:print 1).'
ke "KE text: rename and kill" "2 done, 0 not" --data-urlencode 'text=Rename: BrowserKeRex "BrowserKeRex2". Kill: BrowserKeRex2.'
code "the killed constant is gone" 404 "$U/term?c=BrowserKeRex2"
check "applicable relations by argument place" "planetHasAxialPole" "$U/applicable?c=PlanetMars"
check "applicable relations name the place" "Arg 2" "$U/applicable?c=PlanetMars"
check "term page links to the applicable relations" "applicable relations" "$U/term?c=Dog"
check "display by date: constants of two days" "91 constants" "$U/when?kind=constants&from=2010-07-21&to=2010-07-22"
check "display by date: one cyclist" "405 assertions on 2010-07-21" "$U/when?from=2010-07-21&by=CycTermLearner-2010Edition"
check "display by date: a span" "assertions from 2010-07-21 to 2010-07-22" "$U/when?from=2010-07-21&to=2010-07-22"
code  "display by date: days the wrong way round" 400 "$U/when?from=2010-07-22&to=2010-07-21"
code  "display by date: an unknown cyclist" 404 "$U/when?from=2010-07-21&by=NoSuchCyclistAtAll"
check "justify goes down the chain" "( implies ( argIsa ?RELN 1 ?COL) ( arg1Isa ?RELN ?COL))" "$U/justify?id=48383"
check "a deduced assertion links to its justification" "Justify" "$U/assertion?id=48383"
lacks "an asserted one does not" "Justify" "$U/assertion?id=865911"
check "options page" "Seconds a query may take" $U/options
check "options without the token are refused" "token is missing or wrong" -X POST $U/options --data-urlencode page=50 --data-urlencode inline=5 --data-urlencode seconds=30
check "options are set" "Set, until Clyc is started again" -X POST $U/options --data-urlencode "token=$token" --data-urlencode page=150 --data-urlencode inline=12 --data-urlencode seconds=60
code  "an option out of range is refused" 400 -X POST $U/options --data-urlencode "token=$token" --data-urlencode page=5 --data-urlencode inline=12 --data-urlencode seconds=60
check "the page size is in force" "From 1 to 150" $U/alpha
curl -s -o /dev/null -X POST $U/options --data-urlencode "token=$token" --data-urlencode page=200 --data-urlencode inline=12 --data-urlencode seconds=60
post "create and categorise" "Asserted ( genls BrowserToolsKind Dog )" --data-urlencode action=create --data-urlencode name=BrowserToolsKind --data-urlencode isa=Collection --data-urlencode genls=Dog --data-urlencode catmt=UniversalVocabularyMt
curl -s "$U/recreate?c=BrowserToolsKind" | grep -q 'value="Yes, recreate"' && echo "ok   recreate asks first" || echo "FAIL recreate asks first"
post "recreate" "Recreated" --data-urlencode action=recreate --data-urlencode name=BrowserToolsKind
lacks "the recreated constant has no facts" "As argument 1" "$U/term?c=BrowserToolsKind"
code  "the recreated constant is still there" 200 "$U/term?c=BrowserToolsKind"
curl -s -o /dev/null -X POST $U/edit --data-urlencode "token=$token" --data-urlencode action=kill --data-urlencode name=BrowserToolsKind
check "system page" "Extensions beyond Cyc none" $U/system
check "hypothesize without the token is refused" "token is missing or wrong" -X POST $U/hypothesize --data-urlencode 's=(#$isa ?DOG #$Dog)'
check "hypothesize makes constants and asserts" "likesAsFriend HYP-DOG-" -X POST $U/hypothesize --data-urlencode "token=$token" --data-urlencode 's=(#$and (#$isa ?DOG #$Dog) (#$isa ?CAT #$Cat) (#$likesAsFriend ?DOG ?CAT))' --data-urlencode mt=BaseKB
check "the hypothetical dog can be asked for" "HYP-DOG-" -G "$U/query" --data-urlencode 's=(#$and (#$isa ?D #$Dog) (#$likesAsFriend ?D ?C) (#$isa ?C #$Cat))'
for n in $(curl -s "$U/alpha?start=HYP-" | grep -o 'term?c=HYP-[A-Z]*-[0-9]*' | cut -d= -f2); do curl -s -o /dev/null -X POST $U/edit --data-urlencode "token=$token" --data-urlencode action=kill --data-urlencode name=$n; done
post "a collection for the template test" "Asserted ( genls BrowserToolsKind2 Planet )" --data-urlencode action=create --data-urlencode name=BrowserToolsKind2 --data-urlencode isa=Collection --data-urlencode genls=Planet
check "template-based entry shows the operations" "(KE-ASSERT (#\$isa #\$PlanetJupiter #\$BrowserToolsKind2) #\$BaseKB)" -G "$U/toe" --data-urlencode 's=(#$isa ?X #$GasGiant)' --data-urlencode mt=UniverseDataMt --data-urlencode op=assert --data-urlencode 'template=(#$isa ?X #$BrowserToolsKind2)' --data-urlencode tmt=BaseKB
check "template-based entry does nothing without the token" "token is missing or wrong" -X POST $U/toe --data-urlencode 's=(#$isa ?X #$GasGiant)' --data-urlencode op=assert --data-urlencode 'template=(#$isa ?X #$BrowserToolsKind2)' --data-urlencode tmt=BaseKB
check "template-based entry does the ticked operations" "2 operations done" -X POST $U/toe --data-urlencode "token=$token" --data-urlencode 's=(#$isa ?X #$GasGiant)' --data-urlencode mt=UniverseDataMt --data-urlencode op=assert --data-urlencode 'template=(#$isa ?X #$BrowserToolsKind2)' --data-urlencode tmt=BaseKB --data-urlencode 'ok=(KE-ASSERT (#$isa #$PlanetJupiter #$BrowserToolsKind2) #$BaseKB)' --data-urlencode 'ok=(KE-ASSERT (#$isa #$PlanetSaturn #$BrowserToolsKind2) #$BaseKB)'
check "the template's facts are there" "2 answers" -G "$U/query" --data-urlencode 's=(#$isa ?X #$BrowserToolsKind2)' --data-urlencode mt=BaseKB
check "template-based kill lists the values" "(KE-KILL #\$BrowserToolsKind2)" -G "$U/toe" --data-urlencode 's=(#$genls ?X #$BrowserToolsKind2)' --data-urlencode mt=BaseKB --data-urlencode op=kill
check "template-based kill" "1 operation done" -X POST $U/toe --data-urlencode "token=$token" --data-urlencode 's=(#$genls ?X #$BrowserToolsKind2)' --data-urlencode mt=BaseKB --data-urlencode op=kill --data-urlencode 'ok=(KE-KILL #$BrowserToolsKind2)'
[ "$(curl -s -G "$U/query" --data-urlencode 's=(#$isa #$PlanetJupiter ?C)' --data-urlencode mt=UniverseDataMt --data-urlencode max=1 --data-urlencode out=text | head -1 | cut -c1-2)" = '#$' ] && echo "ok   query answers as text" || echo "FAIL query answers as text"
curl -s -G "$U/query" --data-urlencode 's=(#$isa ?X #$GasGiant)' --data-urlencode out=xml | grep -q '<X>#\$PlanetJupiter</X>' && echo "ok   query answers as XML" || echo "FAIL query answers as XML"
check "query page offers to save the answers" "Save the answers as text" -G "$U/query" --data-urlencode 's=(#$isa ?X #$GasGiant)'
post "reconsider" "Reconsidered" --data-urlencode action=tms --data-urlencode 'sentence=(#$isa #$Dog #$BiologicalSpecies)' --data-urlencode mt=UniversalVocabularyMt
check "similar terms" "PlanetVenus" "$U/similarity?c=PlanetMars"
check "similar terms say what is shared" "TerrestrialPlanet" "$U/similarity?c=PlanetMars"
check "a sentence that is asserted and true" "Asserted ( isa Dog BiologicalSpecies ) in UniversalVocabularyMt" -G "$U/sentence" --data-urlencode 's=(#$isa #$Dog #$BiologicalSpecies)'
check "a sentence that is true and not asserted" "Asserted no True, with one rule step yes" -G "$U/sentence" --data-urlencode 's=(#$isa #$Dog #$Collection)'
check "a sentence that is not well formed" "Well formed no" -G "$U/sentence" --data-urlencode 's=(#$isa #$Dog 3)'
check "a sentence with a variable" "Answers, with one rule step" -G "$U/sentence" --data-urlencode 's=(#$isa ?X #$GasGiant)'
check "term page: index of predicates with counts" "Index Arg 1: isa (6), genls (2)" "$U/term?c=Dog"
curl -s "$U/term?c=Dog" | grep -q 'href="#a2-genls"' && curl -s "$U/term?c=Dog" | grep -q 'id="a2-genls"' && echo "ok   term page: the index links to the lists" || echo "FAIL term page: the index links to the lists"
check "home page leads to the tools" "Compose KE text" $U/
check "search by an English name" '3 terms with the English name "mars" PlanetMars' "$U/search?q=mars"
check "search by an English name, any case" "HotDog" "$U/search?q=DOG"
check "HL data of a term" "GUID bd58daa0-9c29-11b1-9dad-c379636f7270" "$U/describe?c=Dog"
check "HL data: links by microtheory" "Genl links UniversalVocabularyMt : CanisGenus" "$U/describe?c=Dog"
check "diagnosis of an assertion" "It is found again from its sentence and microtheory yes" "$U/diagnose?id=48383"
lacks "the diagnosis finds no fault" " no " "$U/diagnose?id=48383"
check "what is said about an assertion" "Said about it 1" "$U/assertion?id=48474"
check "documentation of a term" "http://sw.opencyc.org/concept/Mx4rvVjaoJwpEbGdrcN5Y29ycA" "$U/doc?c=Dog"
check "documentation: when it was made" "Created on 1987-10-11" "$U/doc?c=Dog"
curl -s "$U/doc?c=Dog" | grep -q -F 'specialization of #$<a href="/term?c=CanineAnimal">CanineAnimal</a> (q.v.)' && echo "ok   a comment links the constants it names" || echo "FAIL a comment links the constants it names"
check "facets: specs by a facet" "Specs by the facet DogTypeByPhysicalVariety" "$U/facets?c=Dog"
check "facets: a faceted spec" "Terrier-WhiteBull" "$U/facets?c=Dog"
check "facets: the rest" "Specs under no facet" "$U/facets?c=Dog"
check "facets of an individual" "isa" "$U/facets?c=PlanetMars"
check "term page links to documentation and facets" "Definition and facets" "$U/term?c=Dog"
lacks "assertions are not in English unless asked" "Dog is a species." "$U/term?c=Dog"
curl -s -o /dev/null -X POST $U/options --data-urlencode "token=$token" --data-urlencode page=200 --data-urlencode inline=12 --data-urlencode seconds=60 --data-urlencode english=1
check "assertions in English when the option is on" "Dog is a species." "$U/term?c=Dog"
curl -s -o /dev/null -X POST $U/options --data-urlencode "token=$token" --data-urlencode page=200 --data-urlencode inline=12 --data-urlencode seconds=60
lacks "and not when it is off again" "Dog is a species." "$U/term?c=Dog"
post "a sentence about an assertion" "Asserted ( comment ( ist UniversalVocabularyMt ( isa Dog BiologicalSpecies ))" --data-urlencode action=assert --data-urlencode 'sentence=(#$comment (#$ist #$UniversalVocabularyMt (#$isa #$Dog #$BiologicalSpecies)) "A note on this fact.")' --data-urlencode mt=UniversalVocabularyMt
metaid=$(curl -s -G "$U/find" --data-urlencode 's=(#$isa #$Dog #$BiologicalSpecies)' | grep -o 'assertion?id=[0-9]*' | head -1 | cut -d= -f2)
check "the assertion's page shows it" "A note on this fact." "$U/assertion?id=$metaid"
check "the assertion's page offers to assert meta" "Assert meta" "$U/assertion?id=$metaid"
post "the note is unasserted again" "Unasserted" --data-urlencode action=unassert --data-urlencode 'sentence=(#$comment (#$ist #$UniversalVocabularyMt (#$isa #$Dog #$BiologicalSpecies)) "A note on this fact.")' --data-urlencode mt=UniversalVocabularyMt
post "repropagate" "Forward inference was run from" --data-urlencode action=repropagate --data-urlencode 'sentence=(#$isa #$Dog #$BiologicalSpecies)' --data-urlencode mt=UniversalVocabularyMt
post "repropagate of what is not asserted" "is not asserted in that microtheory" --data-urlencode action=repropagate --data-urlencode 'sentence=(#$isa #$Dog #$Planet)' --data-urlencode mt=UniversalVocabularyMt
check "inference tree: the store's figures" "answers exhaust-total" -G "$U/inference" --data-urlencode 's=(#$isa ?X #$GasGiant)' --data-urlencode mt=UniverseDataMt
check "inference tree: a problem with its tactic" "removal-" -G "$U/inference" --data-urlencode 's=(#$isa ?X #$GasGiant)' --data-urlencode mt=UniverseDataMt
check "inference tree: a conjunction makes more problems" "Tactics" -G "$U/inference" --data-urlencode 's=(#$and (#$isa ?X #$GasGiant) (#$isa ?X #$Planet))' --data-urlencode depth=1
code  "inference tree: a depth out of range" 400 "$U/inference?s=%28%23%24isa+%3FX+%23%24GasGiant%29&depth=99"
check "the query page links to the inference tree" "Examine the inference tree" -G "$U/query" --data-urlencode 's=(#$isa ?X #$GasGiant)'
post "a comment to fix" "Asserted" --data-urlencode action=assert --data-urlencode 'sentence=(#$comment #$PlanetMars "The red planett.")' --data-urlencode mt=UniverseDataMt
post "a typo fix that changes more is refused" "changes a string of the sentence and nothing else" --data-urlencode action=change --data-urlencode typo=1 --data-urlencode 'oldsentence=(#$comment #$PlanetMars "The red planett.")' --data-urlencode oldmt=UniverseDataMt --data-urlencode 'sentence=(#$comment #$PlanetVenus "The red planet.")' --data-urlencode mt=UniverseDataMt
post "fix a typo" "Changed to ( comment PlanetMars" --data-urlencode action=change --data-urlencode typo=1 --data-urlencode 'oldsentence=(#$comment #$PlanetMars "The red planett.")' --data-urlencode oldmt=UniverseDataMt --data-urlencode 'sentence=(#$comment #$PlanetMars "The red planet.")' --data-urlencode mt=UniverseDataMt
check "the fixed comment is there" "The red planet." "$U/term?c=PlanetMars"
lacks "the typo is gone" "planett" "$U/term?c=PlanetMars"
post "the comment is taken away again" "Unasserted" --data-urlencode action=unassert --data-urlencode 'sentence=(#$comment #$PlanetMars "The red planet.")' --data-urlencode mt=UniverseDataMt
code  "options: a cyclist that is none is refused" 400 -X POST $U/options --data-urlencode "token=$token" --data-urlencode page=200 --data-urlencode inline=12 --data-urlencode seconds=60 --data-urlencode cyclist=PlanetMars
check "options: the cyclist is set" "Set, until Clyc is started again" -X POST $U/options --data-urlencode "token=$token" --data-urlencode page=200 --data-urlencode inline=12 --data-urlencode seconds=60 --data-urlencode cyclist=Guest
check "the system page names the cyclist" "Cyclist Guest" $U/system
post "an assertion by the cyclist" "Asserted" --data-urlencode action=assert --data-urlencode 'sentence=(#$comment #$PlanetMars "Asserted by a named cyclist.")' --data-urlencode mt=UniverseDataMt
cycid=$(curl -s -G "$U/find" --data-urlencode 's=(#$comment #$PlanetMars "Asserted by a named cyclist.")' | grep -o 'assertion?id=[0-9]*' | head -1 | cut -d= -f2)
check "the assertion carries the cyclist's name" "Guest" "$U/assertion?id=$cycid"
grep -q ':TIMESTAMP (#\$comment #\$PlanetMars "Asserted by a named cyclist.")' $W/journal.lisp && echo "ok   the journal has the stamp" || echo "FAIL the journal has the stamp"
post "that assertion is taken away" "Unasserted" --data-urlencode action=unassert --data-urlencode 'sentence=(#$comment #$PlanetMars "Asserted by a named cyclist.")' --data-urlencode mt=UniverseDataMt
curl -s -o /dev/null -X POST $U/options --data-urlencode "token=$token" --data-urlencode page=200 --data-urlencode inline=12 --data-urlencode seconds=60
check "the cyclist is nobody again" "Cyclist nobody" $U/system
post "a rule to rename the variables of" "Asserted" --data-urlencode action=assert --data-urlencode 'sentence=(#$implies (#$isa ?X #$GasGiant) (#$isa ?X #$Planet))' --data-urlencode mt=UniverseDataMt
post "rename variables: a bad name is refused" "is no variable name" --data-urlencode action=renamevars --data-urlencode 'sentence=(#$implies (#$isa ?X #$GasGiant) (#$isa ?X #$Planet))' --data-urlencode mt=UniverseDataMt --data-urlencode 'vX=9 lives'
post "rename variables" "Variables renamed: ( implies ( isa ?GIANT GasGiant ) ( isa ?GIANT Planet ))" --data-urlencode action=renamevars --data-urlencode 'sentence=(#$implies (#$isa ?X #$GasGiant) (#$isa ?X #$Planet))' --data-urlencode mt=UniverseDataMt --data-urlencode vX=giant
post "the renamed rule is taken away" "Unasserted" --data-urlencode action=unassert --data-urlencode 'sentence=(#$implies (#$isa ?GIANT #$GasGiant) (#$isa ?GIANT #$Planet))' --data-urlencode mt=UniverseDataMt
check "the whole index of a term" "All GAFs 14 Arg 1 14" "$U/index?c=PlanetVenus"
check "the index of a predicate has its extent and rules" "Predicate extent" "$U/index?c=arg1Isa"
curl -s "$U/index?c=Dog&out=text" | head -1 | grep -q '^total [0-9]*$'  && echo "ok   the index as text" || echo "FAIL the index as text"
check "term page links to the whole index" "The whole index" "$U/term?c=Dog"
check "term page: links to create" "create similar | create instance | create spec" "$U/term?c=Dog"
lacks "term page of an individual: no create instance" "create instance" "$U/term?c=PlanetMars"
check "create instance form" "( isa NEW Dog )" "$U/create?c=Dog&kind=instance"
check "create spec form of a predicate" "( genlPreds NEW relatives )" "$U/create?c=relatives&kind=spec"
check "create similar lists the assertions" "( isa PlanetMars Planet )" "$U/similar?c=PlanetMars"
curl -s "$U/edit?name=Dog" | grep -q 'name=name size=30 value="Dog"' && echo "ok   edit page takes a name" || echo "FAIL edit page takes a name"
post "create instance" "asserted ( isa BrowserToolsRex Dog )" --data-urlencode action=createunder --data-urlencode kind=instance --data-urlencode from=Dog --data-urlencode name=BrowserToolsRex --data-urlencode mt=UniversalVocabularyMt
post "create spec" "asserted ( genls BrowserToolsPoodle Dog )" --data-urlencode action=createunder --data-urlencode kind=spec --data-urlencode from=Dog --data-urlencode name=BrowserToolsPoodle --data-urlencode mt=UniversalVocabularyMt
post "create spec of an individual is refused" "was not created" --data-urlencode action=createunder --data-urlencode kind=spec --data-urlencode from=PlanetMars --data-urlencode name=BrowserToolsBad --data-urlencode mt=UniversalVocabularyMt
code  "the refused constant is not there" 404 "$U/term?c=BrowserToolsBad"
post "create under an existing name is refused" "exists already" --data-urlencode action=createunder --data-urlencode kind=spec --data-urlencode from=Dog --data-urlencode name=Dog
ids=$(curl -s "$U/similar?c=PlanetMars" | grep -o 'name=a value=[0-9]*' | head -4 | sed 's/.*=//' | sed 's/^/--data-urlencode a=/' | tr '\n' ' ')
post "create similar" "with 4 assertions like those of PlanetMars" --data-urlencode action=similar --data-urlencode from=PlanetMars --data-urlencode name=BrowserToolsMars $ids
check "the similar constant has the copied facts" "TerrestrialPlanet" "$U/term?c=BrowserToolsMars"
for n in BrowserToolsRex BrowserToolsPoodle BrowserToolsMars; do curl -s -o /dev/null -X POST $U/edit --data-urlencode "token=$token" --data-urlencode action=kill --data-urlencode name=$n; done
post "kill" "Killed" --data-urlencode action=kill --data-urlencode name=BrowserToolsThing
[ "$(grep -c . $W/journal.lisp)" = 63 ] && echo "ok   journal has the 63 changes" || echo "FAIL journal: $(grep -c . $W/journal.lisp) lines"
code  "foreign Host header is refused on a tool page" 403 -H 'Host: example.com' $U/tools
# Stop the one process this script started: the one listening on its port.
pid=$(ss -ltnpH "sport = :$port" 2>/dev/null | grep -o 'pid=[0-9]*' | head -1 | cut -d= -f2)
[ -n "$pid" ] && kill "$pid" 2>/dev/null
rm -f "${W:?}"/journal.lisp "${W:?}"/log; rmdir "${W:?}"

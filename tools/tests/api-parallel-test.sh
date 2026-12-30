#!/bin/bash
# api-parallel-test.sh: six clients at once on the text API port. Starts Clyc
# with the API servers on base port 3760 and a scratch journal. First each of
# the six asks the same 45 questions at the same time; every client must get
# what one client alone got. Then each makes 12 terms of its own, asserts two
# facts of each, asks a question a rule of the KB answers, and kills every
# fourth term, all at the same time; afterwards the KB must have exactly 54
# constants and 108 assertions more, every question must have been answered,
# and no request may have failed. Needs no server of Cycorp's. Prints what
# differs and APIPARALLEL ok or APIPARALLEL DIFFERS.
top=$(cd "$(dirname "$0")/../../.." && pwd); W=$(mktemp -d /tmp/clyc-par.XXXXXX); base=3760
export CLYC_JOURNAL=$W/journal.lisp CLYC_WORLD=$W/world.core
(sleep 600) | "$top/clyc/tools/clyc.sh" --no-extensions --rebuild --api=$base > "$W/clyc.log" 2>&1 &
up=0; for i in $(seq 1 150); do sleep 1; (exec 3<>/dev/tcp/127.0.0.1/$((base+1))) 2>/dev/null && { up=1; break; }; done
[ $up = 1 ] || { echo "no start"; tail -5 $W/clyc.log; exit 1; }
cat > $W/q.txt <<'EOT'
(new-cyc-query '(#$isa ?X #$Planet) #$UniverseDataMt)
(new-cyc-query '(#$genls #$Dog ?X) #$BaseKB '(:max-number 20))
(length (all-specs #$Animal))
(new-cyc-query '(#$and (#$isa ?X #$Planet) (#$isa ?X ?C)) #$UniverseDataMt '(:max-number 30))
(length (all-instances #$Planet #$UniverseDataMt))
(new-cyc-query '(#$evaluate ?X (#$PlusFn 1 2)) #$BaseKB)
(min-genls #$Dog)
(new-cyc-query '(#$disjointWith #$Dog ?X) #$BaseKB '(:max-number 10))
(length (all-genls #$Dog))
(new-cyc-query '(#$isa #$PlanetMars ?X) #$UniverseDataMt '(:max-transformation-depth 1 :max-time 20))
(new-cyc-query '(#$comment #$Dog ?X) #$EverythingPSC)
(generate-phrase #$Dog)
(new-cyc-query '(#$genlMt #$UniverseDataMt ?X) #$BaseKB)
(length (all-term-assertions #$PlanetMars))
(new-cyc-query '(#$not (#$isa #$Dog #$Planet)) #$BaseKB)
EOT
ask() { exec 3<>/dev/tcp/127.0.0.1/$((base+1)); while IFS= read -r form; do printf '%s\n' "$form" >&3; IFS= read -r -t 120 reply <&3; printf '%s\n' "$reply"; done; exec 3>&-; }
cat $W/q.txt $W/q.txt $W/q.txt > $W/q3.txt
ask < $W/q3.txt > $W/seq.out
pids=""; for c in 1 2 3 4 5 6; do ask < $W/q3.txt > $W/par$c.out & pids="$pids $!"; done; wait $pids
bad=0; for c in 1 2 3 4 5 6; do d=$(diff $W/seq.out $W/par$c.out | grep -c '^[<>]'); [ "$d" != 0 ] && { bad=$((bad+1)); echo "APIPARALLEL client $c: $d lines differ from one client alone"; diff $W/seq.out $W/par$c.out | head -4 | cut -c1-200; }; done
[ "$(grep -c '^200' $W/seq.out)" = 45 ] || { bad=$((bad+1)); echo "APIPARALLEL one client alone: $(grep -c '^200' $W/seq.out) of 45 answered"; }
before=$(printf '%s\n' "(list (constant-count) (assertion-count))" | ask)
for c in 1 2 3 4 5 6; do
  for k in $(seq 1 12); do
    echo "(cyc-create-new-ephemeral \"ClycPar${c}x${k}\")"
    echo "(cyc-assert '(#\$isa #\$ClycPar${c}x${k} #\$Planet) #\$UniverseDataMt)"
    echo "(new-cyc-query '(#\$isa #\$ClycPar${c}x${k} #\$AstronomicalBody) #\$UniverseDataMt)"
    echo "(cyc-assert '(#\$comment #\$ClycPar${c}x${k} \"client ${c} term ${k}\") #\$UniverseDataMt)"
    [ $((k % 4)) = 0 ] && echo "(cyc-kill #\$ClycPar${c}x${k})"
  done > $W/ch$c.txt
done
pids=""; for c in 1 2 3 4 5 6; do ask < $W/ch$c.txt > $W/par$c.out & pids="$pids $!"; done; wait $pids
after=$(printf '%s\n' "(list (constant-count) (assertion-count) (length (new-cyc-query '(#\$isa ?X #\$Planet) #\$UniverseDataMt)) (length (new-cyc-query '(#\$and (#\$isa ?X #\$Planet) (#\$comment ?X ?C)) #\$UniverseDataMt)))" | ask)
b1=$(echo "$before" | tr -d '()' | awk '{print $2}'); b2=$(echo "$before" | tr -d '()' | awk '{print $3}')
a1=$(echo "$after" | tr -d '()' | awk '{print $2}'); a2=$(echo "$after" | tr -d '()' | awk '{print $3}'); a3=$(echo "$after" | tr -d '()' | awk '{print $4}')
[ "$((a1-b1))" = 54 ] && [ "$((a2-b2))" = 108 ] && [ "$a3" = 64 ] || { bad=$((bad+1)); echo "APIPARALLEL counts: before $before after $after (wanted 54 constants and 108 assertions more, 64 planets)"; }
for c in 1 2 3 4 5 6; do
  [ "$(grep -c '^200 T' $W/par$c.out)" = 27 ] && [ "$(grep -c '^200 (NIL)' $W/par$c.out)" = 12 ] && [ "$(grep -c '^500' $W/par$c.out)" = 0 ] || { bad=$((bad+1)); echo "APIPARALLEL client $c: $(grep -c '^200 T' $W/par$c.out) of 27 changes, $(grep -c '^200 (NIL)' $W/par$c.out) of 12 proved, $(grep -c '^500' $W/par$c.out) errors"; grep '^500' $W/par$c.out | head -2 | cut -c1-160; }
done
(exec 3<>/dev/tcp/127.0.0.1/$((base+1))) 2>/dev/null || { bad=$((bad+1)); echo "APIPARALLEL the server is gone"; }
if [ $bad = 0 ]; then echo "APIPARALLEL ok: 6 clients at once, 270 questions, then 234 changes with 72 questions"; else echo "APIPARALLEL DIFFERS"; fi
pid=$(ss -ltnp 2>/dev/null | grep ":$((base+1)) " | grep -o 'pid=[0-9]*' | head -1 | cut -d= -f2); [ -n "$pid" ] && kill "$pid"; sleep 3
pkill -P $$ sleep 2>/dev/null
rm -f "${W:?}"/*.out "${W:?}"/*.txt "${W:?}"/journal.lisp "${W:?}"/world.core "${W:?}"/clyc.log; rmdir "${W:?}"

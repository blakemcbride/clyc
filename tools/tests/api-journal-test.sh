#!/bin/bash
# api-journal-test.sh: changes made by a client of the text API server are in
# the journal and come back after a restart. Starts Clyc with the API servers
# on base port 3720 and a scratch journal, sends a run of changes (create,
# assert, ke-assert, an added argument, rename, merge, remove-all-arguments,
# kill) and some questions over the text port, stops it, starts it again on
# the same journal and asks the questions again. The answers must be the same
# and the replay must report no failure. Needs no server of Cycorp's. Prints
# the lines that differ and APIJOURNAL n of m.
here=$(cd "$(dirname "$0")" && pwd); top=$(dirname "$(dirname "$(dirname "$here")")")
W=$(mktemp -d /tmp/clyc-apijournal.XXXXXX); base=3720
export CLYC_JOURNAL=$W/journal.lisp CLYC_WORLD=$W/world.core
start() { (sleep 600) | "$top/clyc/tools/clyc.sh" --no-extensions $1 --api=$base > "$W/clyc$2.log" 2>&1 &
  for i in $(seq 1 120); do sleep 1; (exec 3<>/dev/tcp/127.0.0.1/$((base+1))) 2>/dev/null && return 0; done; return 1; }
stop() { pid=$(ss -ltnp 2>/dev/null | grep ":$((base+1)) " | grep -o 'pid=[0-9]*' | head -1 | cut -d= -f2)
  [ -n "$pid" ] && kill "$pid"; for i in $(seq 1 30); do sleep 1; ss -ltn 2>/dev/null | grep -q ":$((base+1)) " || break; done; }
ask() { exec 3<>/dev/tcp/127.0.0.1/$((base+1)); while IFS= read -r form; do printf '%s\n' "$form" >&3; IFS= read -r -t 120 reply <&3; printf '%s\n' "$reply"; done; exec 3>&-; }
cat > $W/changes.txt <<'EOT'
(cyc-create-new-ephemeral "ClycApiJA")
(cyc-create-new-ephemeral "ClycApiJB")
(cyc-create-new-ephemeral "ClycApiJC")
(cyc-assert '(#$isa #$ClycApiJA #$Planet) #$UniverseDataMt)
(cyc-assert '(#$isa #$ClycApiJB #$Planet) #$UniverseDataMt)
(ke-assert '(#$isa #$ClycApiJC #$Star) #$UniverseDataMt)
(cyc-assert '(#$comment #$ClycApiJB "about b") #$UniverseDataMt)
(cyc-add-argument '(#$isa #$ClycApiJA #$AstronomicalBody) (list (find-assertion-cycl '(#$isa #$ClycApiJB #$Planet) #$UniverseDataMt)) #$UniverseDataMt)
(cyc-rename #$ClycApiJC "ClycApiJD")
(cyc-merge #$ClycApiJB #$ClycApiJA)
(cyc-remove-all-arguments '(#$isa #$ClycApiJD #$Star) #$UniverseDataMt)
(cyc-assert '(#$isa #$ClycApiJD #$Planet) #$UniverseDataMt)
EOT
cat > $W/questions.txt <<'EOT'
(list (constant-count) (nart-count) (assertion-count) (deduction-count))
(new-cyc-query '(#$isa #$ClycApiJA ?X) #$UniverseDataMt)
(new-cyc-query '(#$isa #$ClycApiJD ?X) #$UniverseDataMt)
(new-cyc-query '(#$comment #$ClycApiJA ?X) #$UniverseDataMt)
(list (find-constant "ClycApiJB") (find-constant "ClycApiJC") (find-constant "ClycApiJD"))
(new-cyc-query '(#$isa ?X #$Planet) #$UniverseDataMt)
EOT
start --rebuild 1 || { echo "APIJOURNAL the server did not start"; tail -5 $W/clyc1.log; exit 1; }
ask < $W/changes.txt > $W/changes.out; ask < $W/questions.txt > $W/q1.out; stop
start "" 2 || { echo "APIJOURNAL the server did not start again"; tail -5 $W/clyc2.log; exit 1; }
ask < $W/questions.txt > $W/q2.out; stop
export ENTRIES="$(grep -c . $W/journal.lisp): $(awk '{print $1}' $W/journal.lisp | tr -d "(" | sort | uniq -c | tr -s " \n" " ")"
cut -c1-60 $W/changes.out | grep -n "NIL" | head -3 | sed "s/^/APIJOURNAL a change answered NIL: line /"
grep -a "journal" $W/clyc2.log | head -2 | cut -c1-160
grep -v '^200' $W/changes.out | head -5 | cut -c1-200
paste -d'\n' $W/q1.out $W/q2.out | awk 'NR%2==1{s=$0;next}{ if (s==$0 && s!="") m++; else {print "FIRST  " substr(s,1,300); print "SECOND " substr($0,1,300)} } END{print "APIJOURNAL " m+0 " of " NR/2 " (" ENVIRON["ENTRIES"] " journal entries)"}'
pkill -P $$ sleep 2>/dev/null
rm -f "${W:?}"/journal.lisp "${W:?}"/world.core "${W:?}"/clyc1.log "${W:?}"/clyc2.log "${W:?}"/changes.txt "${W:?}"/changes.out "${W:?}"/questions.txt "${W:?}"/q1.out "${W:?}"/q2.out; rmdir "${W:?}"

#!/bin/bash
# world-damaged-test.sh: clyc.sh when the world file is damaged. Makes a
# term and a fact (journal), saves a world, adds a second fact on the world,
# then starts three times: on the world as it is, on the world cut to half,
# and on a world file that is a line of text. Each start must know both
# facts; the damaged world must be set aside (WORLD.damaged) with a line
# that says so, not end the start with SBCL's "premature end of core file".
# Scratch journal and world; needs no server. Prints what fails and
# WORLDDAMAGED n of 8.
T=$(cd "$(dirname "$0")" && pwd)
W=$(mktemp -d /tmp/clyc-worlddamaged.XXXXXX); ok=0
export CLYC_JOURNAL=$W/j.lisp CLYC_WORLD=$W/w.core
run() { timeout 300 "$T/../clyc.sh" --no-extensions "$@" 2>&1; }
ask='(print (list :facts (length (new-cyc-query (list #$isa (find-constant "ClycWdTerm") #$Planet) #$UniverseDataMt)) (length (new-cyc-query (list #$isa (find-constant "ClycWdTerm") #$Comet) #$UniverseDataMt))))'
echo '(progn (cyc-create-new-ephemeral "ClycWdTerm") (print (list :first (cyc-assert (list #$isa (find-constant "ClycWdTerm") #$Planet) #$UniverseDataMt))))' | run > $W/1.txt
run --save-world < /dev/null > $W/2.txt
echo '(print (list :second (cyc-assert (list #$isa (find-constant "ClycWdTerm") #$Comet) #$UniverseDataMt)))' | run > $W/3.txt
check() { if grep -a -q -- "$2" "$3"; then ok=$((ok+1)); else echo "WORLDDAMAGED $1: $(tail -3 "$3" | tr '\n' ' ' | cut -c1-220)"; fi; }
check "the world was saved" "saving world" $W/2.txt
check "the second fact went in on the world" "(:SECOND T)" $W/3.txt
echo "$ask" | run > $W/4.txt
check "both facts on the whole world" "(:FACTS 1 1)" $W/4.txt
cp $W/w.core $W/whole.core
head -c $(( $(stat -c %s $W/whole.core) / 2 )) $W/whole.core > $W/w.core
echo "$ask" | run > $W/5.txt
check "the world cut to half is set aside" "is damaged and does not start" $W/5.txt
check "both facts after the world cut to half" "(:FACTS 1 1)" $W/5.txt
[ -f $W/w.core.damaged ] && [ ! -f $W/w.core ] && ok=$((ok+1)) || echo "WORLDDAMAGED the damaged world is still in place"
echo "this is no world" > $W/w.core
echo "$ask" | run > $W/6.txt
check "the world that is a line of text is set aside" "is damaged and does not start" $W/6.txt
check "both facts after the world of text" "(:FACTS 1 1)" $W/6.txt
echo "WORLDDAMAGED $ok of 8"
find "${W:?}" -type f -delete; rmdir "${W:?}"

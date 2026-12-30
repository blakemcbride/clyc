#!/bin/bash
# journal-ops-test.sh: the journal over the operations beyond assert and kill.
# With a journal open it makes merges (of function terms, and between a
# function term and a constant), renames, edits, added and removed arguments,
# a remove-all-arguments and a ke-assert; then replays the journal on a fresh
# KB. The four counts must be the same and no entry may fail. Needs no server.
# Prints one line: JOURNALOPS ok, or what differs.
T=$(cd "$(dirname "$0")" && pwd); W=$(mktemp -d /tmp/clyc-journalops.XXXXXX)
{ echo '(in-package :clyc)'
  echo "(open-kb-journal \"$W/j.lisp\")"
  head -12 $T/nartmerge1-cforms.txt
  sed -n '1,5p;7,12p' $T/nartmerge2-cforms.txt
  head -6 $T/renamesweep1-cforms.txt
  head -6 $T/editsweep3-cforms.txt
  head -8 $T/argsweep1-cforms.txt
  head -4 $T/rmallsweep1-cforms.txt
  echo '(ke-assert (list #$isa (cyc-create-new-ephemeral "ClycJournalOpsThing") #$Planet) #$UniverseDataMt)'
  echo '(print (list :COUNTS (constant-count) (nart-count) (assertion-count) (deduction-count)))'
  # a :conditional-sentence? question supposes its antecedent in a
  # microtheory of its own, which stays in the KB (so the counts are taken
  # before it); none of that may reach the journal
  echo "(new-cyc-query '(#\$implies (#\$isa ?X #\$Planet) (#\$isa ?X #\$Individual)) #\$UniverseDataMt '(:conditional-sentence? t :max-time 10))"
  echo '(close-kb-journal)'
} > $W/make.lisp
{ echo '(in-package :clyc)'
  echo "(print (list :REPLAY (multiple-value-list (replay-kb-journal \"$W/j.lisp\"))))"
  echo '(print (list :COUNTS (constant-count) (nart-count) (assertion-count) (deduction-count)))'
} > $W/replay.lisp
$T/../run-forms.sh $W/make.lisp 900 100000 2>&1 | grep -a '^(:COUNTS' | sed 's/ *$//' > $W/a.txt
$T/../run-forms.sh $W/replay.lisp 900 100000 2>&1 | grep -a '^(:COUNTS\|^(:REPLAY' | sed 's/ *$//' > $W/b.txt
entries=$(grep -c . $W/j.lisp 2>/dev/null)
kinds=$(awk '{print $1}' $W/j.lisp 2>/dev/null | sort -u | tr -d '(' | tr '\n' ' ')
hyp=$(grep -c 'Hypothetical' $W/j.lisp 2>/dev/null)
if [ "$hyp" != 0 ]; then
  echo "JOURNALOPS DIFFERS: $hyp journal entries of a conditional question"
elif [ -s $W/a.txt ] && [ "$(cat $W/a.txt)" = "$(grep '^(:COUNTS' $W/b.txt)" ] && grep -q "^(:REPLAY ($entries 0))" $W/b.txt; then
  echo "JOURNALOPS ok: $entries entries ($kinds) replayed, same counts"
else
  echo "JOURNALOPS DIFFERS made $(cat $W/a.txt) replayed $(cat $W/b.txt | tr '\n' ' ') entries $entries"
fi
rm -f "${W:?}"/j.lisp "${W:?}"/make.lisp "${W:?}"/replay.lisp "${W:?}"/a.txt "${W:?}"/b.txt; rmdir "${W:?}"

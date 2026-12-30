#!/bin/bash
# journal-bad-test.sh: a damaged journal. Makes a journal of six good entries
# (two new terms, three facts, a rename), then puts into a copy a line of
# garbage, a stray parenthesis, an entry of an unknown kind, a #. form, and
# at the end an entry cut off in the middle (as when the image dies while
# writing), and replays the copy on a fresh KB. The six good entries must be
# applied, the bad ones counted as failed (seven: the three words of the
# garbage line are three), the #. form not evaluated, and the count of
# entries (which a saved world stores) must be the 13 the replay sees. Needs
# no server. Prints one line: JOURNALBAD ok, or what differs.
T=$(cd "$(dirname "$0")" && pwd); W=$(mktemp -d /tmp/clyc-journalbad.XXXXXX)
{ echo '(in-package :clyc)'
  echo "(open-kb-journal \"$W/j.lisp\")"
  echo '(cyc-create-new-ephemeral "ClycBadJournalA")'
  echo '(cyc-create-new-ephemeral "ClycBadJournalB")'
  echo '(cyc-assert (list #$isa (find-constant "ClycBadJournalA") #$Planet) #$UniverseDataMt)'
  echo '(cyc-assert (list #$isa (find-constant "ClycBadJournalB") #$Planet) #$UniverseDataMt)'
  echo '(cyc-assert (list #$comment (find-constant "ClycBadJournalA") "a (b") #$UniverseDataMt)'
  echo '(cyc-rename (find-constant "ClycBadJournalB") "ClycBadJournalC")'
  echo '(close-kb-journal)'
} > $W/make.lisp
$T/../run-forms.sh $W/make.lisp 900 100000 > $W/make.out 2>&1
good=$(grep -c . $W/j.lisp 2>/dev/null)
{ sed -n '1,2p' $W/j.lisp; echo 'garbage line here'; sed -n '3p' $W/j.lisp; echo ')'; echo '(:bogus-kind 1 2)'
  sed -n '4,5p' $W/j.lisp; echo '#.(progn (print :journal-read-eval-ran) nil)'; sed -n '6,$p' $W/j.lisp
  echo '(:assert (#$isa #$ClycBadJournalA #$Planet'; } > $W/bad.lisp
{ echo '(in-package :clyc)'
  echo "(print (list :COUNT (kb-journal-entry-count \"$W/bad.lisp\")))"
  echo "(print (list :REPLAY (handler-case (multiple-value-list (replay-kb-journal \"$W/bad.lisp\")) (serious-condition (c) (list :fault (type-of c))))))"
  echo '(print (list :AFTER (and (find-constant "ClycBadJournalA") t) (and (find-constant "ClycBadJournalC") t) (find-constant "ClycBadJournalB") (length (new-cyc-query (list #$isa (quote ?x) #$Planet) #$UniverseDataMt)) (new-cyc-query (list #$comment (find-constant "ClycBadJournalA") (quote ?c)) #$UniverseDataMt)))'
} > $W/replay.lisp
$T/../run-forms.sh $W/replay.lisp 900 100000 > $W/replay.out 2>&1
got=$(grep -a '^(:COUNT\|^(:REPLAY\|^(:AFTER\|JOURNAL-READ-EVAL-RAN' $W/replay.out | sed 's/ *$//' | tr '\n' ' ')
want="(:COUNT 13) (:REPLAY ($good 7)) (:AFTER T T NIL 12 (((?C . \"a (b\")))) "
if [ "$good" = 6 ] && [ "$got" = "$want" ]; then echo "JOURNALBAD ok: $good good entries applied, 7 bad ones passed over"
else echo "JOURNALBAD DIFFERS: good $good; got $got"; fi
rm -f "${W:?}"/j.lisp "${W:?}"/bad.lisp "${W:?}"/make.lisp "${W:?}"/replay.lisp "${W:?}"/make.out "${W:?}"/replay.out; rmdir "${W:?}"

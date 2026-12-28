#!/bin/bash
# qualnet-test.sh [--write]: the qualitative network engine by itself
# (larkc-cycl/qualitative-network.lisp, part of the extension group
# :qualitative): the interval table worked out from the ends of intervals
# (its laws, the 409 entries of Allen's table, some known compositions), a
# chain with its supports, a cycle that cannot be, and 300 random networks
# of true facts about intervals on a grid, in which no real relation may be
# struck out. Compares the (:QN ...) lines of qualnet-test.lisp with
# qualnet-expected.txt. No server and no KB question.
T=$(cd "$(dirname "$0")" && pwd); W=$(mktemp /tmp/clyc-qualnet.XXXXXX)
$T/../run-forms.sh $T/qualnet-test.lisp 300 100000 2>&1 | grep -a '^(:QN\|\*\*\* ERROR' > $W
[ "$1" = --write ] && cp $W $T/qualnet-expected.txt
diff $T/qualnet-expected.txt $W | grep '^[<>]' | cut -c1-200 | head
total=$(grep -c '' $T/qualnet-expected.txt); bad=$(diff $T/qualnet-expected.txt $W | grep -c '^>')
echo "QUALNET $((total-bad)) of $total"
rm -f "${W:?}"

#!/bin/bash
# compassext-test.sh [--write]: south, west, southeast and southwest as the
# converses of north, east, northwest and northeast (group :qualitative,
# kb-extensions/qualitative.lisp). Runs compassext-clyc.lisp with the group
# on and compares its (:Q ...) lines with compassext-expected.txt, then with
# the extensions off, where the lines must be the server's (in the file's
# comment and in compassext-off.txt).
T=$(cd "$(dirname "$0")" && pwd); W=$(mktemp -d /tmp/clyc-compass.XXXXXX)
CLYC_EXTENSIONS=qualitative $T/../run-forms.sh $T/compassext-clyc.lisp 300 100000 2>&1 | grep -a '^(:Q\|^;;; Clyc extensions' | sed 's/ *$//' > $W/on.txt
$T/../run-forms.sh $T/compassext-clyc.lisp 300 100000 2>&1 | grep -a '^(:Q\|^;;; Clyc extensions' | sed 's/ *$//' > $W/off.txt
if [ "$1" = --write ]; then cp $W/on.txt $T/compassext-expected.txt; cp $W/off.txt $T/compassext-off.txt; fi
diff $T/compassext-expected.txt $W/on.txt | grep '^[<>]' | cut -c1-200
diff $T/compassext-off.txt $W/off.txt | grep '^[<>]' | cut -c1-200
a=$(diff $T/compassext-expected.txt $W/on.txt | grep -c '^>'); b=$(diff $T/compassext-off.txt $W/off.txt | grep -c '^>')
echo "COMPASSEXT on $((4-a)) of 4, off $((4-b)) of 4"
rm -f "${W:?}"/on.txt "${W:?}"/off.txt; rmdir "${W:?}"

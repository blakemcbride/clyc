#!/bin/bash
# qualcompassext-test.sh [--write]: the qualitative extension for compass
# directions (group :qualitative of *clyc-extensions*: the compass table of
# larkc-cycl/qualitative-network.lisp, the compass domain of
# clyc-qualitative.lisp and the converse links of
# kb-extensions/qualitative.lisp). Runs the scenario of gen/mkqualcompass.py
# (qualcompass-clyc.lisp: twelve groups of four places, a few true facts of
# direction on each, nine relations between every two asked for and for
# their negation) with the group on and with the extensions off, and
#   - checks every answer the extension adds with qualcompass-check.py, which
#     tries every placing of a group's places that its facts allow: nothing
#     may be wrong;
#   - compares the lines with qualcompassext-expected.out.
# With the extensions off the scenario is compared with the server by
# steps-test.sh qualcompass. --write stores the lines as the expected ones.
T=$(cd "$(dirname "$0")" && pwd); W=$(mktemp -d /tmp/clyc-qualcompass.XXXXXX)
CLYC_EXTENSIONS=qualitative $T/../run-forms.sh $T/qualcompass-clyc.lisp 900 100000 2>&1 | grep -a '^(:\|^;;; Clyc extensions' | sed 's/ *$//' > $W/out.txt
$T/../run-forms.sh $T/qualcompass-clyc.lisp 900 100000 2>&1 | grep -a '^(:\|^;;; Clyc extensions' | sed 's/ *$//' > $W/off.txt
grep -q '^;;; Clyc extensions: qualitative' $W/out.txt || echo "FAIL the run did not have the group on"
grep -q '^;;; Clyc extensions: none' $W/off.txt || echo "FAIL the second run did not have the extensions off"
python3 $T/qualcompass-check.py $W/out.txt $W/off.txt
[ "$1" = --write ] && cp $W/out.txt $T/qualcompassext-expected.out
total=$(grep -c '^(:' $T/qualcompassext-expected.out)
diff <(grep '^(:' $T/qualcompassext-expected.out) <(grep '^(:' $W/out.txt) | grep '^[<>]' | cut -c1-200 | head -12
bad=$(diff <(grep '^(:' $T/qualcompassext-expected.out) <(grep '^(:' $W/out.txt) | grep -c '^>')
echo "QUALCOMPASSEXT $((total-bad)) of $total"
rm -f "${W:?}"/out.txt "${W:?}"/off.txt; rmdir "${W:?}"

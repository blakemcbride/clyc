#!/bin/bash
# qualtimeext-test.sh [--write]: the qualitative extension for time (group
# :qualitative of *clyc-extensions*: larkc-cycl/qualitative-network.lisp and
# clyc-qualitative.lisp). Runs the scenario of gen/mkqualtime.py
# (qualtime-clyc.lisp: twelve groups of four events, a few true time facts
# on each, every relation between every two asked for and for its negation)
# with the group on, and
#   - checks every answer with qualtime-check.py, which tries every placing
#     of a group's events that its facts allow: nothing may be wrong;
#   - compares the lines with qualtimeext-expected.out.
# With the extensions off the same scenario is compared with the server by
# steps-test.sh qualtime. --write stores the lines as the expected ones.
T=$(cd "$(dirname "$0")" && pwd); W=$(mktemp -d /tmp/clyc-qualtime.XXXXXX)
{ sed -n 1,5p $T/qualtime-clyc.lisp
  echo '(set-clyc-extensions "qualitative")'; echo '(clyc-extensions-report)'
  sed -n '6,$p' $T/qualtime-clyc.lisp; } > $W/run.lisp
$T/../run-forms.sh $W/run.lisp 900 100000 2>&1 | grep -a '^(:\|^;;; Clyc extensions' | sed 's/ *$//' > $W/out.txt
grep -q '^;;; Clyc extensions: qualitative' $W/out.txt || echo "FAIL the run did not have the group on"
python3 $T/qualtime-check.py $W/out.txt
[ "$1" = --write ] && cp $W/out.txt $T/qualtimeext-expected.out
total=$(grep -c '^(:' $T/qualtimeext-expected.out)
diff <(grep '^(:' $T/qualtimeext-expected.out) <(grep '^(:' $W/out.txt) | grep '^[<>]' | cut -c1-200 | head -12
bad=$(diff <(grep '^(:' $T/qualtimeext-expected.out) <(grep '^(:' $W/out.txt) | grep -c '^>')
echo "QUALTIMEEXT $((total-bad)) of $total"
rm -f "${W:?}"/run.lisp "${W:?}"/out.txt; rmdir "${W:?}"

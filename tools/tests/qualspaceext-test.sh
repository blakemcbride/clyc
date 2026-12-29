#!/bin/bash
# qualspaceext-test.sh [--write]: the qualitative extension for place (group
# :qualitative of *clyc-extensions*: the RCC-8 table of
# larkc-cycl/qualitative-network.lisp and the space domain of
# clyc-qualitative.lisp). Runs the scenario of gen/mkqualspace.py
# (qualspace-clyc.lisp: twelve groups of four regions, a few true facts of
# place on each, six relations between every two asked for and for their
# negation) with the group on and with the extensions off, and
#   - checks every answer the extension adds with qualspace-check.py, which
#     tries every placing of a group's regions that its facts allow: nothing
#     may be wrong;
#   - compares the lines with qualspaceext-expected.out.
# With the extensions off the scenario is compared with the server by
# steps-test.sh qualspace. --write stores the lines as the expected ones.
T=$(cd "$(dirname "$0")" && pwd); W=$(mktemp -d /tmp/clyc-qualspace.XXXXXX)
run() { { sed -n 1,5p $T/qualspace-clyc.lisp
  echo "(set-clyc-extensions \"$1\")"; echo '(clyc-extensions-report)'
  sed -n '6,$p' $T/qualspace-clyc.lisp; } > $W/run.lisp
  $T/../run-forms.sh $W/run.lisp 900 100000 2>&1 | grep -a '^(:\|^;;; Clyc extensions' | sed 's/ *$//'; }
run qualitative > $W/out.txt
run none > $W/off.txt
grep -q '^;;; Clyc extensions: qualitative' $W/out.txt || echo "FAIL the run did not have the group on"
grep -q '^;;; Clyc extensions: none' $W/off.txt || echo "FAIL the second run did not have the extensions off"
python3 $T/qualspace-check.py $W/out.txt $W/off.txt
[ "$1" = --write ] && cp $W/out.txt $T/qualspaceext-expected.out
total=$(grep -c '^(:' $T/qualspaceext-expected.out)
diff <(grep '^(:' $T/qualspaceext-expected.out) <(grep '^(:' $W/out.txt) | grep '^[<>]' | cut -c1-200 | head -12
bad=$(diff <(grep '^(:' $T/qualspaceext-expected.out) <(grep '^(:' $W/out.txt) | grep -c '^>')
echo "QUALSPACEEXT $((total-bad)) of $total"
rm -f "${W:?}"/run.lisp "${W:?}"/out.txt "${W:?}"/off.txt; rmdir "${W:?}"

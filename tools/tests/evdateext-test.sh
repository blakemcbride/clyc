#!/bin/bash
# evdateext-test.sh [--write]: the event-dates extension (group :event-dates
# of *clyc-extensions*, larkc-cycl/clyc-event-dates.lisp). Runs the scenario
# of gen/mkevdate.py (evdate-clyc.lisp: events dated within a year or a
# month, with a starting and an ending date, with one of the two, with none;
# fifteen time relations between 32 pairs, each asked for and for its
# negation) with the group on, and
#   - checks every answer with evdate-check.py, a reckoning done apart from
#     Clyc: nothing may be wrong and nothing missed;
#   - compares the lines with evdateext-expected.out;
#   - checks that an answer rests on the date facts, and goes when one of
#     them is taken away.
# With the extensions off the same scenario is compared with the server by
# steps-test.sh evdate. --write stores the lines as the expected ones.
T=$(cd "$(dirname "$0")" && pwd); W=$(mktemp -d /tmp/clyc-evdate.XXXXXX)
n=$(grep -n '^(pr (list :kill' $T/evdate-clyc.lisp | cut -d: -f1)
{ sed -n 1,5p $T/evdate-clyc.lisp
  echo '(set-clyc-extensions "event-dates")'; echo '(clyc-extensions-report)'
  sed -n "6,$((n-1))p" $T/evdate-clyc.lisp
  cat <<'L'
(pr (list :why (mapcar (lambda (s) (if (assertion-p s) (list :fact (constant-name (gaf-arg0 s))) (first s))) (second (first (new-cyc-query (list #$startsAfterEndingOf *e2* *e1*) *m* (quote (:return :bindings-and-supports))))))))
(pr (list :before (length (new-cyc-query (list #$startsAfterEndingOf *e2* *e1*) *m*)) (length (new-cyc-query (list #$temporallySubsumes *e4* *e2*) *m*))))
(pr (list :unassert (cyc-unassert (list #$dateOfEvent *e2* (list #$YearFn 2005)) *m*)))
(pr (list :after (length (new-cyc-query (list #$startsAfterEndingOf *e2* *e1*) *m*)) (length (new-cyc-query (list #$temporallySubsumes *e4* *e2*) *m*))))
(pr (list :redate (cyc-assert (list #$dateOfEvent *e2* (list #$YearFn 1980)) *m*)))
(pr (list :again (length (new-cyc-query (list #$startsAfterEndingOf *e2* *e1*) *m*)) (length (new-cyc-query (list #$startsAfterEndingOf *e1* *e2*) *m*)) (length (new-cyc-query (list #$temporallySubsumes *e4* *e2*) *m*)) (length (new-cyc-query (list #$not (list #$temporallySubsumes *e4* *e2*)) *m*))))
L
  sed -n "$n,\$p" $T/evdate-clyc.lisp; } > $W/run.lisp
$T/../run-forms.sh $W/run.lisp 600 100000 2>&1 | grep -a '^(:\|^;;; Clyc extensions' | sed 's/ *$//' > $W/out.txt
grep -q '^;;; Clyc extensions: event-dates' $W/out.txt || echo "FAIL the run did not have the group on"
python3 $T/evdate-check.py $W/out.txt
[ "$1" = --write ] && cp $W/out.txt $T/evdateext-expected.out
total=$(grep -c '^(:' $T/evdateext-expected.out)
diff <(grep '^(:' $T/evdateext-expected.out) <(grep '^(:' $W/out.txt) | grep '^[<>]' | cut -c1-200 | head -12
bad=$(diff <(grep '^(:' $T/evdateext-expected.out) <(grep '^(:' $W/out.txt) | grep -c '^>')
echo "EVDATEEXT $((total-bad)) of $total"
rm -f "${W:?}"/run.lisp "${W:?}"/out.txt; rmdir "${W:?}"

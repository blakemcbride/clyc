#!/bin/bash
# planrows-test.sh: the questions of the table "Where Clyc stands today" in
# the plan of the extensions that had no answer before phases 1 to 3
# (planrows-clyc.lisp), with the groups units, event-dates and qualitative
# on. Every row must be T. Prints the rows that are not and a count.
T=$(cd "$(dirname "$0")" && pwd)
out=$(CLYC_EXTENSIONS=units,event-dates,qualitative $T/../run-forms.sh $T/planrows-clyc.lisp 300 100000 2>&1 | grep -a '^(:ROW\|\*\*\* ERROR')
printf '%s\n' "$out" | grep -v ' T)$'
echo "PLANROWS $(printf '%s\n' "$out" | grep -c ' T)$') of 11"

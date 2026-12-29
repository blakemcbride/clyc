#!/bin/bash
# qualopen-test.sh: questions with one open argument in the qualitative
# extension (group :qualitative): (<relation> ?X THING) and
# (<relation> THING ?X). On the facts of the three scenarios (qualtime,
# qualspace, qualcompass) every such question, for every predicate and every
# thing, must give exactly the things for which the closed question is
# answered (qualopen-check.lisp); the closed answers are checked by the
# other tests of the extension. Prints one line for each scenario and a
# count of the scenarios in which all agree.
T=$(cd "$(dirname "$0")" && pwd); W=$(mktemp -d /tmp/clyc-qualopen.XXXXXX); ok=0
one() { # name letter predicates-form
  f=$T/$1-clyc.lisp; n=$(grep -n '^(pr (list :kill' $f | cut -d: -f1)
  { sed -n 1,5p $f; grep '^(csetq\|^(pr (list :setup\|^(pr (list :facts' $f
    echo "(load \"$T/qualopen-check.lisp\")"
    echo "(qual-open-check $3 (loop for g from 0 below 12 nconc (loop for i from 0 below 4 collect (symbol-value (intern (format nil \"*G~d$2~d*\" g i) :clyc)))) *m*)"
    sed -n "$n,\$p" $f; } > $W/run.lisp
  line=$(CLYC_EXTENSIONS=qualitative $T/../run-forms.sh $W/run.lisp 900 100000 2>&1 | grep -a '^(:OPEN-CHECK\|^OPEN-DIFFERS' | cut -c1-200)
  printf '%s %s\n' "$1" "$line"
  q=$(printf '%s' "$line" | sed -n 's/.*:questions \([0-9]*\) :agree \([0-9]*\) .*/\1 \2/p'); set -- $q
  [ -n "$1" ] && [ "$1" = "$2" ] && ok=$((ok+1))
}
one qualtime E "(mapcar (function first) *clyc-event-date-relation-specs*)"
one qualspace R "(mapcar (function first) (remove-if-not (function third) *clyc-qualitative-region-specs*))"
one qualcompass P "(mapcar (function first) *clyc-qualitative-compass-specs*)"
echo "QUALOPEN $ok of 3"
rm -f "${W:?}"/run.lisp; rmdir "${W:?}"

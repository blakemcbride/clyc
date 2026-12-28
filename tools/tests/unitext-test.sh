#!/bin/bash
# unitext-test.sh [--write]: the units extension (group :units of
# *clyc-extensions*, kb-extensions/units.lisp, clyc-units.lisp). Evaluates
# each expression of unitext-forms.txt with the group on and compares with
# unitext-expected.txt; then, with the group off, checks that the same
# expressions give what they gave before the extension (nothing, but for the
# durations OpenCyc connects). No server: the server answers none of these.
# The expected values were checked against arithmetic done apart from Clyc
# (exact fractions from the legal definitions) when the test was written.
# --write stores Clyc's values as the expected ones. Prints a count.
T=$(cd "$(dirname "$0")" && pwd); W=$(mktemp -d /tmp/clyc-unitext.XXXXXX)
ask() { # $1 = extensions string
  { echo '(in-package :clyc)'; echo "(set-clyc-extensions \"$1\")"
    echo '(handler-bind ((warning (function muffle-warning))) (load-clyc-extension-facts))'
    echo '(clyc-extensions-report)'
    i=0; while IFS= read -r q; do i=$((i+1))
      printf '(format t "~%%(:U %d ~s)~%%" (ignore-errors (cdr (first (first (new-cyc-query (list #$evaluate (quote ?X) (quote %s)) #$BaseKB))))))\n' "$i" "$q"
    done < $T/unitext-forms.txt; } > $W/ask.lisp
  $T/../run-forms.sh $W/ask.lisp 400 100000 2>&1 | grep -a '^(:U\|^;;; Clyc extensions'
}
ask units > $W/on.txt
if [ "$1" = --write ]; then cp $W/on.txt $T/unitext-expected.txt; fi
total=$(grep -c '^(:U' $T/unitext-expected.txt)
same=$(diff <(grep '^(:U' $T/unitext-expected.txt) <(grep '^(:U' $W/on.txt) | grep -c '^>')
diff <(grep '^(:U' $T/unitext-expected.txt) <(grep '^(:U' $W/on.txt) | grep '^[<>]' | head -20
grep -q '^;;; Clyc extensions: units' $W/on.txt || echo "FAIL the run did not have the group on"
echo "UNITEXT on: $((total-same)) of $total"
ask none > $W/off.txt
grep -q '^;;; Clyc extensions: none' $W/off.txt || echo "FAIL the second run did not have the extensions off"
if [ "$1" = --write ]; then cp $W/off.txt $T/unitext-off.txt; fi
offdiff=$(diff <(grep '^(:U' $T/unitext-off.txt) <(grep '^(:U' $W/off.txt) | grep -c '^>')
echo "UNITEXT off: $((total-offdiff)) of $total as without the extension ($(grep -c 'NIL)$' $W/off.txt) unanswered)"
rm -f "${W:?}"/ask.lisp "${W:?}"/on.txt "${W:?}"/off.txt; rmdir "${W:?}"

#!/bin/bash
# fault-signals.sh FILE...: evaluate the forms of each file in Clyc and report
# every undefined function, unbound variable or uncompilable form signalled
# on the way, also when a handler inside Clyc caught it and turned it into
# "cannot be evaluated" or no answer. No server. FILE is a file of forms,
# one test's NAME-forms.txt for instance.
T=$(cd "$(dirname "$0")" && pwd)
for f in "$@"; do
  echo "== $(basename $f)"
  CLYC_FAULT_FORMS=$(readlink -f "$f") $T/../run-forms.sh $T/fault-signals.lisp 1500 100000 2>&1 | grep -a '^FAULTSIG' | sort -u | cut -c1-260
done

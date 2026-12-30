#!/bin/bash
# api-errkind-sweep.sh: call every registered API function that only reads
# with ill-typed arguments, and every one that changes the KB with arguments
# that are no term at all (names that touch files, processes or streams are
# left out), and report the errors that are faults of Clyc itself:
# an undefined function, an unbound variable, a form the compiler could not
# compile, a stack that ran out. A refusal of the argument is not reported.
# No server is needed. About two minutes. Last line: ERRKIND-SUMMARY ...
T=$(cd "$(dirname "$0")" && pwd)
$T/../run-forms.sh $T/api-errkind-sweep.lisp 900 100000 2>&1 | grep -a '^ERRKIND' | sort -u | cut -c1-240

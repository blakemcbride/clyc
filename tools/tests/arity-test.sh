#!/bin/bash
# arity-test.sh: self-check, no server. Compares the argument counts of
# Clyc's API functions with those the OpenCyc 4.0 server gave
# (server-arity.txt; how they were asked: notes/server-probing.md, last
# section). Prints each difference and "ARITY n of m".
T=$(cd "$(dirname "$0")" && pwd)
"$T/../run-forms.sh" "$T/arity-test.lisp" 300 2>&1 | grep -a '^ARITY'

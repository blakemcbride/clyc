#!/bin/bash
# big-input-test.sh: questions, evaluations and asserts far beyond any real
# size or depth: a sentence under 2,000 and 20,000 negations, conjunctions
# and disjunctions of 2,000 literals, an expression 5,000 and 50,000
# functions deep and one 100,000 arguments wide, a list of 20,000 members, a
# string of a megabyte in a question and in an asserted fact, a term 3,000
# functions deep in an assert, 500 nested implications and quantifiers. None
# may end the image or signal a fault that is not an ordinary error, each
# must come back within a minute, and a plain question must be answered at
# the end. Needs no server. Prints the cases that fail and BIGINPUT n of m.
T=$(cd "$(dirname "$0")" && pwd)
out=$($T/../run-forms.sh $T/big-input.lisp 900 100000 2>&1 | grep -a '^(:BIG\|^fatal error')
n=$(grep -c "^(trybig " $T/big-input.lisp)
echo "$out" | grep -a ':FAULT\|:TIMEOUT\|^fatal' | cut -c1-200
ok=$(echo "$out" | grep -a '^(:BIG' | grep -a -v ':FAULT\|:TIMEOUT' | grep -c .)
echo "$out" | grep -a -q '^(:BIG :ALIVE ((:LEN 1) :EXHAUST-TOTAL)' || echo "BIGINPUT the plain question at the end was not answered"
echo "BIGINPUT $ok of $n"

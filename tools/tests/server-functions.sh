#!/bin/bash
# server-functions.sh: list every function the OpenCyc 4.0 server has under a
# readable name, and which of them Clyc lacks.
#   server-functions.txt          the names (4,132 on 2026-12-27; 494 of them
#                                 in the server's SUBLISP package)
#   server-functions-missing.txt  those outside SUBLISP that are no function,
#                                 macro or special operator in Clyc's package
# The server is asked with (apropos ""), which prints "NAME [FUNCTION]" for
# each; its internal functions have names like |S#12553| and are left out
# (47,405 of them). CDO-ALL-SYMBOLS and CDO-SYMBOLS are not implemented there
# and drop it into its debugger. About 30 seconds. Remove a name from the
# missing list when it is written, or run this again.
C=/home/blake/Backup/Cyc; T=$C/clyc/tools/tests; W=$(mktemp -d /tmp/clyc-fns.XXXXXX)
echo '(clet ((msg nil) (v nil)) (catch-error-message (msg) (csetq v (apropos ""))) (print (list :APR msg v)))
(halt-cyc-image)' > $W/q.subl
timeout 120 $C/opencyc-4.0/start.sh --isolated < $W/q.subl 2>&1 | head -c 100000000 > $W/out
grep -a ' \[FUNCTION\]$' $W/out | sed 's/^CYC([0-9]*): //; s/ \[FUNCTION\]$//' | grep -v '^|S#' | sort -u > $W/named
[ $(wc -l < $W/named) -gt 3000 ] || { echo "the server gave too few names; see $W/out"; exit 1; }
tr 'A-Z' 'a-z' < $W/named | sort -u > $T/server-functions.txt
python3 - $W <<'P'
import sys
W=sys.argv[1]
names=[l.rstrip('\n') for l in open(W+'/named') if l.strip() and not l.startswith('SUBLISP::')]
def q(n): return '"'+n.replace('\\','\\\\').replace('"','\\"')+'"'
open(W+'/chk.lisp','w').write('(in-package :clyc)\n(dolist (n (list '+' '.join(q(n) for n in names)+')) (let ((s (find-symbol n :clyc))) (format t "~&~a ~a~%" (if (and s (fboundp s)) "HAS" "LACKS") n)))\n')
P
$C/clyc/tools/run-forms.sh $W/chk.lisp 120 300 2>&1 | grep -a '^LACKS ' | awk '{print $2}' | tr 'A-Z' 'a-z' | sort -u > $T/server-functions-missing.txt
wc -l $T/server-functions.txt $T/server-functions-missing.txt | head -2
rm -rf "${W:?}"

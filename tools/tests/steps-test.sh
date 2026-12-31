#!/bin/bash
# steps-test.sh NAME [--server]: run NAME-clyc.lisp on Clyc and compare its
# (:TAG ...) lines with the OpenCyc server's, kept in NAME-server.out.
# NAME is assert, nart, hooks, preds, terms, forward, edit, rulekinds, skolems, directives, badasserts, transkinds, fwdkinds, relfam, commkinds, metafam, negfam, posfam, mtfam, fnfam, tmsfam, rulefam, typefam, typefam2, typefam3, colfam, qfam, apifam, tvafam, strfam, killfam, sdcfam, quotfam, kernfam, timefam, asrtfam, metamt or namefam. --server runs
# NAME-server.subl on the server again and rewrites that file (about 20 s).
# Prints each line that differs (S server, C Clyc) and a count. A line the
# server's printer cut after 100 elements (it ends in " ...)") is compared as
# far as it goes.
C=/home/blake/Backup/Cyc; T=$C/clyc/tools/tests; n=$1
if [ "$2" = --server ]; then
  $T/check-names.sh $T/$n-server.subl || exit 1
  timeout 300 $C/opencyc-4.0/start.sh --isolated < $T/$n-server.subl 2>&1 | grep '^(:' | sed 's/ *\[Time: [0-9.]* secs\] *$//; s/ *$//' | uniq > $T/$n-server.out
fi
W=$(mktemp /tmp/clyc-steps.XXXXXX)
$C/clyc/tools/run-forms.sh $T/$n-clyc.lisp 600 100000 | grep '^(:' | sed 's/ *$//' > $W
# A skolem function's name ends in a random number on both systems.
sed -i 's/SKF-[0-9]*/SKF-N/g' $W
paste -d'\n' <(sed 's/SKF-[0-9]*/SKF-N/g' $T/$n-server.out) $W | awk 'NR%2==1{s=$0;next}{ if (s==$0) m++; else if (s ~ / \.\.\.\)$/ && substr($0,1,length(s)-4)==substr(s,1,length(s)-4)) m++; else {print "S " s; print "C " $0} } END{print "SAME " m+0 " of " NR/2}'
rm -f "${W:?}"

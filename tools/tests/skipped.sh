#!/bin/bash
# skipped.sh: run the queries of the answer sets in one Clyc image and print
# what the planner had to skip because it reached stripped code, most frequent
# first: the count, then the module or function and the missing-larkc number
# (:UNDEFINED for a function that has no body at all). About twenty minutes.
# An empty list means no query in the sets touched stripped code.
# SWALLOWED lines are the errors that inferences met and hid (halt reason
# :uninitialized), by message.
C=/home/blake/Backup/Cyc; T=$C/clyc/tools/tests
W=$(mktemp /tmp/clyc-skipped.XXXXXX)
{ echo '(in-package :clyc)'; echo '(setf *print-pretty* nil)'
  # every answer set, with its own query properties
  for f in $T/*-queries.txt; do
    n=$(basename $f -queries.txt); props=nil
    [ -f $T/$n-props.txt ] && props="(quote $(cat $T/$n-props.txt))"
    while IFS= read -r q; do [ -n "$q" ] && printf '(ignore-errors (new-cyc-query (quote %s) #$EverythingPSC %s))\n' "$q" "$props"; done < $f
  done
  echo '(maphash (lambda (k v) (format t "~%SWALLOWED ~d ~a" v k)) *clyc-swallowed-inference-errors*)'
  echo '(let (l) (maphash (lambda (k v) (push (cons v k) l)) *missing-larkc-skipped*) (dolist (x (sort l (function >) :key (function car))) (format t "~%SKIPPED ~d ~s" (car x) (cdr x))))'
} > "$W"
$C/clyc/tools/run-forms.sh "$W" 3000 100000 2>&1 | grep -a '^SKIPPED \|^SWALLOWED '
rm -f "${W:?}"

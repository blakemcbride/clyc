#!/bin/bash
# swallowed-answers.sh [NAME ...]: ask every sentence of the question sets of
# the answers tests (tools/tests/NAME-queries.txt, with NAME-props.txt and
# NAME-mt.txt as answers-test.sh uses them; all sets, or the ones named) on
# Clyc and print, for each set, the errors its inferences swallowed (message
# and count), the stripped code the planner skipped, and the first three
# questions that met each. Needs no server. An inference that meets an error
# ends quietly with no answers and the halt reason :uninitialized, which an
# answers test cannot tell from "the server has no answers either".
C=/home/blake/Backup/Cyc; T=$C/clyc/tools/tests
. "$T/freeze.sh"
if [ -n "$1" ]; then list="$*"; else list=$(cd $T && ls *-queries.txt | sed 's/-queries.txt$//'); fi
for n in $list; do
  [ -f "$T/$n-queries.txt" ] || continue
  W=$(mktemp /tmp/clyc-swallowed.XXXXXX)
  props=nil; [ -f $T/$n-props.txt ] && props="(quote $(cat $T/$n-props.txt))"
  mt='#$EverythingPSC'; [ -f $T/$n-mt.txt ] && mt=$(cat $T/$n-mt.txt)
  { echo '(in-package :clyc)'
    echo '(setf *print-pretty* nil *print-circle* nil)'
    echo '(defvar *sw-seen* (make-hash-table :test (function equal)))'
    echo '(defun sw-ask (q mt props) (ignore-errors (new-cyc-query q mt props)) (maphash (lambda (k v) (let ((old (gethash k *sw-seen* (cons 0 0)))) (when (and (> v (car old)) (< (cdr old) 3)) (format t "~%WHERE ~a <= ~s" (subseq (princ-to-string k) 0 (min 80 (length (princ-to-string k)))) q)) (setf (gethash k *sw-seen*) (cons v (if (> v (car old)) (1+ (cdr old)) (cdr old)))))) *clyc-swallowed-inference-errors*))'
    while IFS= read -r q; do printf '(sw-ask (quote %s) %s %s)\n' "$q" "$mt" "$props"; done < $T/$n-queries.txt
    echo '(maphash (lambda (k v) (format t "~%SWALLOWED ~d ~a" v k)) *clyc-swallowed-inference-errors*)'
    echo '(maphash (lambda (k v) (format t "~%SKIPPED ~d ~s" v k)) *missing-larkc-skipped*)'
  } > "$W"
  out=$($C/clyc/tools/run-forms.sh "$W" 1500 100000 2>&1 | grep -a '^SWALLOWED \|^SKIPPED \|^WHERE \|^\*\*\* ERROR' | cut -c1-300)
  rm -f "${W:?}"
  [ -n "$out" ] && { echo "== $n"; echo "$out"; }
done
echo "SWALLOWED-DONE"

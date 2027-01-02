#!/bin/bash
# swallowed-forms.sh [NAME ...]: evaluate the forms of the forms tests
# (tools/tests/NAME-forms.txt; all of them, or the ones named) on Clyc and
# print, for each test, the errors its inferences swallowed (message and
# count), the stripped code the planner skipped, and the first three forms
# that met each. Needs no server. See swallowed-answers.sh.
C=/home/blake/Backup/Cyc; T=$C/clyc/tools/tests
. "$T/freeze.sh"
if [ -n "$1" ]; then list="$*"; else list=$(cd $T && ls *-forms.txt | sed 's/-forms.txt$//'); fi
for n in $list; do
  [ -f "$T/$n-forms.txt" ] || continue
  W=$(mktemp /tmp/clyc-swallowed.XXXXXX)
  { echo '(in-package :clyc)'
    echo '(setf *print-pretty* nil *print-circle* nil)'
    echo '(defvar *sw-seen* (make-hash-table :test (function equal)))'
    echo '(defun sw-note (q) (maphash (lambda (k v) (let ((old (gethash k *sw-seen* (cons 0 0)))) (when (and (> v (car old)) (< (cdr old) 3)) (format t "~%WHERE ~a <= ~a" (subseq (princ-to-string k) 0 (min 80 (length (princ-to-string k)))) (subseq q 0 (min 200 (length q))))) (setf (gethash k *sw-seen*) (cons v (if (> v (car old)) (1+ (cdr old)) (cdr old)))))) *clyc-swallowed-inference-errors*))'
    i=0; while IFS= read -r q; do i=$((i+1))
      if [ -e $T/$n-viaapi ]; then f="(cyc-api-eval (quote $q))"; else f="$q"; fi
      printf '(ignore-errors %s)\n(sw-note "form %d of %s")\n' "$f" "$i" "$n"
    done < $T/$n-forms.txt
    echo '(maphash (lambda (k v) (format t "~%SWALLOWED ~d ~a" v k)) *clyc-swallowed-inference-errors*)'
    echo '(maphash (lambda (k v) (format t "~%SKIPPED ~d ~s" v k)) *missing-larkc-skipped*)'
  } > "$W"
  out=$($C/clyc/tools/run-forms.sh "$W" 900 100000 2>&1 | grep -a '^SWALLOWED \|^SKIPPED \|^WHERE \|^\*\*\* ERROR' | cut -c1-300)
  rm -f "${W:?}"
  [ -n "$out" ] && { echo "== $n"; echo "$out"; }
done
echo "SWALLOWED-DONE"

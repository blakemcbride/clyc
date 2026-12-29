#!/bin/bash
# countforms-test.sh NAME [--server | --server-only]: evaluate each form of
# NAME-cforms.txt (one form to a line, good on both systems, for example
# (cyc-unassert '(...) #$SomeMt)), one after the other, on Clyc and compare
# with the server (kept in NAME-server.txt) what each did to the KB: what it
# returned (T or NIL) and the changes in the numbers of assertions,
# constants, function terms (NARTs) and deductions. The changes add up, on
# both systems, so one difference can show again in later lines. --server asks the OpenCyc 4.0
# server again; --server-only does that and stops. Prints the lines that
# differ (S server, C Clyc, with the term) and a count.
C=/home/blake/Backup/Cyc; T=$C/clyc/tools/tests; n=$1
W=$(mktemp -d /tmp/clyc-cforms.XXXXXX)
if [ "$2" = --server ] || [ "$2" = --server-only ]; then
  $T/check-names.sh $T/$n-cforms.txt || exit 1
  { i=0; while IFS= read -r q; do i=$((i+1)); printf '(clet ((msg nil) (a (assertion-count)) (c (constant-count)) (n (nart-count)) (d (deduction-count)) (r :err)) (catch-error-message (msg) (csetq r (cnot (null %s)))) (print (list :F %d r (- (assertion-count) a) (- (constant-count) c) (- (nart-count) n) (- (deduction-count) d))))\n' "$q" "$i"; done < $T/$n-cforms.txt
    echo '(halt-cyc-image)'; } > $W/ask.subl
  timeout 1500 $C/opencyc-4.0/start.sh --isolated < $W/ask.subl 2>&1 | grep -a '^(:F' | sed 's/ *\[Time: [0-9.]* secs\] *$//' | awk '!s[$0]++' > $T/$n-server.txt
  if [ "$2" = --server-only ]; then D="${W:?}"; rm -rf "$D"; echo "server lines $(wc -l < $T/$n-server.txt) of $(wc -l < $T/$n-cforms.txt)"; exit 0; fi
fi
{ echo '(in-package :clyc)'; echo '(setf *print-pretty* nil)'
  i=0; while IFS= read -r q; do i=$((i+1)); printf '(let* ((a (assertion-count)) (c (constant-count)) (n (nart-count)) (d (deduction-count)) (r (handler-case (not (null %s)) (error () :err)))) (print (list :F %d r (- (assertion-count) a) (- (constant-count) c) (- (nart-count) n) (- (deduction-count) d))))\n' "$q" "$i"; done < $T/$n-cforms.txt; } > $W/ask.lisp
$C/clyc/tools/run-forms.sh $W/ask.lisp 1400 400000 2>&1 | grep -a '^(:F' | sed 's/ *$//' > $W/clyc.txt
total=$(wc -l < $T/$n-cforms.txt); same=0; i=0
while IFS= read -r q; do i=$((i+1))
  s=$(grep -a "^(:F $i " $T/$n-server.txt | head -1 | sed 's/ *$//'); c=$(grep -a "^(:F $i " $W/clyc.txt | head -1)
  if [ -n "$s" ] && [ "$s" = "$c" ]; then same=$((same+1)); else echo "S $s"; echo "C $c   $q"; fi
done < $T/$n-cforms.txt
D="${W:?}"; rm -rf "$D"
echo "SAME $same of $total"

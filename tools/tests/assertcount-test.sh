#!/bin/bash
# assertcount-test.sh NAME [--server]: assert each sentence of
# NAME-sentences.txt (one to a line) in
# #$CurrentWorldDataCollectorMt-NonHomocentric on Clyc, then unassert it, and
# compare with the server (kept in NAME-server.txt) four values: what
# CYC-ASSERT returned, how many assertions the KB gained (the sentence and
# what forward rules and hooks drew from it), what CYC-UNASSERT returned and
# how many of them were left afterwards. --server asks the OpenCyc 4.0 server
# again (about 1 minute for 500 sentences; keep a file under 700, the server
# has 25 minutes); --server-only does that and stops. Prints the lines that differ
# (S server, C Clyc, with the sentence) and a count.
C=/home/blake/Backup/Cyc; T=$C/clyc/tools/tests; n=$1
M='#$CurrentWorldDataCollectorMt-NonHomocentric'
W=$(mktemp -d /tmp/clyc-acount.XXXXXX)
if [ "$2" = --server ] || [ "$2" = --server-only ]; then
  $T/check-names.sh $T/$n-sentences.txt || exit 1
  { i=0; while IFS= read -r q; do i=$((i+1)); printf '(clet ((msg nil) (a (assertion-count)) (r :err) (b nil) (u :err) (c nil)) (catch-error-message (msg) (csetq r (cyc-assert (quote %s) %s))) (csetq b (assertion-count)) (catch-error-message (msg) (csetq u (cyc-unassert (quote %s) %s))) (csetq c (assertion-count)) (print (list :F %d r (- b a) u (- c a))))\n' "$q" "$M" "$q" "$M" "$i"; done < $T/$n-sentences.txt
    echo '(halt-cyc-image)'; } > $W/ask.subl
  timeout 1500 $C/opencyc-4.0/start.sh --isolated < $W/ask.subl 2>&1 | grep -a '^(:F' | sed 's/ *\[Time: [0-9.]* secs\] *$//' | awk '!s[$0]++' > $T/$n-server.txt
  if [ "$2" = --server-only ]; then D="${W:?}"; rm -rf "$D"; echo "server lines $(wc -l < $T/$n-server.txt) of $(wc -l < $T/$n-sentences.txt)"; exit 0; fi
fi
{ echo '(in-package :clyc)'; echo '(setf *print-pretty* nil)'
  i=0; while IFS= read -r q; do i=$((i+1)); printf '(let* ((a (assertion-count)) (r (handler-case (cyc-assert (quote %s) %s) (error () :err))) (b (assertion-count)) (u (handler-case (cyc-unassert (quote %s) %s) (error () :err))) (c (assertion-count))) (print (list :F %d r (- b a) u (- c a))))\n' "$q" "$M" "$q" "$M" "$i"; done < $T/$n-sentences.txt; } > $W/ask.lisp
$C/clyc/tools/run-forms.sh $W/ask.lisp 1400 400000 2>&1 | grep -a '^(:F' | sed 's/ *$//' > $W/clyc.txt
total=$(wc -l < $T/$n-sentences.txt); same=0; i=0
while IFS= read -r q; do i=$((i+1))
  s=$(grep -a "^(:F $i " $T/$n-server.txt | head -1 | sed 's/ *$//'); c=$(grep -a "^(:F $i " $W/clyc.txt | head -1)
  if [ -n "$s" ] && [ "$s" = "$c" ]; then same=$((same+1)); else echo "S $s"; echo "C $c   $q"; fi
done < $T/$n-sentences.txt
D="${W:?}"; rm -rf "$D"
echo "SAME $same of $total"

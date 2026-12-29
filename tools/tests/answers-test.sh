#!/bin/bash
# answers-test.sh NAME [--server]: compare Clyc's full answers with the server's
# for the query sentences in NAME-queries.txt (one to a line, asked in
# #$EverythingPSC). If there is a file NAME-props.txt it holds the query
# properties, such as (:max-transformation-depth 1), for both systems.
# If there is a file NAME-mt.txt it holds the microtheory to ask in.
# The server's answers are kept in NAME-server.txt;
# --server asks the OpenCyc 4.0 server again and rewrites that file (every
# constant must exist in the KB, or the server stops in its debugger).
# The order of the answers does not count. Prints each query whose answers
# differ (S server, C Clyc) and a count.
# CLYC_SET in the environment is a Lisp form evaluated before the queries
# (a switch to try, such as (setf *clyc-count-costly-tactics-in-lookahead?* nil)).
C=/home/blake/Backup/Cyc; T=$C/clyc/tools/tests; n=$1
W=$(mktemp -d /tmp/clyc-answers.XXXXXX)
props=nil; [ -f $T/$n-props.txt ] && props="(quote $(cat $T/$n-props.txt))"
mt='#$EverythingPSC'; [ -f $T/$n-mt.txt ] && mt=$(cat $T/$n-mt.txt)
if [ "$2" = --server ]; then
  $T/check-names.sh $T/$n-queries.txt || exit 1
  { while IFS= read -r q; do printf '(clet ((*print-length* nil) (*print-level* nil)) (print (list :A (quote %s) (new-cyc-query (quote %s) %s %s))) nil)\n' "$q" "$q" "$mt" "$props"; done < $T/$n-queries.txt; echo '(halt-cyc-image)'; } > $W/ask.subl
  # An answer with a line break inside a string comes out on several lines:
  # they are put back together, with \n for the break, before the lines
  # that are not answers are dropped. (Without this the answer line was cut
  # at the break, on each system at a different answer.)
  # capped: a server in its debugger at the end of input prints without end
  timeout 1200 $C/opencyc-4.0/start.sh --isolated < $W/ask.subl 2>&1 | head -c 400000000 > $W/server.out
  awk '/^\(:A/ {rec=$0; inrec=1; if (rec ~ /\[Time: [0-9.]+ secs\] *$/) {print rec; inrec=0}; next}
       inrec {rec=rec "\\n" $0; if ($0 ~ /\[Time: [0-9.]+ secs\] *$/) {print rec; inrec=0}}' $W/server.out | sed 's/ *\[Time: [0-9.]* secs\] *$//' > $T/$n-server.txt
fi
{ echo '(in-package :clyc)'
  echo "(setf *print-pretty* nil *print-circle* nil *read-default-float-format* 'double-float)"
  echo '(defun one-line (string) (with-output-to-string (out) (loop for char across string do (if (char= char #\Newline) (write-string "\\n" out) (write-char char out)))))'
  [ -n "$CLYC_SET" ] && echo "$CLYC_SET"
  while IFS= read -r q; do
    printf '(handler-case (format t "~%%~a~%%" (one-line (format nil "(:A ~s ~s)" (quote %s) (new-cyc-query (quote %s) %s %s)))) (error (e) (format t "~%%(:A ~s :ERROR ~a)~%%" (quote %s) (remove #\\Newline (princ-to-string e)))))\n' "$q" "$q" "$mt" "$props" "$q"
  done < $T/$n-queries.txt; } > $W/ask.lisp
$C/clyc/tools/run-forms.sh $W/ask.lisp 600 100000000 | grep '^(:A' > $W/clyc.txt
[ -n "$KEEP" ] && cp $W/clyc.txt "$KEEP"
paste -d'\n' <($T/sort-answers.py < $T/$n-server.txt) <($T/sort-answers.py < $W/clyc.txt) | awk 'NR%2==1{s=$0;next}{ if (s==$0) m++; else {print "S " s; print "C " $0} } END{print "SAME " m " of " NR/2}'
rm -f "${W:?}"/ask.subl "${W:?}"/ask.lisp "${W:?}"/clyc.txt "${W:?}"/server.out; rmdir "${W:?}"

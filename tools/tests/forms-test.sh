#!/bin/bash
# forms-test.sh NAME [--server]: evaluate each form in NAME-forms.txt (one to
# a line) on Clyc and compare the values with the server's, kept in
# NAME-server.txt. A value that is a list is compared in any order.
# --server evaluates the forms on the OpenCyc 4.0 server again and rewrites
# that file. A form that signals an error there is saved as :ERROR; an
# undefined function still stops the server in its debugger, so use only
# functions it has.
# Prints each form whose value differs (F the form, S server, C Clyc) and a
# count.
C=/home/blake/Backup/Cyc; T=$C/clyc/tools/tests; n=$1
# qprops3 has 800 queries, some of which run to their time limit
[ "$n" = qprops3 ] && FORMS_TIMEOUT=${FORMS_TIMEOUT:-1500}
W=$(mktemp -d /tmp/clyc-forms.XXXXXX)
if [ "$2" = --server ]; then
  $T/check-names.sh $T/$n-forms.txt || exit 1
  { i=0; while IFS= read -r q; do i=$((i+1)); printf '(clet ((*print-length* nil) (*print-level* nil) (msg nil) (v nil)) (catch-error-message (msg) (csetq v %s)) (print (fif msg (list :A %d :ERROR) (list :A %d v))) nil)\n' "$q" "$i" "$i"; done < $T/$n-forms.txt; echo '(halt-cyc-image)'; } > $W/ask.subl
  timeout ${FORMS_TIMEOUT:-600} $C/opencyc-4.0/start.sh --isolated < $W/ask.subl 2>&1 | grep '^(:A' | sed 's/ *\[Time: [0-9.]* secs\] *$//' > $T/$n-server.txt
fi
# Clyc prints function terms and assertions as the server does.
{ echo '(in-package :clyc)'
  echo "(setf *print-pretty* nil *print-circle* nil *read-default-float-format* 'double-float)"
  cat <<'L'
(defun ft-write (x out)
  (cond ((nart-p x) (write-string "#<" out) (ft-write (nart-hl-formula x) out) (write-string ">" out))
        ((assertion-p x) (write-string "#<AS:" out) (ft-write (if (gaf-assertion? x) (gaf-formula x) (assertion-el-formula x)) out) (write-string ":" out) (ft-write (assertion-mt x) out) (write-string ">" out))
        ((and (consp x) (eq (car x) 'quote) (consp (cdr x)) (null (cddr x))) (write-string "'" out) (ft-write (cadr x) out))
        ((consp x) (write-string "(" out)
         (loop for rest on x for first = t then nil
               do (unless first (write-string " " out)) (ft-write (car rest) out)
                  (when (and (cdr rest) (atom (cdr rest))) (write-string " . " out) (ft-write (cdr rest) out)))
         (write-string ")" out))
        (t (prin1 x out))))
(defun ft-line (n value) (format t "~%(:A ~d " n) (ft-write value *standard-output*) (format t ")~%"))
L
  # With a file NAME-viaapi beside the forms, Clyc evaluates each form as its
  # API server would (cyc-api-eval), not as Lisp source: SubL's argument
  # order for make-hash-table and make-string is known only there.
  i=0; while IFS= read -r q; do i=$((i+1))
    if [ -e $T/$n-viaapi ]; then q="(cyc-api-eval (quote $q))"; fi
    printf '(handler-case (ft-line %d %s) (error (e) (format t "~%%(:A %d :ERROR ~a)~%%" (remove #\\Newline (princ-to-string e)))))\n' "$i" "$q" "$i"
  done < $T/$n-forms.txt; } > $W/ask.lisp
$C/clyc/tools/run-forms.sh $W/ask.lisp ${FORMS_TIMEOUT:-600} 100000000 | grep '^(:A' > $W/clyc.txt
# A skolem function's name ends in a random number on both systems; an
# abduced term names the number of its problem store and its own number in
# the session.
# (a decimal's exponent is E on the server and e in SBCL: 1.49896229E8)
norm() { sed 's/\([0-9]\.[0-9][0-9]*\)e\(-\{0,1\}[0-9]\)/\1E\2/g; s/SKF-[0-9]*/SKF-N/g; s/CycProblemStoreFn [0-9][0-9]*/CycProblemStoreFn N/g; s/\(AbducedTermFn (#\$CycProblemStoreFn N) [^ ]* \)[0-9]*/\1N/g'; }
paste -d'\n' <(norm < $T/$n-server.txt | $T/sort-answers.py) <(norm < $W/clyc.txt | $T/sort-answers.py) | awk -v forms=$T/$n-forms.txt 'BEGIN{while ((getline line < forms) > 0) f[++k]=line} NR%2==1{s=$0;next}{ c=$0; if (s ~ /^\(:A [0-9]+ :ERROR\)$/) sub(/ :ERROR.*/, " :ERROR)", c); if (s==c) m++; else {print "F " f[NR/2]; print "S " s; print "C " $0} } END{print "SAME " m+0 " of " NR/2}'
rm -f "${W:?}"/ask.subl "${W:?}"/ask.lisp "${W:?}"/clyc.txt; rmdir "${W:?}"

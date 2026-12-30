#!/bin/bash
# deds.sh NAME N: evaluate line N of NAME-cforms.txt alone, on the OpenCyc
# server and on Clyc, and print the supports of every deduction it made
# (S server, C Clyc), sorted. For a difference in the deduction count of a
# countforms test. Deductions that fail to print on the server are left out.
# Needs CLYC_FROZEN_CORE. About 40 s. The first 3,000 deductions are printed;
# DEDS_MAX=N for more (and DEDS_TIMEOUT=SECONDS for the server, default 200).
C=/home/blake/Backup/Cyc; T=$C/clyc/tools/tests; n=$1; k=$2
D=$(mktemp -d); form=$(sed -n "${k}p" $T/$n-cforms.txt)
echo "$form" > $D/one.txt
$T/check-names.sh $D/one.txt | grep -q 'Not in the KB' && { echo "unknown name"; exit 1; }
{ echo '(csetq *d0* (deduction-count))'
  echo "(print (list :R $form))"
  echo '(cdotimes (k '"${DEDS_MAX:-3000}"') (clet ((d (find-deduction-by-id (+ k *d0* -3))) (msg nil)) (pwhen d (catch-error-message (msg) (print (list :D (deduction-supports d)))) (pwhen msg (print (list :D :UNPRINTED (catch-error-message (m2) (deduction-assertion d))))))))'
  echo '(halt-cyc-image)'; } > $D/s.subl
timeout ${DEDS_TIMEOUT:-200} $C/opencyc-4.0/start.sh --isolated < $D/s.subl 2>&1 | grep -a '^(:D' | sed 's/ *\[Time: [0-9.]* secs\] *$//; s/ *$//' | sort > $D/s.out
{ echo '(in-package :clyc)'; echo '(setf *print-pretty* nil)'
  echo '(defvar *d0* (deduction-count))'
  echo "(print (list :R $form))"
  echo '(dotimes (k '"${DEDS_MAX:-3000}"') (let ((d (ignore-errors (find-deduction-by-id (+ k *d0* -3))))) (when d (ignore-errors (format t "~&(:D (~{~a~^ ~}))~%" (mapcar (lambda (x) (cond ((assertion-p x) (format nil "~s:~s" (nart-expand (assertion-formula x)) (nart-expand (assertion-mt x)))) ((kb-hl-support-p x) (format nil "~s" (nart-expand (kb-hl-support-hl-support x)))) (t (format nil "~s" (nart-expand x))))) (deduction-supports d)))))))'; } > $D/c.lisp
CLYC_JOURNAL=$D/j.lisp CLYC_WORLD=$D/w.core $C/clyc/tools/run-forms.sh $D/c.lisp ${DEDS_TIMEOUT:-300} 400000000 2>&1 | grep -a '^(:D' | sed 's/ *$//' | sort > $D/c.out
norm() { python3 $T/deds-norm.py < "$1" | sort; }
norm $D/s.out > $D/s.n; norm $D/c.out > $D/c.n
echo "server $(wc -l < $D/s.n) clyc $(wc -l < $D/c.n) deductions (up to 3 older ones included)"
comm -23 $D/s.n $D/c.n | sed 's/^/S /'; comm -13 $D/s.n $D/c.n | sed 's/^/C /'
echo "files in $D"

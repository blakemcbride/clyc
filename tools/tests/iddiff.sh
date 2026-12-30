#!/bin/bash
# iddiff.sh NAME N [SHOW]: for the Nth form of NAME-cforms.txt (or the Nth
# term of NAME-terms.txt, which is killed), find exactly which deductions and
# assertions it removes on the server and not in Clyc, and the reverse. Both
# systems evaluate the first N-1 forms, then the Nth, and the ids that are
# gone afterwards are compared (after loading, assertion and deduction ids
# are the same on both systems; objects made by the earlier forms are not
# compared). Prints up to SHOW (default 8) of each with Clyc's description
# of the object before the Nth form. Starts the server (--isolated) once:
# about two minutes. Also lists the assertions the Nth form makes on one
# system and not on the other (:NEW lines). The way down from a line of killcount-test.sh or
# countforms-test.sh that differs.
C=/home/blake/Backup/Cyc; T=$C/clyc/tools/tests; n=$1; N=$2; SHOW=${3:-8}
W=$(mktemp -d /tmp/clyc-iddiff.XXXXXX)
if [ -f $T/$n-cforms.txt ]; then cp $T/$n-cforms.txt $W/forms; else sed 's/^\(.*\)$/(cyc-kill \1)/' $T/$n-terms.txt > $W/forms; fi
head -$((N-1)) $W/forms > $W/pre; sed -n "${N}p" $W/forms > $W/nth
[ -s $W/nth ] || { echo "no form $N"; exit 1; }
$T/check-names.sh $W/forms || exit 1
{ while IFS= read -r q; do printf '(clet ((msg nil)) (catch-error-message (msg) %s))\n' "$q"; done < $W/pre
  echo '(csetq *idd-old* nil)'
  echo '(cdotimes (k 30000) (pif (find-assertion-by-id (+ k 1889842)) (cpush (+ k 1889842) *idd-old*) nil))'
  echo '(csetq *idd-oldd* nil)'
  echo '(cdotimes (k 60000) (pif (find-deduction-by-id (+ k 337085)) (cpush (+ k 337085) *idd-oldd*) nil))'
  printf '(clet ((*print-length* nil) (d0 nil) (a0 nil) (gone nil) (agone nil) (msg nil)) (cdotimes (i 337085) (pif (null (find-deduction-by-id i)) (cpush i d0) nil)) (cdotimes (i 1889842) (pif (null (find-assertion-by-id i)) (cpush i a0) nil)) (catch-error-message (msg) %s) (cdotimes (i 337085) (pif (null (find-deduction-by-id i)) (cpush i gone) nil)) (cdotimes (i 1889842) (pif (null (find-assertion-by-id i)) (cpush i agone) nil)) (print (list :GONE (set-difference gone d0))) (print (list :AGONE (set-difference agone a0))))\n' "$(cat $W/nth)"
  echo '(cdotimes (k 30000) (clet ((a (find-assertion-by-id (+ k 1889842)))) (pif (cand a (null (member (+ k 1889842) *idd-old*))) (print (list :NEW (assertion-formula a) (assertion-mt a) (asserted-assertion? a) (length (assertion-arguments a)))) nil)))'
  echo '(cdotimes (k 60000) (clet ((d (find-deduction-by-id (+ k 337085)))) (pif (cand d (null (member (+ k 337085) *idd-oldd*))) (clet ((msg nil)) (catch-error-message (msg) (print (list :NEWDED (assertion-formula (deduction-assertion d)) (assertion-mt (deduction-assertion d)))))) nil)))'
  echo '(halt-cyc-image)'; } > $W/ask.subl
# The output is capped: a form that drops the server into its debugger at the
# end of its input makes it print the restart menu without end (19 GB in ten
# minutes, 2026-12-29).
timeout 1500 $C/opencyc-4.0/start.sh --isolated < $W/ask.subl 2>&1 | head -c 400000000 > $W/srvout
grep -a '^(:GONE\|^(:AGONE' $W/srvout | sed 's/ *\[Time: [0-9.]* secs\] *$//' | awk '!s[substr($0,1,7)]++' > $W/srv
grep -a '^(:NEW ' $W/srvout | sed 's/ *\[Time: [0-9.]* secs\] *$//; :a; s/#<\((#\$[^<>]*)\)>/\1/; ta; s/ *$//' | sort -u > $W/srvnew
# a new deduction is listed once for each time it is printed: the server echoes
# every value, so its lines are halved by keeping every second one
grep -a '^(:NEWDED ' $W/srvout | grep -a -v 'Time: ' | sed ':a; s/#<\((#\$[^<>]*)\)>/\1/; ta; s/ *$//' | sort > $W/srvnewd
{ echo '(in-package :clyc)'; echo '(setf *print-pretty* nil)'
  while IFS= read -r q; do printf '(ignore-errors %s)\n' "$q"; done < $W/pre
  cat <<LISP
(defun idd-show (x) (cond ((assertion-p x) (if (valid-assertion x) (list (assertion-formula x) (assertion-mt x) (if (asserted-assertion? x) :asserted :deduced)) :dead)) ((hl-support-p x) x) ((kb-hl-support-p x) (list :kbhl (kb-hl-support-id x) (ignore-errors (kb-hl-support-hl-support x)))) (t (princ-to-string x))))
(defparameter *idd-d* (make-hash-table))
(defparameter *idd-a* (make-hash-table))
(defparameter *idd-old* nil)
(dotimes (k 30000) (when (find-assertion-by-id (+ k 1889842)) (push (+ k 1889842) *idd-old*)))
(defparameter *idd-oldd* nil)
(dotimes (k 60000) (when (find-deduction-by-id (+ k 337085)) (push (+ k 337085) *idd-oldd*)))
(let ((d0 nil) (a0 nil) (gone nil) (agone nil))
  (dotimes (i 337085) (let ((d (find-deduction-by-id i))) (if d (setf (gethash i *idd-d*) (ignore-errors (list (idd-show (deduction-assertion d)) (mapcar #'idd-show (deduction-supports d))))) (push i d0))))
  (dotimes (i 1889842) (let ((a (find-assertion-by-id i))) (if a (setf (gethash i *idd-a*) a) (push i a0))))
  (ignore-errors $(cat $W/nth))
  (dotimes (i 337085) (unless (find-deduction-by-id i) (push i gone)))
  (dotimes (i 1889842) (unless (find-assertion-by-id i) (push i agone)))
  (print (list :GONE (set-difference gone d0)))
  (print (list :AGONE (set-difference agone a0)))
  (dotimes (k 30000) (let ((a (find-assertion-by-id (+ k 1889842)))) (when (and a (not (member (+ k 1889842) *idd-old*))) (print (list :NEW (nart-expand (assertion-formula a)) (nart-expand (assertion-mt a)) (asserted-assertion? a) (length (assertion-arguments a))))))))
(dotimes (k 60000) (let ((d (find-deduction-by-id (+ k 337085)))) (when (and d (not (member (+ k 337085) *idd-oldd*))) (ignore-errors (print (list :NEWDED (nart-expand (assertion-formula (deduction-assertion d))) (nart-expand (assertion-mt (deduction-assertion d)))))))))
LISP
} > $W/ask.lisp
# the descriptions of assertions are wanted only for the few that differ, and
# an assertion that is gone cannot be described afterwards: so a second pass
python3 - $W <<'PY'
import re,sys
W=sys.argv[1]
def ids(tag):
    t=open(W+'/srv').read(); m=re.search(r'\(:%s (NIL|\((.*?)\))\)'%tag,t,re.S)
    return set(int(x) for x in ((m and m.group(2)) or '').split())
open(W+'/srvd','w').write(' '.join(map(str,sorted(ids('GONE')))))
open(W+'/srva','w').write(' '.join(map(str,sorted(ids('AGONE')))))
PY
$C/clyc/tools/run-forms.sh $W/ask.lisp 1400 900000 > $W/clyout 2>&1
grep -a '^(:GONE\|^(:AGONE' $W/clyout > $W/cly
grep -a '^(:NEW ' $W/clyout | sed 's/\([0-9]\)d0\([ )]\)/\1\2/g; s/ *$//' | sort -u > $W/clynew
grep -a '^(:NEWDED ' $W/clyout | sed 's/\([0-9]\)d0\([ )]\)/\1\2/g; s/ *$//' | sort > $W/clynewd
echo "NEW assertions: server $(wc -l < $W/srvnew) clyc $(wc -l < $W/clynew); < only server, > only clyc"
diff $W/srvnew $W/clynew | grep '^[<>]' | head -$((SHOW*2)) | cut -c1-${IDDIFF_WIDTH:-600}
echo "NEW deductions: server $(wc -l < $W/srvnewd) clyc $(wc -l < $W/clynewd); < only server, > only clyc"
diff $W/srvnewd $W/clynewd | grep '^[<>]' | head -$((SHOW*2)) | cut -c1-${IDDIFF_WIDTH:-600}
python3 - $W <<'PY'
import re,sys
W=sys.argv[1]
def ids(f,tag):
    t=open(W+'/'+f).read(); m=re.search(r'\(:%s (NIL|\((.*?)\))\)'%tag,t,re.S)
    return set(int(x) for x in ((m and m.group(2)) or '').split())
out=[]
for tag in ('GONE','AGONE'):
    s=ids('srv',tag); c=ids('cly',tag)
    print(tag,'server',len(s),'clyc',len(c),'only server',len(s-c),'only clyc',len(c-s))
    out.append((tag,sorted(s-c),sorted(c-s)))
open(W+'/diff','w').write(repr(out))
PY
{ echo '(in-package :clyc)'; echo '(setf *print-pretty* nil)'
  while IFS= read -r q; do printf '(ignore-errors %s)\n' "$q"; done < $W/pre
  python3 - $W $SHOW <<'PY'
import sys
W=sys.argv[1]; show=int(sys.argv[2]); out=eval(open(W+'/diff').read())
print("(defun idd-show (x) (cond ((assertion-p x) (if (valid-assertion x) (list (assertion-formula x) (assertion-mt x) (if (asserted-assertion? x) :asserted :deduced)) :dead)) ((hl-support-p x) x) ((kb-hl-support-p x) (list :kbhl (kb-hl-support-id x) (ignore-errors (kb-hl-support-hl-support x)))) (t (princ-to-string x))))")
for tag,s,c in out:
    for who,l in (('S',s),('C',c)):
        for i in l[:show]:
            if tag=='GONE':
                print('(let ((d (find-deduction-by-id %d))) (format t "~%%ONLY-%s deduction %d ~S~%%" (and d (ignore-errors (list (idd-show (deduction-assertion d)) (mapcar (function idd-show) (deduction-supports d)))))))'%(i,who,i))
            else:
                print('(let ((a (find-assertion-by-id %d))) (format t "~%%ONLY-%s assertion %d ~S~%%" (and a (idd-show a))))'%(i,who,i))
PY
} > $W/show.lisp
if grep -q "ONLY-" $W/show.lisp; then $C/clyc/tools/run-forms.sh $W/show.lisp 1400 900000 2>&1 | grep -a '^ONLY-' | cut -c1-${IDDIFF_WIDTH:-600}; fi
D="${W:?}"; rm -rf "$D"

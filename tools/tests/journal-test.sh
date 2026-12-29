#!/bin/bash
# journal-test.sh: a check of the journal that needs no server. The steps of
# eleven step tests (without their final kill) are run with the journal on,
# which makes several hundred changes of every kind; the journal is then
# replayed in a fresh image, and the two resulting KBs are compared: the
# counts of constants, function terms and assertions, and every assertion
# beyond the KB's own, as text. Prints JOURNAL lines and the differences.
# The last part does the same through a saved world. About six minutes.
C=/home/blake/Backup/Cyc; T=$C/clyc/tools/tests
W=$(mktemp -d /tmp/clyc-journal.XXXXXX)
fingerprint='
(defun kb-fingerprint (file base)
  (let ((lines nil) (*print-pretty* nil) (*print-circle* nil))
    (loop for id from base below (id-index-next-id *assertion-from-id*)
          for a = (find-assertion-by-id id)
          when (and a (valid-assertion? a))
            do (push (prin1-to-string (list (ignore-errors (assertion-el-formula a)) (assertion-mt a)
                                            (assertion-truth a) (assertion-strength a) (assertion-direction a)
                                            (and (asserted-assertion? a) :asserted)))
                     lines))
    (with-open-file (out file :direction :output :if-exists :supersede)
      (dolist (line (sort lines (function string<))) (write-line line out)))
    (format t "~&JOURNAL constants ~d narts ~d assertions ~d new ~d~%"
            (constant-count) (nart-count) (assertion-count) (length lines))))
'
{ echo '(in-package :clyc)'
  echo '(setf *inference-debug?* nil *print-circle* nil *print-pretty* nil)'
  echo "$fingerprint"
  echo '(defvar *journal-base* (id-index-next-id *assertion-from-id*))'
  echo "(open-kb-journal \"$W/journal.lisp\")"
  for n in terms preds rulekinds skolems forward2 hooks assert nart edit chains directives; do
    grep -v '^(in-package\|(pr (list :kill\|(print (list :kill\|^(setf \*inference-debug' $T/$n-clyc.lisp
  done
  echo '(close-kb-journal)'
  echo "(kb-fingerprint \"$W/a.txt\" *journal-base*)"
  echo "(with-open-file (out \"$W/base.txt\" :direction :output) (prin1 *journal-base* out))"
} > $W/one.lisp
{ echo '(in-package :clyc)'
  echo '(setf *print-circle* nil *print-pretty* nil)'
  echo "$fingerprint"
  echo '(defvar *journal-base* (id-index-next-id *assertion-from-id*))'
  echo "(multiple-value-bind (applied failed) (handler-bind ((warning (function muffle-warning))) (replay-kb-journal \"$W/journal.lisp\")) (format t \"~&JOURNAL replayed ~d failed ~d~%\" applied failed))"
  echo "(kb-fingerprint \"$W/b.txt\" *journal-base*)"
} > $W/two.lisp
$C/clyc/tools/run-forms.sh $W/one.lisp 900 100000 2>&1 | grep -a '^JOURNAL' | sed 's/^JOURNAL/JOURNAL made    /'
echo "JOURNAL entries $(grep -c . $W/journal.lisp)"
$C/clyc/tools/run-forms.sh $W/two.lisp 900 100000 2>&1 | grep -a '^JOURNAL' | sed 's/^JOURNAL constants/JOURNAL replayed constants/'
# skolem functions and hypothetical terms get a random number in their names
sed 's/SKF-[0-9]*/SKF-N/g' $W/a.txt | sort > $W/a2.txt
sed 's/SKF-[0-9]*/SKF-N/g' $W/b.txt | sort > $W/b2.txt
echo "JOURNAL only-in-first $(comm -23 $W/a2.txt $W/b2.txt | wc -l) only-in-replay $(comm -13 $W/a2.txt $W/b2.txt | wc -l)"
comm -23 $W/a2.txt $W/b2.txt | head -15 | cut -c1-230 | sed 's/^/FIRST  /'
comm -13 $W/a2.txt $W/b2.txt | head -15 | cut -c1-230 | sed 's/^/REPLAY /'
# The same through a saved world: a world is saved with the first half of the
# journal in it, and then started with the whole journal, of which it must
# replay only the second half. Skipped with NOWORLD=1 (it writes 700 MB).
if [ -z "$NOWORLD" ]; then
  half=$(( $(grep -c . $W/journal.lisp) / 2 ))
  head -$half $W/journal.lisp > $W/j.lisp
  CLYC_JOURNAL=$W/j.lisp CLYC_WORLD=$W/world.core timeout 900 $C/clyc/tools/clyc.sh --no-extensions --save-world < /dev/null > $W/save.log 2>&1
  cp $W/journal.lisp $W/j.lisp
  { echo '(in-package :clyc)'
    echo '(setf *print-circle* nil *print-pretty* nil)'
    echo "$fingerprint"
    echo "(kb-fingerprint \"$W/c.txt\" $(cat $W/base.txt))"
    echo '(sb-ext:exit :abort t)'
  } > $W/three.lisp
  CLYC_JOURNAL=$W/j.lisp CLYC_WORLD=$W/world.core timeout 900 $C/clyc/tools/clyc.sh --no-extensions $W/three.lisp < /dev/null 2>&1 | grep -a '^JOURNAL\|world started\|journal ' | sed 's/^JOURNAL constants/JOURNAL from-world constants/' | cut -c1-200
  sed 's/SKF-[0-9]*/SKF-N/g' $W/c.txt | sort > $W/c2.txt
  echo "JOURNAL world: only-in-first $(comm -23 $W/a2.txt $W/c2.txt | wc -l) only-from-world $(comm -13 $W/a2.txt $W/c2.txt | wc -l)"
  comm -23 $W/a2.txt $W/c2.txt | head -10 | cut -c1-230 | sed 's/^/FIRST  /'
  comm -13 $W/a2.txt $W/c2.txt | head -10 | cut -c1-230 | sed 's/^/WORLD  /'
  rm -f "${W:?}"/world.core "${W:?}"/world.core.extensions "${W:?}"/j.lisp "${W:?}"/three.lisp "${W:?}"/c.txt "${W:?}"/c2.txt "${W:?}"/save.log
fi
[ -n "$KEEPJ" ] && cp $W/journal.lisp $W/a2.txt $W/b2.txt "$KEEPJ"/
rm -f "${W:?}"/one.lisp "${W:?}"/two.lisp "${W:?}"/journal.lisp "${W:?}"/a.txt "${W:?}"/b.txt "${W:?}"/a2.txt "${W:?}"/b2.txt "${W:?}"/base.txt; rmdir "${W:?}"

#!/bin/bash
# dumpserver-test.sh: the OpenCyc server started on a dump that Clyc wrote.
#   1. dumpkb-a.lisp changes the KB in Clyc (new terms, a forward rule and its
#      conclusions, kills) and writes a dump with DUMP-KB.
#   2. A scratch server tree is made of links: the server's own programs, and
#      as units/5022 the files Clyc wrote (the files Clyc does not write come
#      from the original). The server is started on it by a copy of start.sh,
#      with no network (--isolated). LOAD-KB at the prompt of a server that
#      already holds a KB is no test: it leaves the server refusing new
#      microtheories, with its own dump too.
#   3. dumpserver-ask.subl asks the server about what Clyc changed, changes the
#      KB further and asks again. The same file is given to Clyc on that dump.
#      Answers are counted, since their order differs. The server adds three
#      facts about #$EnglishLanguage each time it starts (on its own dump
#      too), so its assertion counts are three above Clyc's.
# Prints each line that differs (S server, C Clyc) and a count. About 2 minutes.
T=$(cd "$(dirname "$0")" && pwd); C=/home/blake/Backup/Cyc; R=$C/opencyc-4.0
W=$(mktemp -d /tmp/clyc-dumpsrv.XXXXXX); mkdir $W/dump
export DUMPKB_DIR=$W
$T/../run-forms.sh $T/dumpkb-a.lisp 600 100000 > $W/a.txt 2>&1
grep -q '^(:DUMP (' $W/a.txt || { echo "DUMPSERVER no dump was written"; tail -5 $W/a.txt; exit 1; }
mkdir -p $W/srv/server/cyc/run/units/5022 $W/srv/server/cyc/run/transcripts
cp $R/start.sh $W/srv/start.sh; ln -s $R/jre8 $W/srv/jre8
for d in bin httpd init lib preferences; do ln -s $R/server/cyc/run/$d $W/srv/server/cyc/run/$d; done
for f in $R/server/cyc/run/units/5022/*; do ln -s $f $W/srv/server/cyc/run/units/5022/; done
for f in $W/dump/*; do ln -sfn $f $W/srv/server/cyc/run/units/5022/; done
(cd $W/srv && timeout 300 ./start.sh --isolated < $T/dumpserver-ask.subl 2>&1) | grep -a '^(:' | sed 's/ *\[Time: [0-9.]* secs\] *$//; s/ *$//' | uniq > $W/server.out
{ echo '(in-package :clyc) (setf *print-pretty* nil)'; cat $T/dumpserver-ask.subl; } > $W/ask.lisp
CLYC_KB=$W/dump/ $T/../run-forms.sh $W/ask.lisp 600 100000 2>&1 | grep -a '^(:' | sed 's/ *$//' > $W/clyc.out
sed -i -E 's/^\(:(ACOUNT[-A-Z]*) ([0-9]+)\)/echo "(:\1 $((\2+3)))"/e' $W/clyc.out
paste -d'\n' $W/server.out $W/clyc.out | awk 'NR%2==1{s=$0;next}{ if (s==$0 && s!="") m++; else {print "S " s; print "C " $0} } END{print "DUMPSERVER " m+0 " of " NR/2}' | cut -c1-600
[ -n "$DUMPSERVER_KEEP" ] && { echo "kept $W"; exit 0; }
find "${W:?}" \( -type f -o -type l \) -delete; find "${W:?}" -depth -type d -delete

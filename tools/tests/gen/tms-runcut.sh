#!/bin/bash
# runcut.sh OUT TAGNAME : run the cut on both systems and print the :Q lines
S=${TMS_SCRATCH:-/tmp/tms-scratch}
cd /home/blake/Backup/Cyc/clyc/tools/tests
(timeout 300 /home/blake/Backup/Cyc/opencyc-4.0/start.sh --isolated < $S/$1.subl > $S/$1.sout 2>&1) &
timeout 300 ../run-forms.sh $S/$1.lisp 280 3000 > $S/$1.cout 2>&1
wait
for f in sout cout; do echo "== $f"; grep -a '^(:Q' $S/$1.$f | sed "s/ *\[Time.*//; s/#\\\$ClycT$2//g; s/#\\\$clycT$2//g; s/(?X \. \([A-Z]\))/\1/g; s/(?Y \. \([A-Z]\))/\1/g; s/(?Z \. \([A-Z]\))/\1/g; s/(QUOTE \(?[XYZ]\))/\1/g" | awk '!s[$0]++' | cut -c1-330; done

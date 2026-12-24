#!/bin/bash
# api-sweep.sh: call about fifty API accessors on 900 terms and the English
# generator on 560 assertions, and report any call that signals an error (see
# api-sweep.lisp). No server is needed. About two minutes.
C=/home/blake/Backup/Cyc
$C/clyc/tools/run-forms.sh $C/clyc/tools/tests/api-sweep.lisp 2300 100000 2>&1 | grep -a '^API\|^ERR' | cut -c1-260

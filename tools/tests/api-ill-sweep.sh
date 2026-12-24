#!/bin/bash
# api-ill-sweep.sh: call about fifty API accessors on unusual and ill-typed
# arguments and report the errors that are not plain refusals of the argument
# type (see api-ill-sweep.lisp). No server is needed. About five minutes.
C=/home/blake/Backup/Cyc
$C/clyc/tools/run-forms.sh $C/clyc/tools/tests/api-ill-sweep.lisp 900 100000 2>&1 | grep -a '^API\|^ERR' | grep -v 'is not of type (SATISFIES' | cut -c1-260

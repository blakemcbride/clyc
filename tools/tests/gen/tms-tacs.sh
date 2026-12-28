#!/bin/bash
# tacs.sh OUT S|C N... : the tactics of problems N (that system's own numbers) from the last runstore.sh OUT
S=${TMS_SCRATCH:-/tmp/tms-scratch}; o=$1; w=$2; shift 2
for n in "$@"; do if [ $w = S ]; then grep -a "^(:PROB $n \|^(:TAC $n " $S/$o.sp $S/$o.st | sed 's/^[^:]*://' | cut -c1-230; else grep -a "^(:PROB $n \|^(:TAC $n " $S/$o.cp $S/$o.ct | sed 's/^[^:]*://' | cut -c1-330; fi; done

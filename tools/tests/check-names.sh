#!/bin/bash
# check-names.sh FILE: print each #$Name in FILE that the OpenCyc 4.0 KB does
# not have, and fail if there is one. The server stops in its debugger on an
# unknown constant name, so the --server runs call this first.
KB=/home/blake/Backup/Cyc/opencyc-4.0-kb.lisp
NAMES=$(mktemp /tmp/clyc-names.XXXXXX)
grep -o '#\$[A-Za-z0-9:_-]*' "$KB" | sort -u > "$NAMES"
missing=$(grep -o '#\$[A-Za-z0-9:_-]*' "$1" | sort -u | comm -23 - "$NAMES")
rm -f "${NAMES:?}"
if [ -n "$missing" ]; then echo "Not in the KB: $missing" | tr '\n' ' '; echo; exit 1; fi

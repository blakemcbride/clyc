#!/bin/bash
# check-names.sh FILE: print each #$Name in FILE that the OpenCyc 4.0 KB does
# not have, and fail if there is one. The server stops in its debugger on an
# unknown constant name (and can then write gigabytes of error text), so the
# --server runs call this first.
# The names are taken from the KB text with its strings removed: a name that
# occurs only inside a comment string (#$hasGender) is not a constant. The
# list is kept beside the KB and made again when the KB file is newer.
KB=/home/blake/Backup/Cyc/opencyc-4.0-kb.lisp
NAMES=/home/blake/Backup/Cyc/opencyc-4.0-kb.names
if [ ! -s "$NAMES" ] || [ "$KB" -nt "$NAMES" ]; then
  python3 - "$KB" "$NAMES" <<'PY'
import re,sys
s=open(sys.argv[1],encoding='utf-8',errors='replace').read()
s=re.sub(r'"(?:[^"\\]|\\.)*"','""',s,flags=re.S)
names=sorted(set(re.findall(r'#\$[A-Za-z0-9:_-]*',s)))
open(sys.argv[2],'w').write('\n'.join(names)+'\n')
PY
fi
missing=$(grep -o '#\$[A-Za-z0-9:_-]*' "$1" | LC_ALL=C sort -u | LC_ALL=C comm -23 - <(LC_ALL=C sort -u "$NAMES"))
if [ -n "$missing" ]; then echo "Not in the KB: $missing" | tr '\n' ' '; echo; exit 1; fi

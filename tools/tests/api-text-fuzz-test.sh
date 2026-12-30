#!/bin/bash
# api-text-fuzz-test.sh: the text API port under what the Lisp reader finds
# odd (about 190 requests: circular structure, numbers out of range, every
# # form, unknown packages, unfinished strings and comments, special forms
# with nothing in them, control characters, very long tokens) and under
# eight harmless requests damaged at random 140 times each
# (api-text-fuzz.py). Each goes on a connection of its own and after each
# the port must still answer; #. must not be evaluated. Starts Clyc with the
# API servers on base port 3820 and a scratch journal. Needs no server of
# Cycorp's. About a minute. Prints the cases that fail and TEXTFUZZ n of m.
here=$(cd "$(dirname "$0")" && pwd); top=$(dirname "$(dirname "$(dirname "$here")")")
W=$(mktemp -d /tmp/clyc-textfuzz.XXXXXX); base=3820
export CLYC_JOURNAL=$W/journal.lisp CLYC_WORLD=$W/world.core
(sleep 1500) | "$top/clyc/tools/clyc.sh" --no-extensions --rebuild --api=$base > "$W/clyc.log" 2>&1 &
up=0; for i in $(seq 1 150); do sleep 1; (exec 3<>/dev/tcp/127.0.0.1/$((base+1))) 2>/dev/null && { up=1; break; }; done
[ $up = 1 ] || { echo "TEXTFUZZ the server did not start"; tail -5 "$W/clyc.log"; exit 1; }
timeout 1200 python3 "$here/api-text-fuzz.py" $base
grep -a -c "fatal error\|Heap exhausted" "$W/clyc.log" | grep -v '^0$' | sed 's/^/TEXTFUZZ fatal lines in the log: /'
[ -n "$TEXT_FUZZ_KEEP" ] && cp "$W/clyc.log" "$TEXT_FUZZ_KEEP"
pid=$(ss -ltnp 2>/dev/null | grep ":$((base+1)) " | grep -o 'pid=[0-9]*' | head -1 | cut -d= -f2)
[ -n "$pid" ] && kill "$pid"; sleep 3
pkill -P $$ sleep 2>/dev/null
rm -f "${W:?}"/journal.lisp "${W:?}"/world.core "${W:?}"/clyc.log; rmdir "${W:?}" 2>/dev/null

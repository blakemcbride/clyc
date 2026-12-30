#!/bin/bash
# cfasl-fuzz-test.sh: the binary (CFASL) API port under requests that are
# damaged. Eight harmless requests are written in binary form by Clyc itself
# (cfasl-fuzz.lisp), and cfasl-fuzz.py sends each whole (it must be answered)
# and then damaged: every byte changed four ways, cut short at every length,
# runs of random bytes, parts repeated and dropped, a count of two thousand
# million in every place. After each the text port must still answer. Starts
# Clyc with the API servers on base port 3800 and a scratch journal. Needs no
# server of Cycorp's. About three minutes. Prints the cases that fail and
# CFASLFUZZ n of m.
here=$(cd "$(dirname "$0")" && pwd); top=$(dirname "$(dirname "$(dirname "$here")")")
W=$(mktemp -d /tmp/clyc-cfaslfuzz.XXXXXX); base=3800
export CLYC_JOURNAL=$W/journal.lisp CLYC_WORLD=$W/world.core
CFASL_FUZZ_DIR=$W "$here/../run-forms.sh" "$here/cfasl-fuzz.lisp" 200 > "$W/gen.log" 2>&1
ls "$W"/req-*.bin > /dev/null 2>&1 || { echo "CFASLFUZZ no request files were written"; tail -5 "$W/gen.log"; exit 1; }
(sleep 3000) | "$top/clyc/tools/clyc.sh" --no-extensions --api=$base > "$W/clyc.log" 2>&1 &
up=0; for i in $(seq 1 150); do sleep 1; (exec 3<>/dev/tcp/127.0.0.1/$((base+1))) 2>/dev/null && { up=1; break; }; done
[ $up = 1 ] || { echo "CFASLFUZZ the server did not start"; tail -5 "$W/clyc.log"; exit 1; }
timeout 2700 python3 "$here/cfasl-fuzz.py" "$W" $base
grep -a -c "fatal error\|Heap exhausted" "$W/clyc.log" | grep -v '^0$' | sed 's/^/CFASLFUZZ fatal lines in the log: /'
pid=$(ss -ltnp 2>/dev/null | grep ":$((base+1)) " | grep -o 'pid=[0-9]*' | head -1 | cut -d= -f2)
[ -n "$pid" ] && kill "$pid"; sleep 3
pkill -P $$ sleep 2>/dev/null
[ -n "$CFASL_FUZZ_KEEP" ] && { echo "kept $W"; exit 0; }
rm -f "${W:?}"/journal.lisp "${W:?}"/world.core "${W:?}"/clyc.log "${W:?}"/gen.log "${W:?}"/req-*.bin; rmdir "${W:?}" 2>/dev/null

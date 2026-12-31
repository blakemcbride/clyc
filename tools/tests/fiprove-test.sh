#!/bin/bash
# fiprove-test.sh [--server]: FI-PROVE and FI-HYPOTHESIZE on Clyc and on the
# OpenCyc 4.0 server. At the server's own prompt these only queue the request
# (:QUEUED), so both systems are asked through the text API port, one form to
# a line (fiprove-forms.txt). --server starts the server with start.sh (API
# ports on 127.0.0.1 only), asks it and rewrites fiprove-server.txt; it stops
# only the server it started. Without it Clyc is started on base port 3660
# (CLYC_FROZEN_CORE, or a rebuild) with a temporary journal and world.
# The number in a made constant's name is left out of the comparison and a
# list is compared in any order. Prints FIPROVE n of m.
here=$(cd "$(dirname "$0")" && pwd); top=$(dirname "$(dirname "$(dirname "$here")")")
out=$(mktemp -d /tmp/clyc-fiprove.XXXXXX)
trap 'rm -rf "${out:?}"' EXIT
ask() { # ask FORMS REPLIES PORT
  exec 3<>/dev/tcp/127.0.0.1/$3 || return 1
  : > "$2"
  while IFS= read -r form; do
    [ -z "$form" ] && continue
    printf '%s\n' "$form" >&3
    if IFS= read -r -t 120 reply <&3; then
      if [ "${reply:0:3}" = 500 ]; then
        while IFS= read -r -t 2 more <&3; do
          case "$more" in *"at com."*|*"at java."*|java.lang*) ;; *) reply="$reply $more" ;; esac
        done
      fi
      printf '%s\n' "$reply" | cut -c1-6000 >> "$2"
    else
      echo "NO-REPLY" >> "$2"; break
    fi
  done < "$1"
  exec 3>&-
}
ready() { # ready PORT: wait until the text port answers
  for i in $(seq 1 150); do
    sleep 2
    if exec 5<>/dev/tcp/127.0.0.1/$1 2>/dev/null; then
      printf '(+ 1 2)\n' >&5 2>/dev/null
      if IFS= read -r -t 3 r <&5 && [ "${r:0:3}" = 200 ]; then exec 5>&-; return 0; fi
      exec 5>&- 2>/dev/null
    fi
  done
  return 1
}
if [ "$1" = --server ]; then
  before=$(pgrep -f cyc.jar | sort)
  (cd "$top/opencyc-4.0" && sleep 400 | timeout 420 ./start.sh > "$out/server.log" 2>&1 &)
  if ready 3601; then ask "$here/fiprove-forms.txt" "$out/replies.txt" 3601 && cp "$out/replies.txt" "$here/fiprove-server.txt"; else echo "server not ready"; fi
  for pid in $(pgrep -f cyc.jar | sort); do
    echo "$before" | grep -qx "$pid" || kill "$pid"
  done
  wc -l < "$here/fiprove-server.txt"
  exit
fi
base=3660
export CLYC_JOURNAL=$out/journal.lisp CLYC_WORLD=$out/world.core
rb=--rebuild; [ -n "$CLYC_FROZEN_CORE" ] && rb=
(sleep 500 2>/dev/null) | "$top/clyc/tools/clyc.sh" --no-extensions $rb --no-journal --api=$base > "$out/clyc.log" 2>&1 &
if ready $((base+1)); then ask "$here/fiprove-forms.txt" "$out/clyc.txt" $((base+1)); else echo "Clyc not ready"; fi
pid=$(ss -ltnp 2>/dev/null | grep ":$((base+1)) " | grep -o 'pid=[0-9]*' | head -1 | cut -d= -f2)
[ -n "$pid" ] && kill "$pid"
python3 - "$here/fiprove-forms.txt" "$here/fiprove-server.txt" "$out/clyc.txt" <<'PY'
import re, sys
def norm(line):
    line = re.sub(r'(#\$[A-Za-z][A-Za-z0-9-]*?)-\d+\b', r'\1-N', line.strip())
    line = re.sub(r'\s+', ' ', line)
    if line.startswith('500'):
        return '500'
    # a list: its top-level items in any order
    m = re.match(r'^200 \((.*)\)$', line)
    if not m:
        return line
    items, depth, cur, instr = [], 0, '', False
    for ch in m.group(1):
        if ch == '"': instr = not instr
        if not instr:
            if ch == '(': depth += 1
            elif ch == ')': depth -= 1
            elif ch == ' ' and depth == 0:
                if cur: items.append(cur)
                cur = ''
                continue
        cur += ch
    if cur: items.append(cur)
    return '200 (' + ' '.join(sorted(items)) + ')'
forms = [l.rstrip('\n') for l in open(sys.argv[1]) if l.strip()]
server = [l.rstrip('\n') for l in open(sys.argv[2])]
clyc = [l.rstrip('\n') for l in open(sys.argv[3])]
same = 0
for i, form in enumerate(forms):
    s = server[i] if i < len(server) else 'MISSING'
    c = clyc[i] if i < len(clyc) else 'MISSING'
    if norm(s) == norm(c):
        same += 1
    else:
        print('F', form); print('S', s[:400]); print('C', c[:400])
print('FIPROVE %d of %d' % (same, len(forms)))
PY

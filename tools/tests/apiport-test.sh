#!/bin/bash
# apiport-test.sh NAME [--server]: the forms of NAME-forms.txt (one to a
# line) on Clyc and on the OpenCyc 4.0 server, both asked through the text
# API port. This is the way to compare what the server's own prompt will not
# do: there the FI functions (fi-assert, fi-ask, fi-prove, fi-hypothesize ...)
# only queue the request (:QUEUED). An undefined function or an error comes
# back as a 500 line (compared as "500" only) and never stops the server.
# --server starts the server with start.sh --isolated (no network), asks it
# from inside its network namespace and rewrites NAME-server.txt; it stops
# only the server it started.
# Without it Clyc is started on base port 3660 (CLYC_FROZEN_CORE, or a
# rebuild) with a temporary journal and world. The forms run in order on one
# connection, so later ones see what earlier ones made. The number at the end
# of a made constant's name is left out of the comparison and a list is
# compared in any order. Prints SAME n of m.
name=$1; shift
here=$(cd "$(dirname "$0")" && pwd); top=$(dirname "$(dirname "$(dirname "$here")")")
out=$(mktemp -d /tmp/clyc-apiport.XXXXXX)
trap 'rm -rf "${out:?}"' EXIT
ask() { # ask FORMS REPLIES PORT
  exec 3<>/dev/tcp/127.0.0.1/$3 || return 1
  : > "$2"
  while IFS= read -r form; do
    [ -z "$form" ] && continue
    printf '%s\n' "$form" >&3
    if IFS= read -r -t 120 reply <&3; then
      if [ "${reply:0:3}" = 500 ]; then
        while IFS= read -r -t ${APIPORT_DRAIN:-2} more <&3; do
          case "$more" in *"at com."*|*"at java."*|java.lang*) ;; *) reply="$reply $more" ;; esac
        done
      fi
      # a string in the value may hold newlines: the reply goes on until
      # its double quotes are even (2026-12-31; a reply of several lines had
      # shifted every later line of a run)
      if [ "${reply:0:3}" = 200 ]; then
        for i in $(seq 1 400); do
          q=${reply//\\\\/}; q=${q//\\\"/}; q=${q//[^\"]/}
          [ $(( ${#q} % 2 )) -eq 0 ] && break
          IFS= read -r -t 5 more <&3 || break
          reply="$reply $more"
        done
      fi
      # (2027-01-01: 3,000,000 and not 6,000, so that a long list of Clyc's
      # still holds the items of a server list that its printer cut)
      printf '%s\n' "$reply" | cut -c1-3000000 >> "$2"
    else
      echo "NO-REPLY" >> "$2"; break
    fi
  done < "$1"
  exec 3>&-
}
ready() { # ready PORT: wait until the text port answers
  for i in $(seq 1 150); do
    sleep 2
    if { exec 5<>/dev/tcp/127.0.0.1/$1; } 2>/dev/null; then
      printf '(+ 1 2)\n' >&5 2>/dev/null
      if IFS= read -r -t 3 r <&5 && [ "${r:0:3}" = 200 ]; then exec 5>&-; return 0; fi
      exec 5>&- 2>/dev/null
    fi
  done
  return 1
}
if [ "$name" = --inside ]; then   # (internal) in the server's network namespace: FORMS OUT
  ready 3601 && ask "$1" "$2" 3601
  exit
fi
if [ "$1" = --server ]; then
  # The server gets no network at all (start.sh --isolated); the forms are
  # sent from inside its own network namespace, so no port of this machine
  # is used and nothing outside can reach the server.
  before=$(pgrep -f cyc.jar | sort)
  (cd "$top/opencyc-4.0" && sleep 400 | timeout 420 ./start.sh --isolated > "$out/server.log" 2>&1 &)
  pid=
  for i in $(seq 1 30); do
    sleep 1
    for p in $(pgrep -f cyc.jar | sort); do echo "$before" | grep -qx "$p" || pid=$p; done
    [ -n "$pid" ] && break
  done
  if [ -n "$pid" ] && nsenter -t "$pid" -U -n --preserve-credentials "$0" --inside "$here/$name-forms.txt" "$out/replies.txt"; then
    tr -d '\r' < "$out/replies.txt" > "$here/$name-server.txt"
  else
    echo "server not ready"
  fi
  [ -n "$pid" ] && kill "$pid"
  wc -l < "$here/$name-server.txt"
  exit
fi
base=${APIPORT_BASE:-3660}   # another base lets a second run go beside the regression
export CLYC_JOURNAL=$out/journal.lisp CLYC_WORLD=$out/world.core
rb=--rebuild; [ -n "$CLYC_FROZEN_CORE" ] && rb=
(sleep 500 2>/dev/null) | "$top/clyc/tools/clyc.sh" --no-extensions $rb --no-journal --api=$base > "$out/clyc.log" 2>&1 &
if ready $((base+1)); then ask "$here/$name-forms.txt" "$out/clyc.txt" $((base+1)); else echo "Clyc not ready"; fi
pid=$(ss -ltnp 2>/dev/null | grep ":$((base+1)) " | grep -o 'pid=[0-9]*' | head -1 | cut -d= -f2)
[ -n "$pid" ] && kill "$pid"
[ -n "$APIPORT_KEEP" ] && cp "$out/clyc.txt" "$APIPORT_KEEP"   # Clyc's replies, for a closer look
python3 - "$here/$name-forms.txt" "$here/$name-server.txt" "$out/clyc.txt" "$name" <<'PY'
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
def cut_same(s, c):
    # [Clyc] 2027-01-01: the server's printer cuts a long list short with
    # "...": such an answer is the same when every item it shows is in
    # Clyc's list and Clyc's is at least as long.
    # (a server line that the 6,000-character cap of its own run cut has
    # no closing parenthesis: its last item is partial and is left out)
    capped = s.startswith('200 (') and not s.endswith(')') and len(s) > 5900
    if capped:
        s = s[:s.rfind(' ')] + ' ...)'
    if not (s.startswith('200 (') and s.endswith(')') and c.startswith('200 (') and ' ... ' in ' ' + s[5:-1] + ' '):
        return False
    def split(text):
        items, depth, cur, instr = [], 0, '', False
        for ch in text[5:-1]:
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
        return items
    shown = [x for x in split(s) if x != '...']
    have = split(c)
    return len(have) >= len(shown) and set(shown) <= set(have)
forms = [l.rstrip('\n') for l in open(sys.argv[1]) if l.strip()]
server = [l.rstrip('\n') for l in open(sys.argv[2])]
clyc = [l.rstrip('\n') for l in open(sys.argv[3])]
same = 0
for i, form in enumerate(forms):
    s = server[i] if i < len(server) else 'MISSING'
    c = clyc[i] if i < len(clyc) else 'MISSING'
    if norm(s) == norm(c) or cut_same(norm(s), norm(c)):
        same += 1
    else:
        print('F', form); print('S', s[:400]); print('C', c[:400])
print('SAME %d of %d' % (same, len(forms)))
PY

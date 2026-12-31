#!/bin/bash
# java-cancel-test.sh [BASE]: what the OpenCyc Java client sends that the
# OpenCyc 4.0 server does not define: cancel and abort of a running request
# (terminate-active-task-process) and nine calls of CycAccess and
# CycFormulaSentence (JavaCancelTest.java). No server to compare with: the
# expected lines are below. With no argument it starts Clyc itself on base
# port 3660 and stops it. Prints JAVACANCEL n of 10.
here=$(cd "$(dirname "$0")" && pwd); top=$(dirname "$(dirname "$(dirname "$here")")")
jar=$top/opencyc-4.0/api/java/lib/opencyc-4.0.140336.jar
out=$(mktemp -d /tmp/clyc-java.XXXXXX)
trap 'rm -rf "${out:?}"' EXIT
javac -nowarn -cp "$jar" -d "$out" "$here/JavaCancelTest.java" 2>&1 | grep -i error && exit 1
if [ -n "$1" ]; then timeout 200 java -cp "$jar:$out" JavaCancelTest "$1" 2>&1 | grep --line-buffered '^K[0-9]'; exit; fi
base=3660
export CLYC_JOURNAL=$out/journal.lisp CLYC_WORLD=$out/world.core
rb=--rebuild; [ -n "$CLYC_FROZEN_CORE" ] && rb=
(sleep 260 2>/dev/null) | "$top/clyc/tools/clyc.sh" --no-extensions $rb --no-journal --api=$base > "$out/clyc.log" 2>&1 &
for i in $(seq 1 240); do sleep 1; (exec 3<>/dev/tcp/127.0.0.1/$((base+14))) 2>/dev/null && break; done
timeout 200 java -cp "$jar:$out" JavaCancelTest $base 2>&1 | grep --line-buffered '^K[0-9]' > "$out/clyc.txt"
pid=$(ss -ltnp 2>/dev/null | grep ":$((base+14)) " | grep -o 'pid=[0-9]*' | head -1 | cut -d= -f2)
[ -n "$pid" ] && kill "$pid"
cat > "$out/want.txt" <<'W'
K1 Canceled ended-in-time=true next=3 server-free=true
K2 Aborted ended-in-time=true next=3 server-free=true
W
n=0
while IFS= read -r line; do
  tag=${line%% *}
  want=$(grep "^$tag " "$out/want.txt")
  if [ -n "$want" ]; then
    if [ "$line" = "$want" ]; then n=$((n+1)); else echo "differs: $line (wanted $want)"; fi
  else
    case "$line" in *error*) echo "differs: $line";; *) n=$((n+1));; esac
  fi
done < "$out/clyc.txt"
[ -n "$JC_SHOW" ] && cat "$out/clyc.txt"
echo "JAVACANCEL $n of 10"

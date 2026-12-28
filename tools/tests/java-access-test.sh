#!/bin/bash
# java-access-test.sh [BASE]: the OpenCyc Java client's CycAccess methods
# (about 180 of them, see JavaAccessTest.java) against a Cyc API on
# 127.0.0.1 with base port BASE (default 3600): Clyc started with
# `tools/clyc.sh --api`, or the OpenCyc server. Prints lines A1 to A185; the
# server's are kept in java-access-server.txt. With no argument it starts
# Clyc itself on base port 3640, compares, and stops it.
here=$(cd "$(dirname "$0")" && pwd); top=$(dirname "$(dirname "$(dirname "$here")")")
jar=$top/opencyc-4.0/api/java/lib/opencyc-4.0.140336.jar
out=$(mktemp -d /tmp/clyc-java.XXXXXX)
trap 'rm -rf "${out:?}"' EXIT
javac -nowarn -cp "$jar" -d "$out" "$here/JavaAccessTest.java" 2>&1 | grep -i error && exit 1
if [ -n "$1" ]; then timeout 120 java -cp "$jar:$out" JavaAccessTest "$1" 2>&1 | grep --line-buffered '^A[0-9]'; exit; fi
base=3660
export CLYC_JOURNAL=$out/journal.lisp CLYC_WORLD=$out/world.core
(sleep 100) | "$top/clyc/tools/clyc.sh" --no-extensions --rebuild --no-journal --api=$base > "$out/clyc.log" 2>&1 &
for i in $(seq 1 60); do sleep 1; (exec 3<>/dev/tcp/127.0.0.1/$((base+14))) 2>/dev/null && break; done
timeout 120 java -cp "$jar:$out" JavaAccessTest $base 2>&1 | grep --line-buffered '^A[0-9]' > "$out/clyc.txt"
pid=$(ss -ltnp 2>/dev/null | grep ":$((base+14)) " | grep -o 'pid=[0-9]*' | head -1 | cut -d= -f2)
[ -n "$pid" ] && kill "$pid"
paste -d'\n' "$here/java-access-server.txt" "$out/clyc.txt" | awk 'NR%2==1{s=$0;next}{ if (s==$0) m++; else {print "S " s; print "C " $0} } END{print "SAME " m+0 " of " int((NR+1)/2)}'

#!/bin/bash
# java-unit-test.sh [BASE [SECONDS [TEST ...]]]: the OpenCyc Java client's own
# unit tests (opencyc-4.0/api/java/openCycMaven/src/test/java/org/opencyc/api/
# UnitTest.java, 32 test methods written by Cycorp to run against an OpenCyc
# server) against a Cyc API on 127.0.0.1. On the server all 32 pass. With no
# BASE (or BASE "clyc") it starts Clyc itself on base port 3700 and stops it.
# One line for each test, then "UNIT n of m". Needs a JUnit jar (the one of
# the Groovy installation is used).
here=$(cd "$(dirname "$0")" && pwd); top=$(dirname "$(dirname "$(dirname "$here")")")
jar=$top/opencyc-4.0/api/java/lib/opencyc-4.0.140336.jar
junit=$(ls /opt/groovy-*/lib/junit-4*.jar 2>/dev/null | head -1); ham=$(ls /opt/groovy-*/lib/hamcrest-core*.jar 2>/dev/null | head -1)
[ -n "$junit" ] || { echo "UNIT no junit jar"; exit 1; }
out=$(mktemp -d /tmp/clyc-java.XXXXXX)
trap 'rm -rf "${out:?}"' EXIT
cp="$jar:$junit:$ham:$out"
javac -nowarn -encoding UTF-8 -cp "$cp" -d "$out" "$top/opencyc-4.0/api/java/openCycMaven/src/test/java/org/opencyc/api/UnitTest.java" "$here/JavaUnitRunner.java" 2>&1 | grep -i ' error' && exit 1
base=$1; secs=${2:-60}; shift; shift
if [ -n "$base" ] && [ "$base" != clyc ]; then timeout 3000 java -cp "$cp" JavaUnitRunner 127.0.0.1 "$base" "$secs" "$@" 2>&1 | grep --line-buffered '^U'; exit; fi
base=3700
export CLYC_JOURNAL=$out/journal.lisp CLYC_WORLD=$out/world.core
(sleep 3000) | "$top/clyc/tools/clyc.sh" --no-extensions --rebuild --no-journal --api=$base > "$out/clyc.log" 2>&1 &
for i in $(seq 1 90); do sleep 1; (exec 3<>/dev/tcp/127.0.0.1/$((base+14))) 2>/dev/null && break; done
timeout 2900 java -cp "$cp" JavaUnitRunner 127.0.0.1 $base "$secs" "$@" 2>&1 | grep --line-buffered '^U'
pid=$(ss -ltnp 2>/dev/null | grep ":$((base+14)) " | grep -o 'pid=[0-9]*' | head -1 | cut -d= -f2)
[ -n "$pid" ] && kill "$pid"
pkill -P $$ sleep 2>/dev/null

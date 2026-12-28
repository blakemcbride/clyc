#!/bin/bash
# java-unit2-test.sh [server]: five more test classes of the OpenCyc Java
# client (cycobject.UnitTest, cycobject.CycFormulaSentenceTest,
# parser.UnitTest, api.NLFormatTest, api.CycLFormatTest), run with JUnit.
# They connect to the default base port 3600 only, so this starts Clyc there
# and refuses to run when port 3614 is already in use. With "server" it uses
# whatever already listens there (the OpenCyc server started with start.sh).
# On the server: 20 of 21, 2, 7, 23 and 5 pass. One line for each class with
# its failing tests, then "UNIT2 n of m".
here=$(cd "$(dirname "$0")" && pwd); top=$(dirname "$(dirname "$(dirname "$here")")")
jar=$top/opencyc-4.0/api/java/lib/opencyc-4.0.140336.jar
src=$top/opencyc-4.0/api/java/openCycMaven/src/test/java
junit=$(ls /opt/groovy-*/lib/junit-4*.jar 2>/dev/null | head -1); ham=$(ls /opt/groovy-*/lib/hamcrest-core*.jar 2>/dev/null | head -1)
[ -n "$junit" ] || { echo "UNIT2 no junit jar"; exit 1; }
out=$(mktemp -d /tmp/clyc-java.XXXXXX)
trap 'rm -rf "${out:?}"' EXIT
cp="$jar:$junit:$ham:$out"
javac -nowarn -encoding UTF-8 -cp "$cp" -d "$out" "$src/org/opencyc/cycobject/UnitTest.java" "$src/org/opencyc/cycobject/CycFormulaSentenceTest.java" "$src/org/opencyc/parser/UnitTest.java" "$src/org/opencyc/api/NLFormatTest.java" "$src/org/opencyc/api/CycLFormatTest.java" 2>&1 | grep -i ' error' && exit 1
base=3600; started=
if [ "$1" != server ]; then
  if (exec 3<>/dev/tcp/127.0.0.1/$((base+14))) 2>/dev/null; then echo "UNIT2 port $((base+14)) is in use"; exit 1; fi
  export CLYC_JOURNAL=$out/journal.lisp CLYC_WORLD=$out/world.core
  (sleep 1500) | "$top/clyc/tools/clyc.sh" --no-extensions --rebuild --no-journal --api=$base > "$out/clyc.log" 2>&1 &
  started=1
  for i in $(seq 1 90); do sleep 1; (exec 3<>/dev/tcp/127.0.0.1/$((base+14))) 2>/dev/null && break; done
fi
pass=0; total=0
for c in cycobject.UnitTest cycobject.CycFormulaSentenceTest parser.UnitTest api.NLFormatTest api.CycLFormatTest; do
  timeout 280 java -cp "$cp" org.junit.runner.JUnitCore org.opencyc.$c > "$out/$c.out" 2>&1
  n=$(grep -o 'OK ([0-9]* test' "$out/$c.out" | grep -o '[0-9]*'); f=0
  if [ -z "$n" ]; then
    n=$(grep -o 'Tests run: [0-9]*' "$out/$c.out" | grep -o '[0-9]*'); f=$(grep -o 'Failures: [0-9]*' "$out/$c.out" | grep -o '[0-9]*')
  fi
  n=${n:-0}; f=${f:-$n}; [ "$n" = 0 ] && f=0
  bad=$(grep -o '^[0-9]*) [A-Za-z_0-9]*' "$out/$c.out" | cut -d' ' -f2 | tr '\n' ' ')
  [ "$n" = 0 ] && bad="did not run $bad"
  echo "U2 $c $((n-f)) of $n $bad"
  pass=$((pass+n-f)); total=$((total+n))
  [ -n "$KEEP" ] && cp "$out/$c.out" "$KEEP/"
done
echo "UNIT2 $pass of $total"
if [ -n "$started" ]; then
  pid=$(ss -ltnp 2>/dev/null | grep ":$((base+14)) " | grep -o 'pid=[0-9]*' | head -1 | cut -d= -f2)
  [ -n "$pid" ] && kill "$pid"
  [ -n "$KEEP" ] && cp "$out/clyc.log" "$KEEP/"
  pkill -P $$ sleep 2>/dev/null
fi

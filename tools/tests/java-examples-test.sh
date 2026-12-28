#!/bin/bash
# java-examples-test.sh [server]: the example program of the OpenCyc Java
# client (org.opencyc.api.APIExamples: constants, function terms, asserting,
# synchronous and asynchronous queries, inference parameters), run by
# JavaExamplesRunner against Clyc on base port 3600 (it refuses to run when
# port 3614 is in use) and compared line by line with what the OpenCyc server
# gave (java-examples-server.txt). With "server" it runs against whatever
# listens on base port 3600 and rewrites that file. Prints the lines that
# differ and "EXAMPLES SAME n of m".
here=$(cd "$(dirname "$0")" && pwd); top=$(dirname "$(dirname "$(dirname "$here")")")
jar=$top/opencyc-4.0/api/java/lib/opencyc-4.0.140336.jar
out=$(mktemp -d /tmp/clyc-java.XXXXXX)
trap 'rm -rf "${out:?}"' EXIT
javac -nowarn -cp "$jar" -d "$out" "$here/JavaExamplesRunner.java" 2>&1 | grep -i ' error' && exit 1
base=3600
if [ "$1" = server ]; then
  timeout 120 java -cp "$jar:$out" JavaExamplesRunner 127.0.0.1 $base 2>&1 | python3 "$here/java-examples-norm.py" > "$here/java-examples-server.txt"
  wc -l < "$here/java-examples-server.txt"; exit
fi
if (exec 3<>/dev/tcp/127.0.0.1/$((base+14))) 2>/dev/null; then echo "EXAMPLES port $((base+14)) is in use"; exit 1; fi
export CLYC_JOURNAL=$out/journal.lisp CLYC_WORLD=$out/world.core
(sleep 400) | "$top/clyc/tools/clyc.sh" --no-extensions --rebuild --no-journal --api=$base > "$out/clyc.log" 2>&1 &
for i in $(seq 1 90); do sleep 1; (exec 3<>/dev/tcp/127.0.0.1/$((base+14))) 2>/dev/null && break; done
timeout 300 java -cp "$jar:$out" JavaExamplesRunner 127.0.0.1 $base 2>&1 | python3 "$here/java-examples-norm.py" > "$out/clyc.txt"
pid=$(ss -ltnp 2>/dev/null | grep ":$((base+14)) " | grep -o 'pid=[0-9]*' | head -1 | cut -d= -f2)
[ -n "$pid" ] && kill "$pid"
pkill -P $$ sleep 2>/dev/null
diff "$here/java-examples-server.txt" "$out/clyc.txt" | grep '^[<>]' | cut -c1-300
total=$(wc -l < "$here/java-examples-server.txt")
bad=$(diff "$here/java-examples-server.txt" "$out/clyc.txt" | grep -c '^<')
extra=$(diff "$here/java-examples-server.txt" "$out/clyc.txt" | grep -c '^>')
[ "$extra" -gt "$bad" ] && bad=$extra
echo "EXAMPLES SAME $((total-bad)) of $total"

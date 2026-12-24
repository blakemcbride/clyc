#!/bin/bash
# java-api-test.sh [BASE]: run the OpenCyc Java client against a Cyc API on
# 127.0.0.1 with base port BASE (default 3600): Clyc started with
# `tools/clyc.sh --api`, or the OpenCyc server. Prints lines R1 to R15; both
# give the same, apart from the order of query answers and the wording of
# the error in R12.
here=$(cd "$(dirname "$0")" && pwd); top=$(dirname "$(dirname "$(dirname "$here")")")
jar=$top/opencyc-4.0/api/java/lib/opencyc-4.0.140336.jar
out=$(mktemp -d /tmp/clyc-java.XXXXXX)
trap 'rm -rf "${out:?}"' EXIT
javac -nowarn -cp "$jar" -d "$out" "$here/JavaApiTest.java" || exit 1
timeout 60 java -cp "$jar:$out" JavaApiTest "${1:-3600}" 2>&1 | grep '^R[0-9]'

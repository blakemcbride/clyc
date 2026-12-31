#!/bin/bash
# sbhl-cache-test.sh: the hierarchy caches against a walk of the graph (see
# sbhl-cache.lisp). Needs no server; about a minute. Prints the pairs that
# differ and SBHLCACHE n of m, the comparisons that agree.
T=$(cd "$(dirname "$0")" && pwd)
out=$($T/../run-forms.sh $T/sbhl-cache.lisp 900 2>&1 | grep -a '^(:CACHE')
echo "$out" | grep -a ':differ #' | head -20
total=$(echo "$out" | grep -a '^(:CACHE :total' | sed 's/.*:total \([0-9]*\) :differ \([0-9]*\).*/\1 \2/')
set -- $total
if [ -z "$1" ]; then echo "SBHLCACHE did not finish"; exit 1; fi
echo "SBHLCACHE $(($1 - $2)) of $1"

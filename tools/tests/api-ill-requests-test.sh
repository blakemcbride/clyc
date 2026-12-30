#!/bin/bash
# api-ill-requests-test.sh: the text API server under requests that are not
# well formed. Starts Clyc with the API servers on base port 3740 and a
# scratch journal, sends each ill request on a connection of its own
# (unbalanced parentheses, a lone parenthesis, bare words, an undefined
# function, a type error, an unterminated string, a #. form, an error, a
# throw to nowhere, the names exit and quit, an empty line, 20,000 nested
# parentheses, bytes that are no text, a result that is an inference object)
# and after each one a plain request on a new connection, which must be
# answered "200 3". #. must not be evaluated. Needs no server of Cycorp's.
# Prints the requests after which the server did not answer and
# APIILL n of m.
here=$(cd "$(dirname "$0")" && pwd); top=$(dirname "$(dirname "$(dirname "$here")")")
W=$(mktemp -d /tmp/clyc-apiill.XXXXXX); base=3740
export CLYC_JOURNAL=$W/journal.lisp CLYC_WORLD=$W/world.core
(sleep 900) | "$top/clyc/tools/clyc.sh" --no-extensions --rebuild --api=$base > "$W/clyc.log" 2>&1 &
up=0; for i in $(seq 1 150); do sleep 1; (exec 3<>/dev/tcp/127.0.0.1/$((base+1))) 2>/dev/null && { up=1; break; }; done
[ $up = 1 ] || { echo "APIILL the server did not start"; tail -5 $W/clyc.log; exit 1; }
one() { # one request on its own connection; prints the first line of the reply
  exec 3<>/dev/tcp/127.0.0.1/$((base+1)) || { echo "NO-CONNECTION"; return; }
  printf '%b\n' "$1" >&3; reply=""; IFS= read -r -t ${2:-20} reply <&3; exec 3>&-; printf '%s' "${reply:0:70}"; }
deep=$(printf '(%.0s' $(seq 1 20000))
n=0; ok=0
while IFS= read -r request; do
  [ -z "$request" ] && continue
  [ "$request" = "DEEP" ] && request="$deep"
  [ "$request" = "EMPTY" ] && request=""
  reply=$(one "$request" 15)
  alive=$(one "(+ 1 2)" 60)
  n=$((n+1))
  bad=""
  [ "$alive" = "200 3" ] || bad="the server did not answer afterwards ($alive)"
  case "$request" in '#.'*) case "$reply" in "200 3"*) bad="#. was evaluated";; esac;; esac
  if [ -z "$bad" ]; then ok=$((ok+1)); else echo "APIILL after ${request:0:50}: $bad; reply ${reply:0:60}"; fi
  [ -n "$APIILL_SHOW" ] && echo "  ${request:0:44} => ${reply:0:70}"
done <<'EOT'
(+ 1
)
garbage here
(no-such-function-zz 1)
(car 5)
"unterminated
#.(+ 1 2)
(new-cyc-query '(#$isa #$NoSuchConstantZz ?X) #$BaseKB)
(error "boom")
(throw :nowhere 1)
(quit)
(exit)
EMPTY
DEEP
\x00\x01\xff\xfe binary
(new-cyc-query '(#$isa #$Dog #$Collection) #$BaseKB '(:continuable? t))
(multiple-value-list (new-cyc-query '(#$isa #$Dog #$Collection) #$BaseKB '(:continuable? t)))
(list *assertion-from-id*)
(cyc-merge 5 :foo)
(find-constant)
'(1 . 2)
(values)
#$NoSuchConstantZz
(cyc-assert '(#$isa #$Dog #$Collection) #$BaseKB) trailing words
(+ 1 2) (+ 3 4)
EOT
echo "APIILL $ok of $n"
pid=$(ss -ltnp 2>/dev/null | grep ":$((base+1)) " | grep -o 'pid=[0-9]*' | head -1 | cut -d= -f2)
[ -n "$pid" ] && kill "$pid"
pkill -P $$ sleep 2>/dev/null
rm -f "${W:?}"/journal.lisp "${W:?}"/world.core "${W:?}"/clyc.log; rmdir "${W:?}" 2>/dev/null

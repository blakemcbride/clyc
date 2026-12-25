#!/bin/bash
# clyc.sh [--rebuild] [--save-world] [--no-journal] [--api[=BASE]] [--browser[=BASE]] [file.lisp ...]
# Start Clyc with the OpenCyc 4.0 KB and leave you at a Lisp prompt in package
# CLYC. Changes made with cyc-create-new-ephemeral, cyc-assert, cyc-unassert
# and cyc-kill are appended to the journal, so they outlast the session.
#
# Start-up uses the world, a saved image of the whole system, when there is
# one, and replays only the journal entries made since it was saved. Without
# a world it loads the KB dump and replays the whole journal.
#   --rebuild     recompile Clyc first (needed after any source change). This
#                 discards the world, which holds the old code.
#   --save-world  start, then save the world and exit. Also (save-world) at
#                 the prompt.
#   --no-journal  neither replay nor record
#   --api[=BASE]  start the API servers on 127.0.0.1: text on BASE+1 and binary
#                 (for the Java client) on BASE+14. BASE defaults to 3600, as
#                 in Cyc. They evaluate whatever a client sends; see
#                 docs/using-clyc.md.
#   --browser[=BASE]  start the KB browser on 127.0.0.1 at BASE+2 (3602 by
#                 default): open http://localhost:3602/ . It can change the
#                 KB through its Edit page; see docs/using-clyc.md.
#   file.lisp     loaded after start-up, before the prompt
# Environment: CLYC_KB       KB dump directory
#              CLYC_JOURNAL  journal file (default: clyc-journal.lisp beside clyc/)
#              CLYC_WORLD    world file   (default: clyc-world.core beside clyc/)
# Quit with (sb-ext:exit). Needs about 2 GB of RAM. The world needs the KB
# dump directory to stay where it is.
here=$(cd "$(dirname "$0")" && pwd); top=$(dirname "$(dirname "$here")")
kb=${CLYC_KB:-$top/opencyc-4.0/server/cyc/run/units/5022/}
journal=${CLYC_JOURNAL:-$top/clyc-journal.lisp}
world=${CLYC_WORLD:-$top/clyc-world.core}
core=${CLYC_FROZEN_CORE:-/tmp/clyc.core.$USER}
rebuild=; save=; api=; browser=; files=()
for a in "$@"; do
  case "$a" in
    --rebuild) rebuild=1 ;;
    --save-world) save=1 ;;
    --no-journal) journal= ;;
    --api) api=3600 ;;
    --api=*) api=${a#--api=} ;;
    --browser) browser=${api:-3600} ;;
    --browser=*) browser=${a#--browser=} ;;
    *) files+=("$a") ;;
  esac
done
if [ -n "$rebuild" ] || [ ! -f "$core" ]; then
  echo ";;; building Clyc ..." >&2
  "$here/build-core.sh" "$core" > /tmp/clyc-build.$USER.log 2>&1 || { tail -20 /tmp/clyc-build.$USER.log; exit 1; }
fi
# A world older than the compiled code holds stale code.
if [ -f "$world" ] && [ "$core" -nt "$world" ]; then
  echo ";;; the world is older than the compiled code; discarding it" >&2
  rm -f "${world:?}"
fi
init=$(mktemp /tmp/clyc-init.XXXXXX.lisp)
trap 'rm -f "$init"' EXIT
{
  echo '(in-package :clyc)'
  if [ -f "$world" ]; then
    start="$world"
    echo '(format t "~&;;; world started: ~:d constants, ~:d NARTs, ~:d assertions~%" (constant-count) (nart-count) (assertion-count))'
  else
    start="$core"
    cat <<L
(handler-bind ((warning #'muffle-warning))
  (setf *dump-verbose* nil *silent-progress?* t)
  (system-code-initializations)
  (load-kb "$kb"))
(format t "~&;;; KB loaded: ~:d constants, ~:d NARTs, ~:d assertions~%" (constant-count) (nart-count) (assertion-count))
L
  fi
  if [ -n "$journal" ]; then
    cat <<L
(multiple-value-bind (applied failed) (handler-bind ((warning #'muffle-warning)) (replay-kb-journal "$journal" *world-journal-entries*))
  (when (or (plusp applied) (plusp failed))
    (format t "~&;;; journal ~a: ~d change~:p applied~@[, ~d failed~]~%" "$journal" applied (and (plusp failed) failed))))
(open-kb-journal "$journal")
L
  fi
  echo "(setf *default-world-file* \"$world\")"
  for f in "${files[@]}"; do printf '(load "%s")\n' "$f"; done
  echo '(setf *print-circle* nil)'
  [ -n "$api" ] && echo "(progn (default-unset-system-parameters) (setf *base-tcp-port* $api) (format t \"~&;;; API servers on 127.0.0.1: text port ~d, binary port ~d~%\" (start-api-server) (start-cfasl-server)))"
  [ -n "$browser" ] && echo "(progn (default-unset-system-parameters) (setf *base-tcp-port* $browser) (format t \"~&;;; KB browser at http://localhost:~d/~%\" (start-browser-server)))"
  [ -n "$save" ] && echo '(save-world)'
} > "$init"
[ -f "$world" ] && start="$world" || start="$core"
exec sbcl --core "$start" --dynamic-space-size 16GB --noinform --load "$init" --eval '(in-package :clyc)'

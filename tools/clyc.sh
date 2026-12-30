#!/bin/bash
# clyc.sh [--rebuild] [--save-world] [--no-journal] [--no-extensions] [--extensions=LIST] [--api[=BASE]] [--browser[=BASE]] [file.lisp ...]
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
#   --no-extensions   answer as Cyc does: nothing of what Clyc adds beyond it
#   --extensions=LIST the groups of extensions to turn on, with commas (units,
#                 event-dates, ...), or all, none or default. Without either
#                 option the finished groups are on. A world made with other
#                 groups than are asked for is discarded and built anew.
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
rebuild=; save=; api=; browser=; ext=default; files=()
for a in "$@"; do
  case "$a" in
    --rebuild) rebuild=1 ;;
    --save-world) save=1 ;;
    --no-journal) journal= ;;
    --no-extensions) ext=none ;;
    --extensions=*) ext=${a#--extensions=} ;;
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
# A world that does not start (cut short, overwritten by something else) is
# set aside: the KB dump and the whole journal give the same KB. The trial
# start takes a tenth of a second.
if [ -f "$world" ] && ! (ulimit -c 0; sbcl --core "$world" --noinform --non-interactive --no-sysinit --no-userinit --eval '(sb-ext:exit :code 0 :abort t)' > /dev/null 2>&1) 2> /dev/null; then
  echo ";;; the world $world is damaged and does not start; it is set aside as $world.damaged and Clyc starts from the KB dump and the journal" >&2
  mv -f "$world" "$world.damaged"; rm -f "${world:?}.extensions"
fi
# A world older than the compiled code holds stale code.
if [ -f "$world" ] && [ "$core" -nt "$world" ]; then
  echo ";;; the world is older than the compiled code; discarding it" >&2
  rm -f "${world:?}"
fi
# A world holds the facts of the extensions it was made with. Facts can be
# added to a world when it starts but not taken out, so a world that holds a
# group which is not asked for now is of no use. (For "all" the world itself
# checks, below.)
if [ -f "$world" ]; then
  held=$(sed -n 's/^loaded=//p' "$world.extensions" 2>/dev/null); held=${held:-none}
  want=$(printf '%s' "$ext" | tr 'A-Z' 'a-z' | tr -d ' ')
  [ "$want" = default ] && { want=$(sed -n 's/^default=//p' "$world.extensions" 2>/dev/null); want=${want:-none}; }
  [ -z "$want" ] && want=none
  [ "$want" != all ] && [ "$want" != none ] && want=$(printf '%s' "$want" | tr ',' '\n' | sort -u | paste -sd, -)
  # a world with no extension facts can take them on when it starts
  if [ "$want" != all ] && [ "$held" != none ] && [ "$want" != "$held" ]; then
    echo ";;; the world holds the extensions $held, not $want; discarding it" >&2
    rm -f "${world:?}" "${world:?}.extensions"
  fi
fi
init=$(mktemp /tmp/clyc-init.XXXXXX.lisp)
trap 'rm -f "$init"' EXIT
{
  echo '(in-package :clyc)'
  # (an image built before the switch existed has none of this)
  echo "(when (fboundp 'set-clyc-extensions) (set-clyc-extensions \"$ext\"))"
  if [ -f "$world" ]; then
    start="$world"
    echo "(when (fboundp 'load-clyc-extension-facts) (handler-bind ((warning #'muffle-warning)) (load-clyc-extension-facts)))"
    echo '(unless (or (not (fboundp (quote clyc-extensions-match-image?))) (clyc-extensions-match-image?)) (format t "~&;;; this world holds the extensions ~a, not ~a: delete it and start again~%" (clyc-extensions-string *clyc-loaded-extensions*) (clyc-extensions-string)) (finish-output) (sb-ext:exit :code 3 :abort t))'
    echo '(format t "~&;;; world started: ~:d constants, ~:d NARTs, ~:d assertions~%" (constant-count) (nart-count) (assertion-count))'
  else
    start="$core"
    cat <<L
(handler-bind ((warning #'muffle-warning))
  (setf *dump-verbose* nil *silent-progress?* t)
  (system-code-initializations)
  ;; a dump that is damaged or incomplete: say so and do not start
  (handler-case (load-kb "$kb")
    (error (e) (format t "~&;;; ~a~%;;; Clyc was not started.~%" e) (finish-output) (sb-ext:exit :code 1 :abort t))))
(format t "~&;;; KB loaded: ~:d constants, ~:d NARTs, ~:d assertions~%" (constant-count) (nart-count) (assertion-count))
(multiple-value-bind (asserted failed) (handler-bind ((warning #'muffle-warning)) (load-clyc-extension-facts))
  (when (or (plusp asserted) (plusp failed))
    (format t "~&;;; extension facts: ~d asserted~@[, ~d failed~]~%" asserted (and (plusp failed) failed))))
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
  echo "(when (fboundp 'clyc-extensions-report) (clyc-extensions-report))"
  echo "(setf *default-world-file* \"$world\")"
  for f in "${files[@]}"; do printf '(load "%s")\n' "$f"; done
  echo '(setf *print-circle* nil)'
  [ -n "$api" ] && echo "(progn (default-unset-system-parameters) (setf *base-tcp-port* $api) (format t \"~&;;; API servers on 127.0.0.1: text port ~d, binary port ~d~%\" (start-api-server) (start-cfasl-server)))"
  [ -n "$browser" ] && echo "(progn (default-unset-system-parameters) (setf *base-tcp-port* $browser) (format t \"~&;;; KB browser at http://localhost:~d/~%\" (start-browser-server)))"
  [ -n "$save" ] && echo '(save-world)'
} > "$init"
[ -f "$world" ] && start="$world" || start="$core"
exec sbcl --core "$start" --dynamic-space-size 16GB --noinform --load "$init" --eval '(in-package :clyc)'

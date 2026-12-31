#!/bin/bash
# run-examples.sh [chapter ...]: run the manual's examples and write what they
# print now into chapters/*.tex (all chapters without arguments; a chapter is
# named without directory or ending: queries). Then "git diff chapters" shows
# whether the manual still tells the truth.
# The tutorial chapters and the answers to their exercises continue one another
# and are always run together in one session; every other chapter has a session
# of its own, three at a time.
# Uses the image $CLYC_FROZEN_CORE, or the usual one, and scratch journals, so
# your own journal and world are not touched.
here=$(cd "$(dirname "$0")" && pwd); cd "$here" || exit 1
tmp=$(mktemp -d /tmp/clyc-manual.XXXXXX); trap 'rm -rf "${tmp:?}"' EXIT
session() {   # session FILE...: one Clyc for these chapters
  local d; d=$(mktemp -d "$tmp/s.XXXX")
  { echo "(load \"$here/run-examples.lisp\")"
    for f in "$@"; do echo "(clyc::manual-run-file \"$here/chapters/$f.tex\")"; done
    echo '(sb-ext:exit :abort t)'; } > "$d/run.lisp"
  CLYC_JOURNAL="$d/journal.lisp" CLYC_WORLD="$d/world.core" MANUAL_DIR="$here" MANUAL_TMP="$d" \
    timeout 600 ../../tools/clyc.sh "$d/run.lisp" < /dev/null 2>&1 | grep -a '^;;; .*tex\|^error: '
}
tut="tut-exploring tut-questions tut-building tut-rules tut-explaining tut-application answers"
[ $# -eq 0 ] && set -- $(sed -n 's/^.include{chapters\/\(.*\)}/\1/p' manual.tex)
# Build the image first if there is none, so that the sessions do not race.
core=${CLYC_FROZEN_CORE:-/tmp/clyc.core.$USER}
[ -f "$core" ] || ../../tools/build-core.sh "$core" > /dev/null 2>&1 || exit 1
tutorial=
for f in "$@"; do
  case " $tut " in
    *" $f "*) [ -n "$tutorial" ] && continue
      tutorial=1; session $tut & ;;
    *) grep -q '^.begin{clyc}' "chapters/$f.tex" || continue; session "$f" & ;;
  esac
  # three at a time: each takes about 2 GB
  while [ "$(jobs -rp | wc -l)" -ge 3 ]; do wait -n; done
done
wait

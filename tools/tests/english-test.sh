#!/bin/bash
# [Clyc] EXTENSION test: from CycL to English and back.
#
#   tools/tests/english-test.sh
#
# Part 1 (english-roundtrip.lisp): facts drawn from the KB are written in
# English by generate-phrase and read back by parse-english; the first
# reading must be the fact itself. Part 2 (english-sentences.lisp):
# sentences and questions written by hand, each with the CycL it must be.
# Needs no server. About 6 minutes; ENGLISH_FACTS=N draws N facts, not 300.
# Uses the frozen image CLYC_FROZEN_CORE when set (tools/tests/freeze.sh).
cd "$(dirname "$0")/../.." || exit 1
out=$(mktemp /tmp/clyc-english.XXXXXX)
timeout 1500 tools/run-forms.sh tools/tests/english-roundtrip.lisp 1400 > "$out" 2>&1
grep -a '^(:RT :lost\|^(:RT :second' "$out" | cut -c1-200 | head -${ENGLISH_SHOW:-0}
grep -a '^(:RT :facts' "$out" | sed 's/(:RT :facts \([0-9]*\) :first \([0-9]*\).*/english-roundtrip SAME \2 of \1/'
timeout 600 tools/run-forms.sh tools/tests/english-sentences.lisp 500 > "$out" 2>&1
grep -a '^(:ES :wrong' "$out" | cut -c1-300
grep -a '^(:ES :sentences' "$out" | sed 's/(:ES :sentences \([0-9]*\) :right \([0-9]*\).*/english-sentences SAME \2 of \1/'
rm -f "$out"

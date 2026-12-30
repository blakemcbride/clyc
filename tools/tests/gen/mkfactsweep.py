#!/usr/bin/env python3
# mkfactsweep.py OP SEED N OUT: N forms (OP 'SENTENCE 'MT) for
# countforms-test.sh on stored facts picked at random from
# ../../../../opencyc-4.0-kb.lisp (no rules, no #$termOfUnit facts, one line
# each). OP is a function of a sentence and a microtheory, such as
# cyc-remove-all-arguments or cyc-tms-reconsider-sentence.
import re, sys, random, os
op, seed, n, out = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
kb = os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../../opencyc-4.0-kb.lisp')
rnd = random.Random(seed)
pat = re.compile(r"^\(ke-assert '(\(.*\)) ((?:#\$[A-Za-z0-9_:-]+)|(?:\(#\$.*\))) :(?:default|monotonic) :(?:forward|backward|code)\)\s*$")
picked = []
k = 0
for line in open(kb, errors='replace'):
    if '?' in line or '#$termOfUnit' in line[:40] or '\\' in line or len(line) > 600: continue
    m = pat.match(line)
    if not m: continue
    k += 1
    if len(picked) < n: picked.append(m.groups())
    else:
        j = rnd.randrange(k)
        if j < n: picked[j] = m.groups()
open(out, 'w').write(''.join("(%s '%s '%s)\n" % (op, f, mt) for f, mt in picked))
print(len(picked), 'forms written to', out)

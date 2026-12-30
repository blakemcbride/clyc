#!/usr/bin/env python3
# mkargsweep.py SEED N OUT: N trials of two forms each for countforms-test.sh.
# Form 1 gives a sentence that is not in the KB an argument resting on a
# stored fact: (cyc-add-argument 'NEW (list (find-assertion-cycl 'B 'MTB)) 'MT).
# NEW is (P a d) made from two stored facts (P a b) and (P c d) of one
# microtheory, as in mkeditsweep.py. Form 2 takes it away again, in even
# trials with cyc-remove-argument and in odd ones by unasserting B.
# Reads ../../../../opencyc-4.0-kb.lisp.
import re, sys, random, os
seed, n, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
kb = os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../../opencyc-4.0-kb.lisp')
pat = re.compile(r"^\(ke-assert '\((#\$[A-Za-z0-9_:-]+) (#\$[A-Za-z0-9_:-]+) (#\$[A-Za-z0-9_:-]+)\) (#\$[A-Za-z0-9_:-]+) :(?:default|monotonic) :(?:forward|backward)\)\s*$")
groups, facts = {}, []
for line in open(kb, errors='replace'):
    m = pat.match(line)
    if m and m.group(1) != '#$termOfUnit':
        groups.setdefault((m.group(1), m.group(4)), []).append((m.group(2), m.group(3)))
        facts.append(m.groups())
rnd = random.Random(seed)
keys = sorted(k for k, v in groups.items() if len(v) >= 2)
forms, used = [], set()
while len(forms) < 2 * n:
    p, mt = rnd.choice(keys)
    (a, b), (c, d) = rnd.sample(groups[(p, mt)], 2)
    bp, ba, bb, bmt = rnd.choice(facts)
    if b == d or (p, a, d, mt) in used or (a, d) in groups[(p, mt)] or (bp, ba, bb, bmt) in used: continue
    used.add((p, a, d, mt)); used.add((bp, ba, bb, bmt))
    new = "(%s %s %s)" % (p, a, d); sup = "(list (find-assertion-cycl '(%s %s %s) '%s))" % (bp, ba, bb, bmt)
    forms.append("(cyc-add-argument '%s %s '%s)\n" % (new, sup, mt))
    if (len(forms) // 2) % 2:
        forms.append("(cyc-unassert '(%s %s %s) '%s)\n" % (bp, ba, bb, bmt))
    else:
        forms.append("(cyc-remove-argument '%s %s '%s)\n" % (new, sup, mt))
open(out, 'w').write(''.join(forms))
print(len(forms), 'forms written to', out)

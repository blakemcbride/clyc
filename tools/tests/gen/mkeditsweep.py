#!/usr/bin/env python3
# mkeditsweep.py SEED N OUT: N forms (cyc-edit 'OLD 'NEW 'MT) for
# countforms-test.sh. OLD is a stored binary fact (P a b) picked at random,
# NEW is (P a d), d being the second argument of another stored fact of P in
# the same microtheory. Reads ../../../../opencyc-4.0-kb.lisp.
import re, sys, random, os
seed, n, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
kb = os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../../opencyc-4.0-kb.lisp')
pat = re.compile(r"^\(ke-assert '\((#\$[A-Za-z0-9_:-]+) (#\$[A-Za-z0-9_:-]+) (#\$[A-Za-z0-9_:-]+)\) (#\$[A-Za-z0-9_:-]+) :(?:default|monotonic) :(?:forward|backward)\)\s*$")
groups = {}
for line in open(kb, errors='replace'):
    m = pat.match(line)
    if m and m.group(1) not in ('#$termOfUnit',):
        groups.setdefault((m.group(1), m.group(4)), []).append((m.group(2), m.group(3)))
rnd = random.Random(seed)
keys = sorted(k for k, v in groups.items() if len(v) >= 2)
forms, used = [], set()
while len(forms) < n:
    p, mt = rnd.choice(keys)
    (a, b), (c, d) = rnd.sample(groups[(p, mt)], 2)
    if b == d or (p, a, b, mt) in used or (a, d) in groups[(p, mt)]: continue
    used.add((p, a, b, mt))
    forms.append("(cyc-edit '(%s %s %s) '(%s %s %s) '%s)\n" % (p, a, b, p, a, d, mt))
open(out, 'w').write(''.join(forms))
print(len(forms), 'forms written to', out)

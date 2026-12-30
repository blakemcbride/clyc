#!/usr/bin/env python3
# mkmergesweep.py SEED N OUT [EXCLUDE-FILE ...]: N merges of pairs of constants
# that are asserted instances of the same collection, for countforms-test.sh.
# Each constant is used once; constants named in the EXCLUDE files (earlier
# sweeps) are left out. Reads ../../../../opencyc-4.0-kb.lisp.
import re, sys, random, os
seed, n, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
used = set()
for f in sys.argv[4:]:
    used.update(re.findall(r'#\$[A-Za-z0-9_:-]+', open(f).read()))
kb = os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../../opencyc-4.0-kb.lisp')
groups = {}
pat = re.compile(r"^\(ke-assert '\(#\$isa (#\$[A-Za-z0-9_:-]+) (#\$[A-Za-z0-9_:-]+)\) #\$UniversalVocabularyMt ")
for line in open(kb, errors='replace'):
    m = pat.match(line)
    if m: groups.setdefault(m.group(2), []).append(m.group(1))
rnd = random.Random(seed)
cols = sorted(c for c, v in groups.items() if 2 <= len(v))
pairs = []
tries = 0
while len(pairs) < n and tries < 100000:
    tries += 1
    col = rnd.choice(cols)
    a, b = rnd.sample(groups[col], 2)
    if a in used or b in used or a == b: continue
    used.add(a); used.add(b)
    pairs.append((a, b))
open(out, 'w').write(''.join('(cyc-merge %s %s)\n' % p for p in pairs))
print(len(pairs), 'merges written to', out)

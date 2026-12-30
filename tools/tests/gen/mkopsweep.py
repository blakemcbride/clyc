#!/usr/bin/env python3
# mkopsweep.py OP SEED N OUT [EXCLUDE-FILE ...]: N forms (OP #$Constant) for
# countforms-test.sh, on constants picked at random from those with an
# asserted #$isa in #$UniversalVocabularyMt. With --plain as the last argument
# the constants that are predicates, functions, collection types or
# microtheories are left out. Constants named in the EXCLUDE files are left out.
import re, sys, random, os
args = sys.argv[1:]
plain = '--plain' in args
args = [a for a in args if a != '--plain']
op, seed, n, out = args[0], int(args[1]), int(args[2]), args[3]
used = set()
for f in args[4:]:
    used.update(re.findall(r'#\$[A-Za-z0-9_:-]+', open(f).read()))
kb = os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../../opencyc-4.0-kb.lisp')
pat = re.compile(r"^\(ke-assert '\(#\$isa (#\$[A-Za-z0-9_:-]+) (#\$[A-Za-z0-9_:-]+)\) #\$UniversalVocabularyMt ")
vocab = re.compile(r'Predicate|Function|Relation|Microtheory|Quantifier|Connective|CollectionType|SecondOrderCollection|Slot$|Role$|Attribute')
terms, bad = set(), set()
for line in open(kb, errors='replace'):
    m = pat.match(line)
    if m:
        terms.add(m.group(1))
        if vocab.search(m.group(2)): bad.add(m.group(1))
pool = sorted(t for t in terms if t not in used and not (plain and t in bad))
rnd = random.Random(seed)
picked = rnd.sample(pool, n)
open(out, 'w').write(''.join('(%s %s)\n' % (op, t) for t in picked))
print(len(picked), 'forms written to', out)

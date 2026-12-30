#!/usr/bin/env python3
# mknartsweep.py SEED N OUT: N trials of two forms for countforms-test.sh.
# Form 1 asserts a comment on a function term that is not in the KB, which
# makes the term: (cyc-assert '(#$comment (F B2) "t") #$BaseKB). (F B) is a
# stored term of a unary function and B2 another instance of a collection B
# is an instance of (so the new term is likely, not surely, well typed).
# Form 2 kills the new term. With a fourth argument 2: terms (F A B2) of
# binary functions, the second argument replaced.
# Reads ../../../../opencyc-4.0-kb.lisp.
import re, sys, random, os
seed, n, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
binary = len(sys.argv) > 4 and sys.argv[4] == '2'
kb = os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../../opencyc-4.0-kb.lisp')
tou = re.compile(r"^\(ke-assert '\(#\$termOfUnit \((#\$[A-Za-z0-9_:-]+) (#\$[A-Za-z0-9_:-]+ )?(#\$[A-Za-z0-9_:-]+)\) ")
isa = re.compile(r"^\(ke-assert '\(#\$isa (#\$[A-Za-z0-9_:-]+) (#\$[A-Za-z0-9_:-]+)\) ")
terms, types, members = [], {}, {}
for line in open(kb, errors='replace'):
    m = tou.match(line)
    if m:
        if bool(m.group(2)) == binary: terms.append((m.group(1) + (' ' + m.group(2).strip() if m.group(2) else ''), m.group(3)))
        continue
    m = isa.match(line)
    if m:
        types.setdefault(m.group(1), []).append(m.group(2))
        members.setdefault(m.group(2), []).append(m.group(1))
have = set(terms)
rnd = random.Random(seed)
forms, used = [], set()
while len(forms) < 2 * n:
    f, b = rnd.choice(terms)
    cols = [c for c in types.get(b, []) if 2 <= len(members[c]) <= 3000]
    if not cols: continue
    b2 = rnd.choice(members[rnd.choice(cols)])
    if b2 == b or (f, b2) in have or (f, b2) in used: continue
    used.add((f, b2))
    forms.append("(cyc-assert '(#$comment (%s %s) \"t\") #$BaseKB)\n" % (f, b2))
    if binary:
        # (the server's find-nart wants the arguments of a commutative
        # function in their canonical order, so both orders are tried)
        fn, a1 = f.split(' ')
        forms.append("(cyc-kill (fif (find-nart '(%s %s %s)) (find-nart '(%s %s %s)) (find-nart '(%s %s %s))))\n"
                     % (fn, a1, b2, fn, a1, b2, fn, b2, a1))
    else:
        forms.append("(cyc-kill (find-nart '(%s %s)))\n" % (f, b2))
open(out, 'w').write(''.join(forms))
print(len(forms), 'forms written to', out)

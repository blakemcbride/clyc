#!/usr/bin/env python3
"""lower.py BASE [RUN]: the tests of RUN (default gen/run-all-live.out, which
gets a line as each test ends) that score lower than in BASE, and counts.
Short output by design: use it while a full regression runs."""
import re, sys
def rd(f):
    d = {}
    for l in open(f, errors='replace'):
        m = re.match(r'[+-]?(\S+)\s+SAME (\d+) of (\d+)', l)
        if m: d[m.group(1)] = (int(m.group(2)), int(m.group(3)))
    return d
b = rd(sys.argv[1]); c = rd(sys.argv[2] if len(sys.argv) > 2 else 'gen/run-all-live.out')
both = [k for k in c if k in b]
lo = [(k, '%d of %d' % c[k], 'was %d' % b[k][0]) for k in both if c[k][0] < b[k][0]]
hi = [k for k in both if c[k][0] > b[k][0]]
print('scored', len(c), 'in both', len(both), 'new', len(c) - len(both), 'higher', len(hi), 'lower', len(lo))
for x in lo: print(' LOWER', *x)

#!/usr/bin/env python3
"""steps-diff.py FILE: FILE is the output of steps-test.sh. For each pair of
S (server) and C (Clyc) lines that differ, print the tag and only the items
that differ, by position (0 is the tag)."""
import sys
def items(line):
    line = line[2:].strip()[1:-1]; out = []; depth = 0; cur = ''; instr = False
    for ch in line:
        if ch == '"': instr = not instr
        if not instr:
            if ch == '(': depth += 1
            if ch == ')': depth -= 1
            if ch == ' ' and depth == 0:
                if cur: out.append(cur); cur = ''
                continue
        cur += ch
    if cur: out.append(cur)
    return out
ls = open(sys.argv[1]).read().split('\n')
width = int(sys.argv[2]) if len(sys.argv) > 2 else 400
for i in range(len(ls) - 1):
    if ls[i].startswith('S ') and ls[i + 1].startswith('C '):
        a = items(ls[i]); b = items(ls[i + 1])
        print(a[0] if a else '?', len(a), len(b))
        for k, (x, y) in enumerate(zip(a, b)):
            if x != y: print('  #%d S %s\n     C %s' % (k, x[:width], y[:width]))
print(ls[-2] if ls[-1] == '' else ls[-1])

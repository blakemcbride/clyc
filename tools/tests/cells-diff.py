#!/usr/bin/env python3
"""cells-diff.py FILE [WIDTH]: read the output of steps-test.sh (pairs of
"S (:TAG ...)" and "C (:TAG ...)" lines) and print, for each step that
differs, the items that differ: the step's tag, the item's place (from 0),
and the server's and Clyc's value. When both values are lists of strings
(sorted template answers), only what each side has alone is shown.

  ./steps-test.sh NAME > /tmp/out.txt; ./cells-diff.py /tmp/out.txt
"""
import re, sys

def cells(line):
    line = line[2:].strip()[1:-1]
    out, depth, cur, in_string, prev = [], 0, '', False, ''
    for c in line:
        if c == '"' and prev != '\\':
            in_string = not in_string
        if not in_string and c == '(':
            depth += 1
        if not in_string and c == ')':
            depth -= 1
        if c == ' ' and depth == 0 and not in_string:
            out.append(cur); cur = ''
        else:
            cur += c
        prev = c
    out.append(cur)
    return out

def strings(cell):
    return set(re.findall(r'"((?:[^"\\]|\\.)*)"', cell))

width = int(sys.argv[2]) if len(sys.argv) > 2 else 110
lines = open(sys.argv[1]).read().split('\n')
for a, b in zip(lines, lines[1:]):
    if a.startswith('S ') and b.startswith('C '):
        sa, sb = cells(a), cells(b)
        if len(sa) != len(sb):
            print(sa[0], 'has', len(sa) - 1, 'items on the server and', len(sb) - 1, 'on Clyc')
        for i, (x, y) in enumerate(zip(sa[1:], sb[1:])):
            if x != y:
                xs, ys = strings(x), strings(y)
                if (xs or ys) and x.startswith(('(', 'NIL')) and y.startswith(('(', 'NIL')):
                    print(sa[0], i, 'S only', sorted(xs - ys)[:8], '| C only', sorted(ys - xs)[:8])
                else:
                    print(sa[0], i, 'S', x[:width], '| C', y[:width])

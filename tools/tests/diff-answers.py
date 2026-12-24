#!/usr/bin/python3
"""diff-answers.py SERVER.txt CLYC.txt: for each query whose answers differ,
print how many each system gave and up to three answers only one of them has.
(answers-test.sh keeps Clyc's lines in the file named by $KEEP.)"""
import sys, importlib.util, os
spec = importlib.util.spec_from_file_location('sa', os.path.join(os.path.dirname(os.path.abspath(__file__)), 'sort-answers.py'))
def split(text):
    items, depth, start, in_string, i = [], 0, None, False, 0
    while i < len(text):
        c = text[i]
        if in_string:
            if c == '\\': i += 1
            elif c == '"':
                in_string = False
                if depth == 0: items.append(text[start:i+1]); start = None
        elif c == '"':
            in_string = True
            if depth == 0: start = i
        elif c == '(':
            if depth == 0: start = i
            depth += 1
        elif c == ')':
            depth -= 1
            if depth == 0: items.append(text[start:i+1]); start = None
        elif depth == 0:
            if c.isspace():
                if start is not None: items.append(text[start:i]); start = None
            elif start is None: start = i
        i += 1
    if start is not None: items.append(text[start:])
    return items
def parse(line):
    parts = split(line.strip()[1:-1])
    q = parts[1]; a = parts[2] if len(parts) > 2 else 'NIL'
    if not a.startswith('('): return q, {a} if a != 'NIL' else set()
    out = set()
    for ans in split(a[1:-1]):
        out.add(' '.join(sorted(split(ans[1:-1]))) if ans.startswith('(') else ans)
    return q, out
for s, c in zip(open(sys.argv[1]), open(sys.argv[2])):
    q, sa = parse(s); _, ca = parse(c)
    if sa != ca:
        print(q[:150]); print('  server %d, Clyc %d' % (len(sa), len(ca)))
        for x in sorted(sa - ca)[:3]: print('  S only:', x[:200])
        for x in sorted(ca - sa)[:3]: print('  C only:', x[:200])

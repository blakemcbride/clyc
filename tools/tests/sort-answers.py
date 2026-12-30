#!/usr/bin/python3
"""Filter: each line is (:A <query> <answers>); print it with the answers sorted,
so two systems that give the same answers in a different order compare equal."""
import sys

def split(text):
    """The top-level items of the s-expression list TEXT, without its parentheses."""
    items, depth, start, in_string, i = [], 0, None, False, 0
    while i < len(text):
        c = text[i]
        if in_string:
            if c == '\\':
                i += 1
            elif c == '"':
                in_string = False
                if depth == 0:
                    items.append(text[start:i + 1]); start = None
        elif c == '"':
            in_string = True
            if depth == 0:
                start = i
        elif c == '(':
            # (a token already begun, "#<", belongs to the item: a stored
            # function term prints as #<(...)>)
            if depth == 0 and start is None:
                start = i
            depth += 1
        elif c == ')':
            depth -= 1
            if depth == 0:
                if text[i + 1:i + 2] == '>':
                    i += 1
                items.append(text[start:i + 1]); start = None
        elif depth == 0:
            if c.isspace():
                if start is not None:
                    items.append(text[start:i]); start = None
            elif start is None:
                start = i
        i += 1
    if start is not None:
        items.append(text[start:])
    return items

for line in sys.stdin:
    line = line.rstrip('\n')
    parts = split(line[1:-1]) if line.startswith('(') and line.endswith(')') else []
    if len(parts) == 3 and parts[2].startswith('('):
        answers = split(parts[2][1:-1])
        # the bindings inside one answer may come in either order too
        answers = sorted('(%s)' % ' '.join(sorted(split(a[1:-1]))) if a.startswith('((?') else a
                         for a in answers)
        line = '(%s %s (%s))' % (parts[0], parts[1], ' '.join(answers))
    print(line)

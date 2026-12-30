# Used by deds.sh: one deduction to a line, "(:D (support ...))". Rule
# variables are blanked and the supports of each deduction sorted, so that the
# server's and Clyc's lines compare.
import re, sys
for line in sys.stdin:
    line = line.rstrip('\n')
    line = line.replace('#<AS:', '').replace('#<', '').replace('>', '')
    line = re.sub(r'\?[A-Za-z0-9-]+', '?', line)
    m = re.match(r'^\(:D \((.*)\)\)\s*$', line)
    if not m:
        print(line); continue
    body, items, depth, cur = m.group(1), [], 0, ''
    for ch in body:
        if ch == '(':
            depth += 1
        elif ch == ')':
            depth -= 1
        if ch == ' ' and depth == 0:
            if cur: items.append(cur)
            cur = ''
        else:
            cur += ch
    if cur: items.append(cur)
    print('(:D (' + ' '.join(sorted(items)) + '))')

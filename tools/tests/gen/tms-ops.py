# ops.py NAME [UPTO-TAG]: the changes of a mktms test in order, readable
import sys,re
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
for l in open(T+sys.argv[1]+'-clyc.lisp'):
    m=re.match(r'\(pr \(list :(\w+) ',l)
    if not m or m.group(1) in ('setup','kill'): continue
    ops=re.findall(r"\(callf \(quote (cyc-(?:un)?assert)\) \(list (.*?) (\*m[ab]?\*)( \(quote \(:direction :forward\)\))?\)\)",l)
    for f,o,mt,d in ops:
        o=re.sub(r'\(quote (\?\w)\)',r'\1',o).replace('(list ','(').replace('*','').replace('#$','')
        print(m.group(1),'+' if f=='cyc-assert' else '-',o,'' if mt=='*m*' else mt,'FWD' if d else '')
    if len(sys.argv)>2 and m.group(1)==sys.argv[2]: break

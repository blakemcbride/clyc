# cmp.py OLD NEW: compare two outputs of all.sh. Prints scores that are lower
# or whose total changed, the count of higher ones, tests missing from NEW and
# the other lines that differ.
import re, sys, difflib
def load(f):
    d={}
    for l in open(f,errors='replace'):
        m=re.match(r'^(\S+)\s+SAME (\d*) of (\d+)',l)
        if m: d.setdefault(m.group(1),[]).append((int(m.group(2) or -1),int(m.group(3))))
    return d
a=load(sys.argv[1]); b=load(sys.argv[2])
g=[];l=[]
for k,v in b.items():
    if k in a:
        for x,y in zip(a[k],v):
            if y[0]>x[0] and y[1]==x[1]: g.append(f"{k} {x[0]}->{y[0]}/{y[1]}")
            elif y!=x: l.append(f"{k} {x[0]}/{x[1]}->{y[0]}/{y[1]}")
print('HIGHER',len(g),'; '.join(g))
print('LOWER OR CHANGED',len(l),'; '.join(l))
print('MISSING',[k for k in a if k not in b])
print('NEW',[k for k in b if k not in a])
def rest(f): return [x.rstrip('\n') for x in open(f,errors='replace') if not re.match(r'^\S+\s+SAME \d* of \d+',x)]
d=[x for x in difflib.unified_diff(rest(sys.argv[1]),rest(sys.argv[2]),lineterm='',n=0) if not x.startswith(('---','+++','@@'))]
print('OTHER LINES',len(d))
for x in d[:40]: print(x[:200])

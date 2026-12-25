# mksampand.py [SEED [NAME]]: conjunctions of two drawn KB facts that share a term
# (answers test NAME, default sampand). For each predicate two facts are drawn; each is
# joined with another fact that mentions one of its constants, the shared term open
# in both, and again with a second argument of the other fact open as well.
import re,random,sys
seed=int(sys.argv[1]) if len(sys.argv)>1 else 1
name=sys.argv[2] if len(sys.argv)>2 else 'sampand'
pat=re.compile(r"^\(ke-assert '\((#\$[A-Za-z0-9_?-]+)((?: (?:#\$[A-Za-z0-9_?-]+|-?\d+(?:\.\d+)?|\"[^\"\\]{0,40}\"|\(#\$[A-Za-z0-9_?-]+(?: (?:#\$[A-Za-z0-9_?-]+|-?\d+(?:\.\d+)?|\"[^\"\\]{0,40}\"))+\)))+)\) #\$[A-Za-z0-9_-]+ :(?:default|monotonic) :(?:forward|backward)\)$")
skip={'#$comment','#$termOfUnit'}
argpat=re.compile(r'\([^()]*\)|#\$[A-Za-z0-9_?-]+|-?\d+(?:\.\d+)?|"[^"]*"')
by={}; mention={}
for line in open('/home/blake/Backup/Cyc/opencyc-4.0-kb.lisp',encoding='latin-1'):
    m=pat.match(line.rstrip('\n'))
    if not m or m.group(1) in skip: continue
    args=tuple(argpat.findall(m.group(2)))
    f=(m.group(1),args)
    by.setdefault(m.group(1),[]).append(f)
    for a in set(args):
        if a.startswith('#$'): mention.setdefault(a,[]).append(f)
r=random.Random(seed)
preds=sorted(by); r.shuffle(preds)
def show(f,sub):
    return '(%s %s)'%(f[0],' '.join(sub.get(i,a) for i,a in enumerate(f[1])))
out=[]
for p in preds:
  for fa in r.sample(by[p],min(2,len(by[p]))):
    cands=[(i,a) for i,a in enumerate(fa[1]) if a.startswith('#$') and 1<len(mention[a])<=3000]
    if not cands: continue
    i,t=r.choice(cands)
    others=[f for f in mention[t] if f!=fa]
    if not others: continue
    fb=r.choice(others)
    js=[j for j,a in enumerate(fb[1]) if a==t]
    sa={i2:'?X' for i2,a in enumerate(fa[1]) if a==t}
    sb={j:'?X' for j in js}
    out.append('(#$and %s %s)'%(show(fa,sa),show(fb,sb)))
    out.append('(#$and %s %s)'%(show(fb,sb),show(fa,sa)))
    rest=[j for j in range(len(fb[1])) if j not in js]
    if rest:
        sb2=dict(sb); sb2[r.choice(rest)]='?Y'
        out.append('(#$and %s %s)'%(show(fa,sa),show(fb,sb2)))
    rest=[k for k in range(len(fa[1])) if k not in sa]
    if rest:
        sa2=dict(sa); sa2[r.choice(rest)]='?Y'
        out.append('(#$and %s %s)'%(show(fa,sa2),show(fb,{})))
open('/home/blake/Backup/Cyc/clyc/tools/tests/%s-queries.txt'%name,'w').write('\n'.join(out)+'\n')
print(len(by),len(out))

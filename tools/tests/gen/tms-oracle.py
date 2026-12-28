# tms-oracle.py NAME STATEFILE D1,D2 CLYCOUT : for a backward mktms.py test with Horn rules only (mode b, no TMS_SHAPES),
# the number of answers of each predicate whose proof is at most D rule steps high, worked out here, against the
# server's and Clyc's counts. STATEFILE is what TMS_STATE=FILE made mktms.py write; CLYCOUT the output of steps-test.sh.
# Neither system gives exactly these numbers (both share problems between places of different depth); the use is to see
# on which side of them a difference lies. NU=n for other than 4 unary predicates, SHOW=n lines.
import sys,json,re,itertools
name,sf,ds,cout=sys.argv[1:5]; D=[int(x) for x in ds.split(',')]
d=json.load(open(sf))
inds=['a','b','c','d','g']
def parse(s):
    s=s.replace('(',' ( ').replace(')',' ) ').split()
    def rd(i):
        if s[i]=='(':
            l=[]; i+=1
            while s[i]!=')':
                x,i=rd(i); l.append(x)
            return l,i+1
        return s[i],i+1
    return rd(0)[0]
def lits(x): return x[1:] if x[0]=='#$and' else [x]
def vars_(x): return sorted({t for l in x for t in l if isinstance(t,str) and t.startswith('?')})
def sub(l,b): return tuple(b.get(t,t) for t in l)
def heights(rules,facts):
    R=[]
    for r in rules:
        p=parse(r); R.append((lits(p[1]),p[2]))
    cost={tuple(parse(f)):0 for f in facts}
    changed=True
    while changed:
        changed=False
        for body,head in R:
            vs=vars_(body+[head])
            for vals in itertools.product(inds,repeat=len(vs)):
                b=dict(zip(vs,vals))
                try: c=1+max(cost[sub(l,b)] for l in body)
                except KeyError: continue
                h=sub(head,b)
                if c<cost.get(h,99): cost[h]=c; changed=True
    return cost
def lines(fn,pre):
    r={}
    for l in open(fn,errors='replace'):
        if l.startswith(pre+'(:C'):
            t=l[len(pre):].strip().strip('()').split(); r[t[0][1:].lower()]=t[1:]
    return r
sv=lines('/home/blake/Backup/Cyc/clyc/tools/tests/%s-server.out'%name,''); cl=lines(cout,'C ')
allc=lines(cout,'S ')
preds=sorted({k[0] for st in d['states'] for f in st[2] for k in [tuple(parse(f))]}|{parse(r)[2][0] for st in d['states'] for r in st[1]})
un=sorted(p for p in preds if p.startswith('p')); bi=sorted(p for p in preds if p.startswith('r'))
import os
NU=int(os.environ.get('NU','4')); un=['p%d'%i for i in range(NU)]; bi=['r0','r1']
tot=so=co=0; out=[]
for tag,rules,facts in d['states']:
    h=heights(rules,facts)
    exp=[]
    for dd in D:
        for p in un+bi: exp.append(sum(1 for k,v in h.items() if k[0]==p and v<=dd))
    s=sv.get(tag); c=cl.get(tag,s)   # steps-test prints only the lines that differ
    if s is None: continue
    s=[int(x) for x in s[-len(exp):]]; c=[int(x) for x in c[-len(exp):]]
    for i,(e,a,b) in enumerate(zip(exp,s,c)):
        tot+=1; so+=(a==e); co+=(b==e)
        if a!=e or b!=e: out.append(('%s[%s d%d] oracle %d server %d clyc %d'%(tag,(un+bi)[i%len(un+bi)],D[i//len(un+bi)],e,a,b),b<e,a<e))
print(name,'counts',tot,'server=oracle',so,'clyc=oracle',co,'clyc below oracle',len([x for x in out if x[1]]),'server below oracle',len([x for x in out if x[2]]))
for x in out[:int(os.environ.get('SHOW','12'))]: print('   ',x[0])

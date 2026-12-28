# tacdiff.py OUT : after runstore.sh OUT, the problems both stores have whose tactics differ, and a count by kind
import sys,re,collections,os
S=os.environ.get('TMS_SCRATCH','/tmp/tms-scratch')+'/'; n=sys.argv[1]
NAMES={'REMOVAL-RELATION-ALL-INSTANCE-ITERATE':'REMOVAL-RELATION-TYPE','REMOVAL-RELATION-ALL-INSTANCE-UNIFY':'REMOVAL-RELATION-TYPE','REMOVAL-RELATION-INSTANCE-ALL-UNIFY':'REMOVAL-RELATION-TYPE','REMOVAL-RELATION-INSTANCE-ALL-ITERATE':'REMOVAL-RELATION-TYPE','REMOVAL-RELATION-ALL-EXISTS-UNIFY':'REMOVAL-RELATION-TYPE','REMOVAL-RELATION-EXISTS-ALL-UNIFY':'REMOVAL-RELATION-TYPE'}
def probs(f,server):
    d={}
    for l in open(f,errors='replace'):
        m=re.match(r'\(:PROB (\d+) <(\S+) (.*)> (\d+) (\S+)\)',l.strip()) if server else re.match(r'\(:PROB (\d+) :(\S+) "(.*)" (\d+) (\S+) ',l.strip())
        if m: d[m.group(1)]=m.group(3)
    return d
def tacs(f,server,pq):
    d=collections.defaultdict(list)
    for l in open(f,errors='replace'):
        l=l.strip()
        if server:
            m=re.match(r'\(:TAC (\d+) :(\S+) <(\S+) TACTIC [\d.]+:\((\S+) (\S+)\)>\)',l)
            if not m: continue
            i,st,mod,prod,lev=m.groups()
        else:
            m=re.match(r'\(:TAC (\d+) :(\S+) :(\S+) (?:\((\S+) :(\S+)\)|:?(\S+)) (\S+)\)',l)
            if not m: continue
            i,st,mod,prod,lev,pref,look=m.groups()
            if pref: prod,lev='NIL',pref
        if st!='POSSIBLE': prod='-'
        if mod.startswith('DETERMINE-NEW'): lev='-'
        mod=NAMES.get(mod,mod)
        if i in pq: d[pq[i]].append((mod,st,prod,lev))
    return d
sp=probs(S+n+'.sp',True); cp=probs(S+n+'.cp',False)
s=tacs(S+n+'.st',True,sp); c=tacs(S+n+'.ct',False,cp)
kinds=collections.Counter(); nd=0; both=set(sp.values())&set(cp.values())
for q in sorted(both):
    a=sorted(s.get(q,[])); b=sorted(c.get(q,[]))
    if a!=b:
        nd+=1
        if '-v' in sys.argv: print(q[:110]); print('   S',' '.join('/'.join(t) for t in a if t not in b) or '='); print('   C',' '.join('/'.join(t) for t in b if t not in a) or '=')
        ca=collections.Counter(a); cb=collections.Counter(b)
        for t in (ca-cb): kinds['S '+'/'.join(t)]+=1
        for t in (cb-ca): kinds['C '+'/'.join(t)]+=1
for k,v in kinds.most_common(40): print('KIND %4d %s'%(v,k))
print('TACDIFF problems in both %d with different tactics %d'%(len(both),nd))

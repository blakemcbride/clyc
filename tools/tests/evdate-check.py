#!/usr/bin/env python3
# evdate-check.py FILE: checks the (:Pnn Dd (...)) lines that the scenario of
# gen/mkevdate.py printed with the group :event-dates on, against a reckoning
# done apart from Clyc: every placing of the ends of the two things that
# their dates allow is tried on a grid, and a relation is true when it holds
# for all of them, false when for none, unknown otherwise. Prints what is
# wrong (an answer the dates do not force) and what is missed (no answer
# where they do), and the counts.
import re, sys
def Y(y): return (y*360,(y+1)*360)
def M(m,y): return (y*360+(m-1)*30, y*360+m*30)
INF=10**9
dates={'Y1999':Y(1999),'Y2005':Y(2005),'Y1990':Y(1990),'Y2010':Y(2010),'Y2000':Y(2000),'Y2001':Y(2001),'Y1995':Y(1995),'Y2020':Y(2020),'Mar1999':M(3,1999),'Jun1999':M(6,1999),'Jun2005':M(6,2005)}
ev={'e1':{'s':['Y1999'],'e':['Y1999']},'e2':{'s':['Y2005'],'e':['Y2005']},'e3':{'s':['Y1999'],'e':['Y1999']},'e4':{'s':['Y1990'],'e':['Y2010']},'e5':{'s':['Mar1999'],'e':['Mar1999']},'e6':None,'e7':{'s':['Y2001'],'e':[]},'e8':{'s':[],'e':['Y1995']},'e9':{'s':['Jun1999'],'e':['Jun2005']}}
def cands(t):
    if t in dates: return [dates[t]]
    c=ev[t]
    if c is None: return None
    slo,shi,elo,ehi=-INF,INF,-INF,INF
    for d in c['s']: slo=max(slo,dates[d][0]); shi=min(shi,dates[d][1]-1)
    for d in c['e']: elo=max(elo,dates[d][0]+1); ehi=min(ehi,dates[d][1])
    pts=sorted(set([p for d in dates.values() for p in (d[0]-1,d[0],d[0]+1,d[1]-1,d[1],d[1]+1)]+[-10**7,10**7]))
    return [(s,e) for s in pts if slo<=s<=shi for e in pts if elo<=e<=ehi and s<e]
R={'startsAfterEndingOf':lambda s1,e1,s2,e2: s1>=e2,'startsAfterStartingOf':lambda s1,e1,s2,e2: s1>s2,'endsAfterEndingOf':lambda s1,e1,s2,e2:e1>e2,'endsAfterStartingOf':lambda s1,e1,s2,e2:e1>s2,
'temporallySubsumes':lambda s1,e1,s2,e2: s1<=s2 and e2<=e1,'temporallyIntersects':lambda s1,e1,s2,e2: s1<e2 and s2<e1,'temporallyDisjoint':lambda s1,e1,s2,e2: not (s1<e2 and s2<e1),'cotemporal':lambda s1,e1,s2,e2: s1==s2 and e1==e2,
'contiguousAfter':lambda s1,e1,s2,e2: s1==e2,'startsDuring':lambda s1,e1,s2,e2: s2<s1<e2,'endsDuring':lambda s1,e1,s2,e2: s2<e1<e2,'temporalBoundsContain':lambda s1,e1,s2,e2: s1<s2 and e2<e1,'temporallyCoterminal':lambda s1,e1,s2,e2:e1==e2,'temporallyCooriginating':lambda s1,e1,s2,e2:s1==s2,'overlapsStart':lambda s1,e1,s2,e2: s1<s2 and s2<e1 and e1<e2}
rels=list(R)
pairs=[('e2','e1'),('e1','e2'),('e1','e3'),('e4','e2'),('e2','e4'),('e4','e1'),('e5','e1'),('e1','e5'),('e1','e6'),('e6','e1'),('e7','e8'),('e8','e7'),('e7','e1'),('e1','e7'),('e8','e2'),('e9','e1'),('e9','e2'),('e4','e9'),('e9','e4'),('e1','e1')]
dpairs=[('e2','Y2000'),('Y2000','e2'),('e1','Y1999'),('Y1999','e1'),('e4','Y2000'),('Y2000','e4'),('e5','Y1999'),('Y1999','e5'),('e7','Y1990'),('Y2020','e8'),('e6','Y2000'),('Y1999','Y2005')]
out={}
for l in open(sys.argv[1], errors='replace'):
    m=re.match(r'\(:P(\d\d)D(\d) \(([01 ]*)\)\)',l)
    if m: out[(int(m.group(1)),int(m.group(2)))]=[int(x) for x in m.group(3).split()]
wrong=missed=given=total=forced=0; shown=0
for k,(a,b) in enumerate(pairs+dpairs):
    if a==b: continue
    ca,cb=cands(a),cands(b)
    for depth in (0,1):
        got=out[(k,depth)]
        for i,r in enumerate(rels):
            pos,neg=got[2*i],got[2*i+1]; total+=1
            want=None
            if ca is not None and cb is not None:
                vals={R[r](s1,e1,s2,e2) for (s1,e1) in ca for (s2,e2) in cb}
                want = True if vals=={True} else False if vals=={False} else None
            if want is not None: forced+=1
            if pos or neg: given+=1
            if (pos and want is not True) or (neg and want is not False):
                wrong+=1
                if shown<12: shown+=1; print('WRONG',a,b,r,'depth',depth,'pos',pos,'neg',neg,'forced:',want)
            elif want is not None and not (pos or neg):
                missed+=1
                if shown<12: shown+=1; print('MISSED',a,b,r,'depth',depth,'forced:',want)
print('EVDATE-CHECK questions %d, forced by the dates %d, answered %d, wrong %d, missed %d'%(total,forced,given,wrong,missed))

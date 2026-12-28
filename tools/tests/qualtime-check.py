#!/usr/bin/env python3
# qualtime-check.py FILE: checks the (:GnnPab (...)) lines that the scenario
# of gen/mkqualtime.py printed with the group :qualitative on. For each group
# every placing of its four events on a grid of eight points (enough for the
# eight ends) that makes the group's facts true is tried; a relation between
# two events is forced true when it holds in all of them and forced false
# when in none. An answer that is not forced is WRONG; a forced one with no
# answer is MISSED (the method is sound but not complete, so some may be).
import re, sys, os, itertools
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import importlib.util
spec=importlib.util.spec_from_file_location('w', os.path.join(os.path.dirname(os.path.abspath(__file__)),'qualtime-world.py')); w=importlib.util.module_from_spec(spec); spec.loader.exec_module(w)
R={'startsAfterEndingOf':lambda s1,e1,s2,e2: s1>=e2,'startsAfterStartingOf':lambda s1,e1,s2,e2: s1>s2,'endsAfterEndingOf':lambda s1,e1,s2,e2:e1>e2,'endsAfterStartingOf':lambda s1,e1,s2,e2:e1>s2,
'temporallySubsumes':lambda s1,e1,s2,e2: s1<=s2 and e2<=e1,'temporallyIntersects':lambda s1,e1,s2,e2: s1<e2 and s2<e1,'temporallyDisjoint':lambda s1,e1,s2,e2: not (s1<e2 and s2<e1),'cotemporal':lambda s1,e1,s2,e2: s1==s2 and e1==e2,
'contiguousAfter':lambda s1,e1,s2,e2: s1==e2,'startsDuring':lambda s1,e1,s2,e2: s2<s1<e2,'endsDuring':lambda s1,e1,s2,e2: s2<e1<e2,'temporalBoundsContain':lambda s1,e1,s2,e2: s1<s2 and e2<e1,'temporallyCoterminal':lambda s1,e1,s2,e2:e1==e2,'temporallyCooriginating':lambda s1,e1,s2,e2:s1==s2,'overlapsStart':lambda s1,e1,s2,e2: s1<s2 and s2<e1 and e1<e2,
'temporallyFinishedBy':lambda s1,e1,s2,e2: e1==e2 and s1<s2,'temporallyStartedBy':lambda s1,e1,s2,e2: s1==s2 and e2<e1}
assert list(R)==w.RELS
ivs=[(s,e) for s in range(8) for e in range(s+1,9)]
out={}
for l in open(sys.argv[1], errors='replace'):
    m=re.match(r'\(:G(\d\d)P(\d)(\d) \(([01 ]*)\)\)',l)
    if m: out[(int(m.group(1)),int(m.group(2)),int(m.group(3)))]=[int(x) for x in m.group(4).split()]
total=forced=given=wrong=missed=shown=stored=0
for g,facts in enumerate(w.GROUPS):
    models=[]
    def extend(partial):
        k=len(partial)
        if k==w.N: models.append(tuple(partial)); return
        for iv in ivs:
            ok=True
            for r,a,b in facts:
                if max(a,b)==k:
                    A=iv if a==k else partial[a]; B=iv if b==k else partial[b]
                    if not R[r](*A,*B): ok=False; break
            if ok: extend(partial+[iv])
    extend([])
    assert models
    for a in range(w.N):
        for b in range(w.N):
            if a==b: continue
            got=out[(g,a,b)]
            for i,r in enumerate(w.RELS):
                vals={R[r](*m[a],*m[b]) for m in models}
                want=True if vals=={True} else False if vals=={False} else None
                pos,neg=got[2*i],got[2*i+1]; total+=1
                if want is not None: forced+=1
                if pos or neg: given+=1
                if (r,a,b) in facts: stored+=1
                if (pos and want is not True) or (neg and want is not False):
                    wrong+=1
                    if shown<12: shown+=1; print('WRONG group',g,r,a,b,'pos',pos,'neg',neg,'forced:',want,'facts',facts)
                elif want is not None and not (pos or neg):
                    missed+=1
                    if shown<12: shown+=1; print('MISSED group',g,r,a,b,'forced:',want,'facts',facts)
print('QUALTIME-CHECK questions %d, forced by the facts %d (stored as facts %d), answered %d, wrong %d, missed %d'%(total,forced,stored,given,wrong,missed))

#!/usr/bin/env python3
# qualcompass-check.py FILE [FILE-WITH-THE-GROUP-OFF]: checks the
# (:GnnPab (...)) lines that the scenario of gen/mkqualcompass.py printed with
# the group :qualitative on. For each group every placing of its four places
# on a grid of four by four that makes the group's facts true is tried (the
# predicates read on two axes); a direction between two places is forced
# true when it holds in all of them and forced false when in none. An answer
# that some placing contradicts is WRONG, unless the second file, the same
# scenario with the extensions off, has it too: then it is the port's (the
# server's reading of these predicates is not this one) and is counted apart.
# A forced answer that is not given is MISSED.
import re, sys, os
sys.dont_write_bytecode = True
import importlib.util
spec=importlib.util.spec_from_file_location('w', os.path.join(os.path.dirname(os.path.abspath(__file__)),'qualcompass-world.py')); w=importlib.util.module_from_spec(spec); spec.loader.exec_module(w)
def rel(a,b):
    dx=a[0]-b[0]; dy=a[1]-b[1]
    if dx==0 and dy==0: return 'eq'
    if dx==0: return 'n' if dy>0 else 's'
    if dy==0: return 'e' if dx>0 else 'w'
    return ('n' if dy>0 else 's')+('e' if dx>0 else 'w')
SETS={k:set(v) for k,v in w.SETS.items()}
pts=[(x,y) for x in range(4) for y in range(4)]
def read(f):
    out={}
    for l in open(f, errors='replace'):
        m=re.match(r'\(:G(\d\d)P(\d)(\d) \(([01 ]*)\)\)',l)
        if m: out[(int(m.group(1)),int(m.group(2)),int(m.group(3)))]=[int(x) for x in m.group(4).split()]
    return out
out=read(sys.argv[1]); off=read(sys.argv[2]) if len(sys.argv)>2 else {}
total=forced=given=wrong=missed=shown=port=0
for g,facts in enumerate(w.GROUPS):
    seen=[[set() for b in range(w.N)] for a in range(w.N)]
    def extend(partial):
        k=len(partial)
        if k==w.N:
            for a in range(w.N):
                for b in range(w.N):
                    if a!=b: seen[a][b].add(rel(partial[a],partial[b]))
            return
        for r in pts:
            ok=True
            for p,a,b in facts:
                if max(a,b)==k:
                    A=r if a==k else partial[a]; B=r if b==k else partial[b]
                    if rel(A,B) not in SETS[p]: ok=False; break
            if ok: extend(partial+[r])
    extend([])
    for a in range(w.N):
        for b in range(w.N):
            if a==b: continue
            got=out[(g,a,b)]
            for i,p in enumerate(w.ASK):
                rels=seen[a][b]
                want=True if rels<=SETS[p] else False if not (rels&SETS[p]) else None
                pos,neg=got[2*i],got[2*i+1]; total+=1
                if want is not None: forced+=1
                if pos or neg: given+=1
                if (pos and want is not True) or (neg and want is not False):
                    o=off.get((g,a,b))
                    if o and ((pos and o[2*i]) or (neg and o[2*i+1])): port+=1; continue
                    wrong+=1
                    if shown<12: shown+=1; print('WRONG group',g,p,a,b,'pos',pos,'neg',neg,'forced:',want,'facts',facts)
                elif want is not None and not (pos or neg):
                    missed+=1
                    if shown<12: shown+=1; print('MISSED group',g,p,a,b,'forced:',want,'facts',facts)
print('QUALCOMPASS-CHECK questions %d, forced by the facts %d, answered %d, wrong %d, missed %d%s'%(total,forced,given,wrong,missed,(' (and %d answers of the port, given with the extensions off too, that a placing contradicts)'%port) if off else ''))

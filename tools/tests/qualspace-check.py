#!/usr/bin/env python3
# qualspace-check.py FILE [FILE-WITH-THE-GROUP-OFF]: checks the (:GnnPab (...)) lines that the scenario
# of gen/mkqualspace.py printed with the group :qualitative on. For each
# group every placing of its four regions (sets of cells of a row of five)
# that makes the group's facts true is tried; a relation between two regions
# is forced true when it holds in all of them and forced false when in none.
# An answer that some placing contradicts is WRONG. A forced one with no
# answer is MISSED; that can also be the row of five cells being too poor to
# show a placing that richer regions allow, so MISSED is not a fault by
# itself, and #$properGeographicalSubRegions is never affirmed on purpose.
# With a second file, the same scenario run with the extensions off, an
# answer that is in it too is the port's and not the extension's, and is
# counted apart when a placing contradicts it: the KB makes
# #$spatiallySubsumes a spec of the asymmetric #$spatiallyContains, so the
# server and the port deny (#$spatiallySubsumes B A) once A subsumes B, though
# by the predicate's comment two things of the same extent subsume each
# other.
import re, sys, os
sys.dont_write_bytecode = True
import importlib.util
spec=importlib.util.spec_from_file_location('w', os.path.join(os.path.dirname(os.path.abspath(__file__)),'qualspace-world.py')); w=importlib.util.module_from_spec(spec); spec.loader.exec_module(w)
def rcc(a,b):
    if a==b: return 'eq'
    if not a&b: return 'ec' if a&((b<<1)|(b>>1)) else 'dc'
    def edge(i,o): return bool(i&1) or bool(((i<<1)|(i>>1)) & ~o)
    if not a&~b: return 'tpp' if edge(a,b) else 'ntpp'
    if not b&~a: return 'tppi' if edge(b,a) else 'ntppi'
    return 'po'
SETS={k:set(v) for k,v in w.SETS.items()}
regions=list(range(1,1<<w.K))
REL={(a,b):rcc(a,b) for a in regions for b in regions}
out={}
for l in open(sys.argv[1], errors='replace'):
    m=re.match(r'\(:G(\d\d)P(\d)(\d) \(([01 ]*)\)\)',l)
    if m: out[(int(m.group(1)),int(m.group(2)),int(m.group(3)))]=[int(x) for x in m.group(4).split()]
off={}
if len(sys.argv)>2:
    for l in open(sys.argv[2], errors='replace'):
        m=re.match(r'\(:G(\d\d)P(\d)(\d) \(([01 ]*)\)\)',l)
        if m: off[(int(m.group(1)),int(m.group(2)),int(m.group(3)))]=[int(x) for x in m.group(4).split()]
total=forced=given=wrong=missed=shown=port=0
for g,facts in enumerate(w.GROUPS):
    seen=[[set() for b in range(w.N)] for a in range(w.N)]
    def extend(partial):
        k=len(partial)
        if k==w.N:
            for a in range(w.N):
                for b in range(w.N):
                    if a!=b: seen[a][b].add(REL[(partial[a],partial[b])])
            return
        for r in regions:
            ok=True
            for p,a,b in facts:
                if max(a,b)==k:
                    A=r if a==k else partial[a]; B=r if b==k else partial[b]
                    if REL[(A,B)] not in SETS[p]: ok=False; break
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
                    if shown<12 and not (p=='properGeographicalSubRegions' and want): shown+=1; print('MISSED group',g,p,a,b,'forced:',want,'facts',facts)
print('QUALSPACE-CHECK questions %d, forced by the facts %d, answered %d, wrong %d, missed %d%s'%(total,forced,given,wrong,missed,(' (and %d answers of the port, given with the extensions off too, that a placing contradicts)'%port) if off else ''))

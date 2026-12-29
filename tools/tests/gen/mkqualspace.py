#!/usr/bin/env python3
# mkqualspace.py [SEED]: writes qualspace-steps.txt, qualspace-clyc.lisp,
# qualspace-server.subl and qualspace-world.py into tools/tests. Twelve
# groups of four regions; each group has a hidden placing of its regions (a
# region is a set of cells of a row of five) and a few facts that are true
# of it, stated with Cyc's predicates of place. Every relation between every
# two regions of a group is then asked for, and for its negation. With
# Clyc's extensions off the answers are compared with the server's
# (steps-test.sh qualspace); with the group :qualitative on they are checked
# by qualspace-check.py (qualspaceext-test.sh).
import os, random, sys
seed=int(sys.argv[1]) if len(sys.argv)>1 else 4
rnd=random.Random(seed)
T=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..')
K=5
def rcc(a,b):
    if a==b: return 'eq'
    if not a&b: return 'ec' if a&((b<<1)|(b>>1)) else 'dc'
    def edge(i,o): return bool(i&1) or bool(((i<<1)|(i>>1)) & ~o)
    if not a&~b: return 'tpp' if edge(a,b) else 'ntpp'
    if not b&~a: return 'tppi' if edge(b,a) else 'ntppi'
    return 'po'
SETS={'spatiallySubsumes':{'eq','tppi','ntppi'},'spatiallyDisjoint':{'dc','ec'},'spatiallyIntersects':{'po','tpp','ntpp','tppi','ntppi','eq'},'cospatial':{'eq'},'touches-Externally':{'ec'},'properGeographicalSubRegions':{'tppi','ntppi'},
      'bordersOn':{'ec'},'geographicalSubRegions':{'eq','tppi','ntppi'}}
ASK=['spatiallySubsumes','spatiallyDisjoint','spatiallyIntersects','cospatial','touches-Externally','properGeographicalSubRegions']
G=12; N=4
names=[('m','ClycQsM')]+[('g%dr%d'%(g,i),'ClycQsG%dR%d'%(g,i)) for g in range(G) for i in range(N)]
groups=[]
for g in range(G):
    while True:
        rg=[rnd.randrange(1,1<<K) for i in range(N)]
        if len(set(rg))>=N-1: break
    facts=[]; want=rnd.choice([3,3,4,4,5]); tries=0
    while len(facts)<want and tries<300:
        tries+=1
        a,b=rnd.sample(range(N),2)
        true=[p for p in SETS if rcc(rg[a],rg[b]) in SETS[p]]
        # the telling ones more often than "intersects"
        true=[p for p in true if p!='spatiallyIntersects' or rnd.random()<0.4]
        if not true: continue
        p=rnd.choice(true)
        if not any(f[1:]==(a,b) or f[1:]==(b,a) for f in facts): facts.append((p,a,b))
    groups.append((rg,facts))
steps=[]
for v,n in names: steps.append('(csetq *%s* (cyc-create-new-ephemeral "%s"))'%(v,n))
setup=['(cyc-assert (list #$isa *m* #$Microtheory) #$UniversalVocabularyMt)','(cyc-assert (list #$genlMt *m* #$BaseKB) #$UniversalVocabularyMt)']
setup+=['(cyc-assert (list #$isa *%s* #$GeographicalRegion) *m*)'%v for v,n in names[1:]]
steps.append('(print (list :setup %s))'%' '.join(setup))
for g,(rg,facts) in enumerate(groups):
    steps.append('(print (list :facts%02d %s))'%(g,' '.join('(cyc-assert (list #$%s *g%dr%d* *g%dr%d*) *m*)'%(p,g,a,g,b) for p,a,b in facts)))
def q(sent): return '(fif (new-cyc-query %s *m* (quote (:max-transformation-depth 0 :max-time 20))) 1 0)'%sent
for g in range(G):
    for a in range(N):
        for b in range(N):
            if a==b: continue
            parts=[]
            for p in ASK:
                s='(list #$%s *g%dr%d* *g%dr%d*)'%(p,g,a,g,b)
                parts.append(q(s)); parts.append(q('(list #$not %s)'%s))
            steps.append('(print (list :g%02dp%d%d (list %s)))'%(g,a,b,' '.join(parts)))
steps.append('(print (list :kill %s))'%' '.join('(cyc-kill *%s*)'%v for v,n in names))
open(os.path.join(T,'qualspace-steps.txt'),'w').write('\n'.join(steps)+'\n')
open(os.path.join(T,'qualspace-server.subl'),'w').write('\n'.join(steps)+'\n')
head=['(in-package :clyc)',';; The same steps as qualspace-server.subl, both made from qualspace-steps.txt. Compare the (:TAG ...) lines.',
 '(setf *inference-debug?* nil *print-circle* nil *print-pretty* nil *read-default-float-format* (quote double-float))',
 "(defmacro pr (form) `(handler-case (print ,form) (error (e) (print (list :error ',(second form) (remove #\\Newline (princ-to-string e)))))))",
 ' '.join('(defvar *%s* nil)'%v for v,n in names)]
open(os.path.join(T,'qualspace-clyc.lisp'),'w').write('\n'.join(head+[s.replace('(print (list :','(pr (list :') for s in steps])+'\n')
open(os.path.join(T,'qualspace-world.py'),'w').write('# written by gen/mkqualspace.py %d: the facts of each group (predicate, first region, second region)\nN=%d\nK=%d\nASK=%r\nSETS=%r\nGROUPS=%r\n'%(seed,N,K,ASK,{k:sorted(v) for k,v in SETS.items()},[f for rg,f in groups]))
print(len(steps),'steps;',sum(len(f) for rg,f in groups),'facts')

#!/usr/bin/env python3
# mkqualcompass.py [SEED]: writes qualcompass-steps.txt, qualcompass-clyc.lisp,
# qualcompass-server.subl and qualcompass-world.py into tools/tests. Twelve
# groups of four places; each group has a hidden placing of its places as
# points of a grid of four by four and a few facts that are true of it,
# stated with Cyc's compass predicates read on two axes (north of: due
# north; northeast of: farther north and farther east). Every direction
# between every two places of a group is then asked for, and for its
# negation. With Clyc's extensions off the answers are compared with the
# server's (steps-test.sh qualcompass); with the group :qualitative on they
# are checked by qualcompass-check.py (qualcompassext-test.sh).
import os, random, sys
seed=int(sys.argv[1]) if len(sys.argv)>1 else 6
rnd=random.Random(seed)
T=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..')
def rel(a,b):
    dx=a[0]-b[0]; dy=a[1]-b[1]
    if dx==0 and dy==0: return 'eq'
    if dx==0: return 'n' if dy>0 else 's'
    if dy==0: return 'e' if dx>0 else 'w'
    return ('n' if dy>0 else 's')+('e' if dx>0 else 'w')
SETS={'northOf':{'n'},'southOf':{'s'},'eastOf':{'e'},'westOf':{'w'},'northeastOf':{'ne'},'northwestOf':{'nw'},'southeastOf':{'se'},'southwestOf':{'sw'},'fartherNorthThan':{'n','ne','nw'}}
ASK=list(SETS)
G=12; N=4
names=[('m','ClycQcM')]+[('g%dp%d'%(g,i),'ClycQcG%dP%d'%(g,i)) for g in range(G) for i in range(N)]
groups=[]
for g in range(G):
    while True:
        pts=[(rnd.randrange(4),rnd.randrange(4)) for i in range(N)]
        if len(set(pts))==N: break
    facts=[]; want=rnd.choice([3,3,4,4]); tries=0
    while len(facts)<want and tries<300:
        tries+=1
        a,b=rnd.sample(range(N),2)
        true=[p for p in SETS if rel(pts[a],pts[b]) in SETS[p]]
        if not true: continue
        p=rnd.choice(true)
        if not any(f[1:]==(a,b) or f[1:]==(b,a) for f in facts): facts.append((p,a,b))
    groups.append((pts,facts))
steps=[]
for v,n in names: steps.append('(csetq *%s* (cyc-create-new-ephemeral "%s"))'%(v,n))
setup=['(cyc-assert (list #$isa *m* #$Microtheory) #$UniversalVocabularyMt)','(cyc-assert (list #$genlMt *m* #$BaseKB) #$UniversalVocabularyMt)']
setup+=['(cyc-assert (list #$isa *%s* #$GeographicalRegion) *m*)'%v for v,n in names[1:]]
steps.append('(print (list :setup %s))'%' '.join(setup))
for g,(pts,facts) in enumerate(groups):
    steps.append('(print (list :facts%02d %s))'%(g,' '.join('(cyc-assert (list #$%s *g%dp%d* *g%dp%d*) *m*)'%(p,g,a,g,b) for p,a,b in facts)))
def q(sent): return '(fif (new-cyc-query %s *m* (quote (:max-transformation-depth 0 :max-time 20))) 1 0)'%sent
for g in range(G):
    for a in range(N):
        for b in range(N):
            if a==b: continue
            parts=[]
            for p in ASK:
                s='(list #$%s *g%dp%d* *g%dp%d*)'%(p,g,a,g,b)
                parts.append(q(s)); parts.append(q('(list #$not %s)'%s))
            steps.append('(print (list :g%02dp%d%d (list %s)))'%(g,a,b,' '.join(parts)))
steps.append('(print (list :kill %s))'%' '.join('(cyc-kill *%s*)'%v for v,n in names))
open(os.path.join(T,'qualcompass-steps.txt'),'w').write('\n'.join(steps)+'\n')
open(os.path.join(T,'qualcompass-server.subl'),'w').write('\n'.join(steps)+'\n')
head=['(in-package :clyc)',';; The same steps as qualcompass-server.subl, both made from qualcompass-steps.txt. Compare the (:TAG ...) lines.',
 '(setf *inference-debug?* nil *print-circle* nil *print-pretty* nil *read-default-float-format* (quote double-float))',
 "(defmacro pr (form) `(handler-case (print ,form) (error (e) (print (list :error ',(second form) (remove #\\Newline (princ-to-string e)))))))",
 ' '.join('(defvar *%s* nil)'%v for v,n in names)]
open(os.path.join(T,'qualcompass-clyc.lisp'),'w').write('\n'.join(head+[s.replace('(print (list :','(pr (list :') for s in steps])+'\n')
open(os.path.join(T,'qualcompass-world.py'),'w').write('# written by gen/mkqualcompass.py %d: the facts of each group (predicate, first place, second place)\nN=%d\nASK=%r\nSETS=%r\nGROUPS=%r\n'%(seed,N,ASK,{k:sorted(v) for k,v in SETS.items()},[f for pts,f in groups]))
print(len(steps),'steps;',sum(len(f) for pts,f in groups),'facts')

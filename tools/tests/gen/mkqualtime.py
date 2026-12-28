#!/usr/bin/env python3
# mkqualtime.py [SEED]: writes qualtime-steps.txt, qualtime-clyc.lisp,
# qualtime-server.subl and qualtime-world.py into tools/tests. Twelve groups
# of four events; each group has a hidden placing of its events in time and
# a few facts that are true of it, stated with Cyc's time predicates. Every
# relation between every two events of a group is then asked for, and for its
# negation. With Clyc's extensions off the answers are compared with the
# server's (steps-test.sh qualtime); with the group :qualitative on they are
# checked by qualtime-check.py, which tries every placing of the four events
# that the facts allow (qualtimeext-test.sh).
import os, random, sys
seed=int(sys.argv[1]) if len(sys.argv)>1 else 3
rnd=random.Random(seed)
T=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..')
R={'startsAfterEndingOf':lambda s1,e1,s2,e2: s1>=e2,'startsAfterStartingOf':lambda s1,e1,s2,e2: s1>s2,'endsAfterEndingOf':lambda s1,e1,s2,e2:e1>e2,'endsAfterStartingOf':lambda s1,e1,s2,e2:e1>s2,
'temporallySubsumes':lambda s1,e1,s2,e2: s1<=s2 and e2<=e1,'temporallyIntersects':lambda s1,e1,s2,e2: s1<e2 and s2<e1,'temporallyDisjoint':lambda s1,e1,s2,e2: not (s1<e2 and s2<e1),'cotemporal':lambda s1,e1,s2,e2: s1==s2 and e1==e2,
'contiguousAfter':lambda s1,e1,s2,e2: s1==e2,'startsDuring':lambda s1,e1,s2,e2: s2<s1<e2,'endsDuring':lambda s1,e1,s2,e2: s2<e1<e2,'temporalBoundsContain':lambda s1,e1,s2,e2: s1<s2 and e2<e1,'temporallyCoterminal':lambda s1,e1,s2,e2:e1==e2,'temporallyCooriginating':lambda s1,e1,s2,e2:s1==s2,'overlapsStart':lambda s1,e1,s2,e2: s1<s2 and s2<e1 and e1<e2,
'temporallyFinishedBy':lambda s1,e1,s2,e2: e1==e2 and s1<s2,'temporallyStartedBy':lambda s1,e1,s2,e2: s1==s2 and e2<e1}
rels=list(R)
G=12; N=4
names=[('m','ClycQtM')]+[('g%de%d'%(g,i),'ClycQtG%dE%d'%(g,i)) for g in range(G) for i in range(N)]
groups=[]
for g in range(G):
    while True:
        iv=[]
        for i in range(N):
            s=rnd.randrange(0,7); e=rnd.randrange(s+1,8); iv.append((s,e))
        if len(set(iv))>=N-1: break
    facts=[]
    want=rnd.choice([3,3,4,4,5])
    tries=0
    while len(facts)<want and tries<200:
        tries+=1
        a,b=rnd.sample(range(N),2)
        true=[r for r in rels if R[r](*iv[a],*iv[b])]
        # the informative ones more often than "intersects" and the like
        r=rnd.choice(true)
        if (r,a,b) not in facts and not any(f[1:]==(a,b) for f in facts): facts.append((r,a,b))
    groups.append((iv,facts))
steps=[]
for v,n in names: steps.append('(csetq *%s* (cyc-create-new-ephemeral "%s"))'%(v,n))
setup=['(cyc-assert (list #$isa *m* #$Microtheory) #$UniversalVocabularyMt)','(cyc-assert (list #$genlMt *m* #$BaseKB) #$UniversalVocabularyMt)']
setup+=['(cyc-assert (list #$isa *%s* #$Event) *m*)'%v for v,n in names[1:]]
steps.append('(print (list :setup %s))'%' '.join(setup))
for g,(iv,facts) in enumerate(groups):
    steps.append('(print (list :facts%02d %s))'%(g,' '.join('(cyc-assert (list #$%s *g%de%d* *g%de%d*) *m*)'%(r,g,a,g,b) for r,a,b in facts)))
def q(sent): return '(fif (new-cyc-query %s *m* (quote (:max-transformation-depth 0 :max-time 20))) 1 0)'%sent
for g in range(G):
    for a in range(N):
        for b in range(N):
            if a==b: continue
            parts=[]
            for r in rels:
                s='(list #$%s *g%de%d* *g%de%d*)'%(r,g,a,g,b)
                parts.append(q(s)); parts.append(q('(list #$not %s)'%s))
            steps.append('(print (list :g%02dp%d%d (list %s)))'%(g,a,b,' '.join(parts)))
steps.append('(print (list :kill %s))'%' '.join('(cyc-kill *%s*)'%v for v,n in names))
open(os.path.join(T,'qualtime-steps.txt'),'w').write('\n'.join(steps)+'\n')
open(os.path.join(T,'qualtime-server.subl'),'w').write('\n'.join(steps)+'\n')
head=['(in-package :clyc)',';; The same steps as qualtime-server.subl, both made from qualtime-steps.txt. Compare the (:TAG ...) lines.',
 '(setf *inference-debug?* nil *print-circle* nil *print-pretty* nil *read-default-float-format* (quote double-float))',
 "(defmacro pr (form) `(handler-case (print ,form) (error (e) (print (list :error ',(second form) (remove #\\Newline (princ-to-string e)))))))",
 ' '.join('(defvar *%s* nil)'%v for v,n in names)]
open(os.path.join(T,'qualtime-clyc.lisp'),'w').write('\n'.join(head+[s.replace('(print (list :','(pr (list :') for s in steps])+'\n')
open(os.path.join(T,'qualtime-world.py'),'w').write('# written by gen/mkqualtime.py %d: the facts of each group (relation, first event, second event)\nN=%d\nRELS=%r\nGROUPS=%r\n'%(seed,N,rels,[f for iv,f in groups]))
print(len(steps),'steps;',sum(len(f) for iv,f in groups),'facts')

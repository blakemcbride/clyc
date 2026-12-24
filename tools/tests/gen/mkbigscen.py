import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='bigscen'
terms=[(n,'ClycBs'+n.capitalize()) for n in 'nod red blu m'.split()]+[('n%d'%k,'ClycBsN%d'%k) for k in range(60)]+[(n,'clycBs'+n.capitalize()) for n in 'edge reach twohop val'.split()]
def tok(s): return re.findall(r'\(|\)|"[^"]*"|[^\s()]+',s)
def parse(ts):
    t=ts.pop(0)
    if t=='(':
        l=[]
        while ts[0]!=')': l.append(parse(ts))
        ts.pop(0); return l
    return t
def emit(x):
    if isinstance(x,list): return '(list '+' '.join(emit(y) for y in x)+')'
    if x.startswith('?') or x.startswith(':'): return '(quote %s)'%x if x.startswith('?') else x
    if x.startswith('#$') or x.startswith('"') or re.match(r'^-?\d',x): return x
    return '*%s*'%x
def S(s): return emit(parse(tok(s)))
def A(s,mt='m',props=''): return '(cyc-assert %s %s%s)'%(S(s),emit(mt), ' (quote %s)'%props if props else '')
def U(s,mt='m'): return '(cyc-unassert %s %s)'%(S(s),emit(mt))
def Q(s,mt='m',props=''): return '(length (new-cyc-query %s %s%s))'%(S(s),(S(mt) if mt.startswith('(') else emit(mt)),' (quote %s)'%props if props else '')
steps=[]
def step(tag,*forms): steps.append('(pr (list :%s %s))'%(tag,' '.join(forms)))
UV='#$UniversalVocabularyMt'
D1='(:max-transformation-depth 1)'
FW='(:direction :forward)'
def N(pred,mt='m'): return Q('(%s ?X ?Y)'%pred,mt)


import random
random.seed(7)
NN=60
nodes=['n%d'%k for k in range(NN)]
setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV)]+[A('(#$isa %s #$Collection)'%c,UV) for c in 'nod red blu'.split()]+[A('(#$genls red nod)',UV),A('(#$genls blu nod)',UV),A('(#$disjointWith red blu)',UV)]
for b_ in 'edge reach twohop'.split(): setup+=[A('(#$isa %s #$BinaryPredicate)'%b_,UV),A('(#$arg1Isa %s nod)'%b_,UV),A('(#$arg2Isa %s nod)'%b_,UV)]
setup+=[A('(#$isa val #$BinaryPredicate)',UV),A('(#$arg1Isa val nod)',UV),A('(#$arg2Isa val #$Integer)',UV)]
step('setup',*setup)
facts=[]
for k,n in enumerate(nodes): facts.append(A('(#$isa %s %s)'%(n,'red' if k%3==0 else 'blu')))
step('nodes',*facts)
edges=set()
for k in range(NN-1):
    if k%10!=9: edges.add((k,k+1))
while len(edges)<110:
    a=random.randrange(NN); b=random.randrange(NN)
    if a<b: edges.add((a,b))
E_=sorted(edges)
step('edges1',*[A('(edge n%d n%d)'%e) for e in E_[:55]])
step('edges2',*[A('(edge n%d n%d)'%e) for e in E_[55:]])
step('vals',*[A('(val n%d %d)'%(k,(k*37)%23)) for k in range(NN)])
rules=[A('(#$implies (edge ?X ?Y) (reach ?X ?Y))'),A('(#$implies (#$and (edge ?X ?Y) (reach ?Y ?Z)) (reach ?X ?Z))'),A('(#$implies (#$and (edge ?X ?Y) (edge ?Y ?Z)) (twohop ?X ?Z))')]
step('rules',*rules)
D2='(:max-transformation-depth 2)'
def N(q,ds=(D1,),mt='m'): return [Q(q,mt)]+[Q(q,mt,d) for d in ds]
step('joins',*N('(edge ?X ?Y)',()),*N('(#$and (edge ?X ?Y) (edge ?Y ?Z))',()),*N('(#$and (edge ?X ?Y) (edge ?Y ?Z) (edge ?X ?Z))',()),*N('(#$and (edge ?X ?Y) (edge ?Y ?Z) (edge ?Z ?W))',()),*N('(#$and (edge n0 ?Y) (edge ?Y ?Z) (edge ?Z ?W))',()),*N('(#$and (edge ?X ?Y) (#$isa ?X red) (#$isa ?Y red))',()),*N('(#$and (edge ?X ?Y) (val ?X ?A) (val ?Y ?B) (#$greaterThan ?A ?B))',()),*N('(#$and (edge ?X ?Y) (val ?X ?A) (val ?Y ?A))',()),*N('(#$and (#$isa ?X red) (#$unknownSentence (#$thereExists ?Y (edge ?X ?Y))))',()),*N('(#$and (edge ?X ?Y) (edge ?X ?Z) (#$different ?Y ?Z) (edge ?Y ?Z))',()))
step('rulesq',*N('(twohop n0 ?X)'),*N('(twohop ?X n59)'),*N('(twohop ?X ?Y)'),*N('(reach n0 ?X)',(D1,D2)),*N('(reach ?X n59)',(D1,D2)),*N('(reach n50 ?X)',(D1,)),*N('(reach n0 n59)',(D1,)),*N('(reach n59 n0)',(D1,)),*N('(#$and (reach ?X n59) (#$isa ?X red))',(D1,)),*N('(#$and (reach n50 ?X) (val ?X ?V) (#$greaterThan ?V 15))',(D1,)),*N('(#$and (twohop ?X ?Y) (#$isa ?X red) (#$isa ?Y red))'))
step('limits',Q('(edge ?X ?Y)','m','(:max-number 5)'),Q('(reach ?X n59)','m','(:max-transformation-depth 1 :max-number 3)'),Q('(#$and (edge ?X ?Y) (edge ?Y ?Z))','m','(:productivity-limit 100)'),Q('(#$and (edge ?X ?Y) (edge ?Y ?Z))','m','(:max-problem-count 20)'),Q('(reach ?X ?Y)','m','(:max-transformation-depth 1 :max-time 60)'),Q('(#$and (#$isa ?X nod) (val ?X ?V) (#$lessThan ?V 3))','m'),Q('(#$isa ?X nod)','m'),Q('(#$and (#$isa ?X red) (#$isa ?X blu))','m'))
step('kill',*['(cyc-kill *%s*)'%v_ for v_,_ in terms])
creates=['(csetq *%s* (cyc-create-new-ephemeral "%s"))'%t for t in terms]
body=creates+steps
open(T+name+'-steps.txt','w').write('\n'.join(body)+'\n')
hdr=['(in-package :clyc)',';; The same steps as %s-server.subl, both made from %s-steps.txt. Compare the (:TAG ...) lines.'%(name,name),
'(setf *inference-debug?* nil *print-circle* nil *print-pretty* nil)',
"(defmacro pr (form) `(handler-case (print ,form) (error (e) (print (list :error ',(second form) (remove #\\Newline (princ-to-string e)))))))",
' '.join('(defvar *%s* nil)'%v for v,_ in terms)]
open(T+name+'-clyc.lisp','w').write('\n'.join(hdr+body)+'\n')
open(T+name+'-server.subl','w').write('\n'.join(l.replace('(pr ','(print ',1) if l.startswith('(pr ') else l for l in body)+'\n(halt-cyc-image)\n')

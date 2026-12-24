import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='orgscen'

terms=[(n,'ClycOr'+n.capitalize()) for n in 'm m2 emp mgr eng dept proj d1 d2 d3 d4 p1 p2 p3 headof'.split()+['e%d'%k for k in range(1,10)]]+[(n,'clycOr'+n.capitalize()) for n in 'worksin subdept reports bossof above salary assigned colleague earnsmore lead headed teammate busy idle anomaly'.split()]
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


D2='(:max-transformation-depth 2)'
D3='(:max-transformation-depth 3)'
def N(q,ds=(D1,D2),mt='m'): return [Q(q,mt)]+[Q(q,mt,d) for d in ds]
setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa m2 #$Microtheory)',UV),A('(#$genlMt m2 m)',UV)]
setup+=[A('(#$isa %s #$Collection)'%c,UV) for c in 'emp mgr eng dept proj'.split()]+[A('(#$genls mgr emp)',UV),A('(#$genls eng emp)',UV),A('(#$disjointWith emp dept)',UV),A('(#$disjointWith emp proj)',UV),A('(#$disjointWith dept proj)',UV)]
def bp(p,a,b,extra=()):
    l=[A('(#$isa %s #$BinaryPredicate)'%p,UV),A('(#$arg1Isa %s %s)'%(p,a),UV),A('(#$arg2Isa %s %s)'%(p,b),UV)]
    return l+[A('(#$isa %s %s)'%(p,e),UV) for e in extra]
setup+=bp('worksin','emp','dept')+bp('subdept','dept','dept',('#$TransitiveBinaryPredicate',))+bp('reports','emp','emp',('#$AsymmetricBinaryPredicate',))+bp('bossof','emp','emp')+bp('above','emp','emp')
setup+=bp('salary','emp','#$Integer')+bp('assigned','emp','proj')+bp('colleague','emp','emp',('#$SymmetricBinaryPredicate',))+bp('earnsmore','emp','emp')+bp('lead','proj','emp')+bp('headed','dept','#$Thing')+bp('teammate','emp','emp')
for u_ in 'busy idle anomaly'.split(): setup+=[A('(#$isa %s #$UnaryPredicate)'%u_,UV),A('(#$arg1Isa %s emp)'%u_,UV)]
setup+=[A('(#$transitiveViaArg worksin subdept 2)',UV),A('(#$genlInverse bossof reports)',UV),A('(#$arg2Format lead #$SingleEntry)',UV),A('(#$arg2Format salary #$SingleEntry)',UV)]
setup+=[A('(#$isa headof #$UnaryFunction)',UV),A('(#$isa headof #$ReifiableFunction)',UV),A('(#$arg1Isa headof dept)',UV),A('(#$resultIsa headof mgr)',UV)]
step('setup',*setup)
# d1 company; d2,d3 under d1; d4 under d2
facts=[A('(#$isa d%d dept)'%k) for k in (1,2,3,4)]+[A('(subdept d2 d1)'),A('(subdept d3 d1)'),A('(subdept d4 d2)')]
facts+=[A('(#$isa e%d emp)'%k) for k in range(1,9)]+[A('(#$isa e%d eng)'%k) for k in (4,5,6)]+[A('(#$isa p%d proj)'%k) for k in (1,2,3)]
W={1:'d1',2:'d2',3:'d3',4:'d4',5:'d4',6:'d2',7:'d3',8:'d3'}
R={2:1,3:1,4:2,5:4,6:2,7:3,8:7}
SAL={1:900,2:500,3:450,4:300,5:320,6:280,7:200,8:210}
facts+=[A('(worksin e%d %s)'%(k,d)) for k,d in W.items()]+[A('(reports e%d e%d)'%(a,b)) for a,b in R.items()]+[A('(salary e%d %d)'%(k,s)) for k,s in SAL.items()]
facts+=[A('(assigned e%d p%d)'%(a,b)) for a,b in ((4,1),(5,1),(5,2),(6,2),(6,3),(6,1),(7,3),(2,1))]+[A('(lead p1 e2)'),A('(lead p2 e5)'),A('(lead p3 e7)')]
step('facts',*facts)
rules=[A('(#$implies (reports ?X ?Y) (above ?Y ?X))'),A('(#$implies (#$and (reports ?X ?Y) (above ?Z ?Y)) (above ?Z ?X))'),
 A('(#$implies (#$and (worksin ?X ?D) (worksin ?Y ?D) (#$different ?X ?Y)) (colleague ?X ?Y))'),
 A('(#$implies (#$and (salary ?X ?A) (salary ?Y ?B) (#$greaterThan ?A ?B)) (earnsmore ?X ?Y))'),
 A('(#$implies (#$and (assigned ?X ?P) (assigned ?X ?Q) (#$different ?P ?Q)) (busy ?X))'),
 A('(#$implies (#$and (#$isa ?X emp) (#$unknownSentence (#$thereExists ?P (assigned ?X ?P)))) (idle ?X))'),
 A('(#$implies (#$and (reports ?X ?Y) (earnsmore ?X ?Y)) (anomaly ?X))'),
 A('(#$implies (reports ?X ?Y) (#$isa ?Y mgr))','m',FW),
 A('(#$implies (#$and (assigned ?X ?P) (lead ?P ?L) (#$different ?X ?L)) (teammate ?X ?L))','m',FW),
 A('(#$implies (#$isa ?D dept) (headed ?D (headof ?D)))','m',FW)]
step('rules',*rules)
step('base',*N('(worksin ?X d1)',()),*N('(worksin ?X d2)',()),*N('(worksin e5 ?D)',()),*N('(worksin ?X ?D)',()),*N('(subdept ?X d1)',()),*N('(bossof e1 ?X)',()),*N('(bossof ?X ?Y)',()),*N('(#$isa ?X mgr)',()),*N('(teammate ?X ?Y)',()),*N('(headed ?D ?H)',()),*N('(#$isa (headof d1) ?C)',()),*N('(#$and (#$isa ?X eng) (worksin ?X d2))',()),*N('(#$and (worksin ?X ?D) (subdept ?D d1) (#$isa ?X eng))',()),*N('(#$not (reports e1 e2))',()),*N('(#$not (worksin e1 p1))',()))
step('above',*N('(above e1 ?X)',(D1,D2,D3)),*N('(above ?X e5)',(D1,D2,D3)),*N('(above ?X ?Y)',(D1,D2,D3)),*N('(above e1 e5)',(D1,D2,D3)),*N('(above e2 e8)',(D1,D2,D3)),*N('(#$and (above e2 ?X) (#$isa ?X eng))',(D1,D2,D3)),*N('(#$and (above ?B ?X) (worksin ?X d4))',(D1,D2)))
step('derived',*N('(colleague e4 ?X)'),*N('(colleague ?X ?Y)',(D1,)),*N('(colleague e1 e5)'),*N('(earnsmore ?X e2)'),*N('(earnsmore e5 ?X)',(D1,)),*N('(busy ?X)'),*N('(idle ?X)'),*N('(anomaly ?X)'),*N('(#$and (busy ?X) (#$isa ?X eng))'),*N('(#$and (idle ?X) (#$isa ?X mgr))'),*N('(#$and (busy ?X) (teammate ?X ?L))',(D1,)))
step('joins',*N('(#$and (assigned ?X ?P) (lead ?P ?L) (reports ?X ?L))',()),*N('(#$and (assigned ?X ?P) (lead ?P ?L) (above ?L ?X))',(D1,D2)),*N('(#$and (salary ?X ?S) (#$greaterThan ?S 400))',()),*N('(#$and (salary ?X ?S) (reports ?X ?B) (salary ?B ?T) (#$evaluate ?G (#$DifferenceFn ?T ?S)) (#$greaterThan ?G 150))',()),*N('(#$and (worksin ?X ?D) (#$unknownSentence (#$thereExists ?Y (reports ?Y ?X))))',()),*N('(#$and (#$isa ?P proj) (#$unknownSentence (#$thereExists ?X (#$and (assigned ?X ?P) (#$isa ?X mgr)))))',()),*N('(#$thereExists ?X (#$and (assigned ?X p1) (assigned ?X p2) (assigned ?X p3)))',()),*N('(#$and (assigned ?X p1) (assigned ?X p2))',()),*N('(#$or (lead ?P e5) (lead ?P e7))',()),*N('(#$and (reports ?X ?Y) (reports ?Y ?Z))',()),*N('(#$and (colleague ?X ?Y) (reports ?X ?Y))',(D1,)))
step('limits',Q('(above ?X ?Y)','m','(:max-transformation-depth 2 :max-number 5)'),Q('(colleague ?X ?Y)','m','(:max-transformation-depth 1 :max-number 3)'),Q('(earnsmore ?X ?Y)','m','(:max-transformation-depth 1)'),Q('(earnsmore ?X ?Y)','m2','(:max-transformation-depth 1)'),Q('(earnsmore ?X ?Y)','#$BaseKB','(:max-transformation-depth 1)'),Q('(#$ist m (busy ?X))','#$BaseKB','(:max-transformation-depth 1)'),Q('(#$ist ?M (reports e2 e1))','#$EverythingPSC'))
step('badfacts',A('(lead p1 e3)'),A('(salary e1 950)'),A('(reports e1 e2)'),A('(worksin e1 p1)'),A('(worksin d1 d2)'),A('(assigned e1 d1)'),A('(colleague e1 e1)'),*N('(lead p1 ?X)',()),*N('(salary e1 ?X)',()),*N('(reports e1 ?X)',()))
step('reorg',U('(worksin e5 d4)'),A('(worksin e5 d3)'),*N('(worksin e5 ?D)',()),*N('(worksin ?X d2)',()),*N('(colleague e5 ?X)',(D1,)),U('(subdept d4 d2)'),*N('(worksin e4 ?D)',()),*N('(subdept ?X d1)',()),A('(subdept d4 d3)'),*N('(worksin ?X d3)',()),U('(reports e5 e4)'),A('(reports e5 e7)'),*N('(#$isa ?X mgr)',()),*N('(above ?X e5)',(D1,D2,D3)),*N('(anomaly ?X)'),U('(lead p2 e5)'),A('(lead p2 e6)'),*N('(teammate ?X ?Y)',()),*N('(lead p2 ?X)',()))
step('local',A('(salary e8 190)','m2'),A('(assigned e1 p3)','m2'),A('(#$isa e9 emp)','m2'),A('(reports e9 e8)','m2'),*N('(idle ?X)',(D1,),'m2'),*N('(idle ?X)',(D1,)),*N('(#$isa ?X mgr)',(),'m2'),*N('(#$isa ?X mgr)',()),*N('(above ?X e9)',(D1,D2,D3),'m2'),*N('(salary e8 ?S)',(),'m2'),*N('(earnsmore e7 ?X)',(D1,),'m2'))
step('killed','(cyc-kill *e7*)','(csetq *e7* (cyc-create-new-ephemeral "ClycOrE7"))',*N('(#$isa ?X mgr)',()),*N('(teammate ?X ?Y)',()),*N('(lead p3 ?X)',()),*N('(above ?X e8)',(D1,D2)),*N('(worksin ?X d3)',()),'(cyc-kill *d3*)','(csetq *d3* (cyc-create-new-ephemeral "ClycOrD3"))',*N('(worksin ?X d1)',()),*N('(headed ?D ?H)',()),*N('(subdept ?X d1)',()),*N('(colleague ?X ?Y)',(D1,)))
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

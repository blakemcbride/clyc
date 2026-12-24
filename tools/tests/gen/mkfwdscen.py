import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='fwdscen'
terms=[(n,'ClycFw'+n.capitalize()) for n in 'm m2 task person bug feature team urgent b1 b2 f1 f2 t1 ann bob cy dee g1 g2'.split()]+[(n,'clycFw'+n.capitalize()) for n in 'assigned blocks waits member works prio score helps reviewer load done ready stuck hot idle lead'.split()]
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


def N0(q,mt='m'): return [Q(q,mt)]
def NS(*qs,mt='m'): return [Q(q,mt) for q in qs]
setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa m2 #$Microtheory)',UV),A('(#$genlMt m2 m)',UV)]
setup+=[A('(#$isa %s #$Collection)'%c,UV) for c in 'task person bug feature team urgent'.split()]+[A('(#$genls bug task)',UV),A('(#$genls feature task)',UV),A('(#$genls urgent task)',UV),A('(#$disjointWith bug feature)',UV),A('(#$disjointWith task person)',UV)]
def bp(p,a,b,extra=()):
    l=[A('(#$isa %s #$BinaryPredicate)'%p,UV),A('(#$arg1Isa %s %s)'%(p,a),UV),A('(#$arg2Isa %s %s)'%(p,b),UV)]
    return l+[A('(#$isa %s %s)'%(p,e),UV) for e in extra]
setup+=bp('assigned','task','person')+bp('blocks','task','task')+bp('waits','task','task',('#$TransitiveBinaryPredicate',))+bp('member','person','team')+bp('works','team','task')+bp('prio','task','#$Integer')+bp('score','task','#$Integer')+bp('helps','person','person',('#$SymmetricBinaryPredicate',))+bp('reviewer','task','person')+bp('load','task','person')
for u_,c in (('done','task'),('ready','task'),('stuck','task'),('hot','task'),('idle','person'),('lead','person')): setup+=[A('(#$isa %s #$UnaryPredicate)'%u_,UV),A('(#$arg1Isa %s %s)'%(u_,c),UV)]
setup+=[A('(#$genlPreds assigned load)',UV),A('(#$genlInverse blocks waits)',UV)]
step('setup',*setup)
F=FW
rules=[A('(#$implies (#$and (assigned ?T ?P) (member ?P ?G)) (works ?G ?T))','m',F),
 A('(#$implies (#$and (blocks ?A ?B) (#$unknownSentence (done ?A))) (stuck ?B))','m',F),
 A('(#$implies (#$and (prio ?T ?N) (#$greaterThan ?N 7)) (#$isa ?T urgent))','m',F),
 A('(#$implies (#$and (prio ?T ?N) (#$evaluate ?S (#$TimesFn ?N 10))) (score ?T ?S))','m',F),
 A('(#$implies (#$and (#$isa ?T urgent) (#$isa ?T bug)) (hot ?T))','m',F),
 A('(#$implies (#$and (hot ?T) (assigned ?T ?P)) (lead ?P))','m',F),
 A('(#$implies (#$and (assigned ?T ?P) (assigned ?T ?Q) (#$different ?P ?Q)) (helps ?P ?Q))','m',F),
 A('(#$implies (#$isa ?T bug) (#$thereExists ?R (reviewer ?T ?R)))','m',F),
 A('(#$implies (#$and (lead ?P) (member ?P ?G) (member ?Q ?G) (#$different ?P ?Q)) (helps ?Q ?P))','m2',F),
 A('(#$implies (done ?T) (ready ?T))','m'),
 A('(#$implies (#$and (#$isa ?T task) (#$unknownSentence (stuck ?T))) (ready ?T))','m')]
step('rules',*rules)
facts=[A('(#$isa b1 bug)'),A('(#$isa b2 bug)'),A('(#$isa f1 feature)'),A('(#$isa f2 feature)'),A('(#$isa t1 task)'),
 A('(#$isa ann person)'),A('(#$isa bob person)'),A('(#$isa cy person)'),A('(#$isa dee person)'),A('(#$isa g1 team)'),A('(#$isa g2 team)'),
 A('(member ann g1)'),A('(member bob g1)'),A('(member cy g2)'),A('(member dee g2)'),
 A('(assigned b1 ann)'),A('(assigned b1 cy)'),A('(assigned f1 bob)'),A('(assigned b2 dee)'),
 A('(blocks b1 f1)'),A('(blocks f1 f2)'),A('(blocks b2 t1)'),A('(done b2)'),
 A('(prio b1 9)'),A('(prio b2 3)'),A('(prio f1 8)'),A('(prio f2 1)')]
step('facts',*facts)
ALL=['(works ?G ?T)','(stuck ?T)','(#$isa ?T urgent)','(score ?T ?S)','(hot ?T)','(lead ?P)','(helps ?P ?Q)','(reviewer ?T ?R)','(load ?T ?P)','(waits ?A ?B)','(ready ?T)']
step('first',*NS(*ALL),*NS(*ALL,mt='m2'))
step('rev',*NS('(reviewer b1 ?R)','(reviewer b2 ?R)','(reviewer f1 ?R)','(#$and (reviewer b1 ?R) (#$isa ?R person))','(#$thereExists ?R (reviewer b1 ?R))','(#$isa b1 ?C)','(#$isa f1 ?C)','(#$isa ?T task)','(waits f2 ?X)','(waits ?X b1)','(load ?T ann)','(stuck t1)','(ready ?T)'),Q('(ready ?T)','m',D1),Q('(#$and (stuck ?T) (works ?G ?T))'),Q('(#$and (helps ?P ?Q) (member ?P ?G) (member ?Q ?G))'),Q('(#$and (helps ?P ?Q) (member ?P ?G) (member ?Q ?G))','m2'))
step('retract',U('(assigned b1 cy)'),*NS('(works ?G ?T)','(helps ?P ?Q)','(lead ?P)'),*NS('(helps ?P ?Q)',mt='m2'),U('(prio b1 9)'),*NS('(#$isa ?T urgent)','(hot ?T)','(lead ?P)','(score ?T ?S)','(#$isa b1 ?C)'),*NS('(helps ?P ?Q)',mt='m2'),A('(prio b1 8)'),*NS('(hot ?T)','(lead ?P)','(score b1 ?S)'),*NS('(helps ?P ?Q)',mt='m2'),A('(done b1)'),*NS('(stuck ?T)'),U('(done b2)'),*NS('(stuck ?T)'),U('(done b1)'),*NS('(stuck ?T)'),Q('(ready ?T)','m',D1))
step('struct',U('(#$genls bug task)',UV),*NS('(hot ?T)','(#$isa ?T urgent)','(reviewer ?T ?R)','(lead ?P)'),A('(#$genls bug task)',UV),*NS('(hot ?T)','(lead ?P)'),U('(#$genlPreds assigned load)',UV),*NS('(load ?T ?P)'),A('(#$genlPreds assigned load)',UV),*NS('(load ?T ?P)'),U('(#$isa b1 bug)'),*NS('(hot ?T)','(reviewer ?T ?R)','(lead ?P)','(#$isa b1 ?C)','(score b1 ?S)'),A('(#$isa b1 bug)'),*NS('(hot ?T)','(reviewer ?T ?R)','(lead ?P)'),U('(#$genlMt m2 m)',UV),*NS('(helps ?P ?Q)','(lead ?P)',mt='m2'),A('(#$genlMt m2 m)',UV),*NS('(helps ?P ?Q)','(lead ?P)',mt='m2'))
step('rulechg',U('(#$implies (#$and (prio ?T ?N) (#$greaterThan ?N 7)) (#$isa ?T urgent))'),*NS('(#$isa ?T urgent)','(hot ?T)','(lead ?P)'),*NS('(helps ?P ?Q)',mt='m2'),A('(#$implies (#$and (prio ?T ?N) (#$greaterThan ?N 2)) (#$isa ?T urgent))','m',F),*NS('(#$isa ?T urgent)','(hot ?T)','(lead ?P)'),*NS('(helps ?P ?Q)',mt='m2'),U('(#$implies (#$and (prio ?T ?N) (#$evaluate ?S (#$TimesFn ?N 10))) (score ?T ?S))'),*NS('(score ?T ?S)'),A('(prio t1 5)'),*NS('(score ?T ?S)','(#$isa ?T urgent)'),A('(#$isa t1 bug)'),*NS('(hot ?T)','(reviewer ?T ?R)'),A('(assigned t1 bob)'),*NS('(lead ?P)','(works ?G ?T)'),*NS('(helps ?P ?Q)',mt='m2'))
step('direct',A('(hot f2)'),A('(lead cy)'),A('(assigned f2 cy)'),*NS('(lead ?P)','(hot ?T)'),U('(lead cy)'),*NS('(lead ?P)'),U('(hot f2)'),*NS('(lead ?P)','(hot ?T)'),A('(#$not (lead bob))'),*NS('(lead ?P)','(#$not (lead ?P))'),A('(#$not (hot b2))'),*NS('(hot ?T)','(lead ?P)'),A('(helps ann dee)'),*NS('(helps ?P ?Q)','(helps dee ?X)'),U('(helps ann dee)'),*NS('(helps ?P ?Q)'))
step('killed','(cyc-kill *bob*)','(csetq *bob* (cyc-create-new-ephemeral "ClycFwBob"))',*NS('(works ?G ?T)','(lead ?P)','(load ?T ?P)','(helps ?P ?Q)'),*NS('(helps ?P ?Q)',mt='m2'),'(cyc-kill *urgent*)','(csetq *urgent* (cyc-create-new-ephemeral "ClycFwUrgent"))',*NS('(hot ?T)','(lead ?P)','(#$isa b1 ?C)'),'(cyc-kill *b1*)','(csetq *b1* (cyc-create-new-ephemeral "ClycFwB1"))',*NS('(stuck ?T)','(reviewer ?T ?R)','(works ?G ?T)','(waits ?A ?B)','(score ?T ?S)'),'(cyc-kill *prio*)','(csetq *prio* (cyc-create-new-ephemeral "clycFwPrio"))',*NS('(score ?T ?S)','(hot ?T)','(#$isa ?T task)'))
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

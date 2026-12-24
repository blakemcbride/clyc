import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='accscen'

terms=[(n,'ClycAc'+n.capitalize()) for n in 'm m2 user staff admin guest doc secret public u1 u2 u3 u4 u5 u6 s1 s2 p1 p2 x1'.split()]+[(n,'clycAc'+n.capitalize()) for n in 'canread canwrite owns banned level needs delegate actsfor conflict locked active trusted orphan risky'.split()]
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
def N0(q,mt='m'): return [Q(q,mt)]
setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa m2 #$Microtheory)',UV),A('(#$genlMt m2 m)',UV)]
setup+=[A('(#$isa %s #$Collection)'%c,UV) for c in 'user staff admin guest doc secret public'.split()]+[A('(#$genls staff user)',UV),A('(#$genls admin staff)',UV),A('(#$genls guest user)',UV),A('(#$genls secret doc)',UV),A('(#$genls public doc)',UV),A('(#$disjointWith guest staff)',UV),A('(#$disjointWith secret public)',UV),A('(#$disjointWith user doc)',UV)]
def bp(p,a,b,extra=()):
    l=[A('(#$isa %s #$BinaryPredicate)'%p,UV),A('(#$arg1Isa %s %s)'%(p,a),UV),A('(#$arg2Isa %s %s)'%(p,b),UV)]
    return l+[A('(#$isa %s %s)'%(p,e),UV) for e in extra]
setup+=bp('canread','user','doc')+bp('canwrite','user','doc')+bp('owns','user','doc')+bp('banned','user','doc')+bp('level','user','#$Integer')+bp('needs','doc','#$Integer')+bp('delegate','user','user')+bp('actsfor','user','user',('#$TransitiveBinaryPredicate',))+bp('conflict','user','user',('#$SymmetricBinaryPredicate','#$IrreflexiveBinaryPredicate'))
for u_,c in (('locked','doc'),('active','user'),('trusted','user'),('orphan','doc'),('risky','user')): setup+=[A('(#$isa %s #$UnaryPredicate)'%u_,UV),A('(#$arg1Isa %s %s)'%(u_,c),UV)]
setup+=[A('(#$genlPreds owns canwrite)',UV),A('(#$genlPreds canwrite canread)',UV),A('(#$negationPreds banned canread)',UV),A('(#$completeExtentAsserted owns)',UV),A('(#$arg2Format level #$SingleEntry)',UV),A('(#$arg2Format needs #$SingleEntry)',UV)]
step('setup',*setup)
facts=[A('(#$isa u1 admin)'),A('(#$isa u2 staff)'),A('(#$isa u3 staff)'),A('(#$isa u4 guest)'),A('(#$isa u5 guest)'),A('(#$isa u6 user)'),
 A('(#$isa s1 secret)'),A('(#$isa s2 secret)'),A('(#$isa p1 public)'),A('(#$isa p2 public)'),A('(#$isa x1 doc)'),
 A('(owns u2 s1)'),A('(owns u3 p1)'),A('(owns u1 x1)'),A('(canwrite u3 s2)'),A('(canread u4 x1)'),A('(banned u5 p1)'),A('(banned u3 s1)'),A('(#$not (canread u6 p2))'),
 A('(level u1 9)'),A('(level u2 5)'),A('(level u3 5)'),A('(level u4 1)'),A('(level u5 1)'),A('(needs s1 5)'),A('(needs s2 7)'),A('(needs p1 0)'),A('(needs p2 0)'),A('(needs x1 3)'),
 A('(delegate u1 u2)'),A('(delegate u2 u4)'),A('(actsfor u2 u1)'),A('(actsfor u4 u2)'),A('(active u1)'),A('(active u2)'),A('(active u4)'),A('(locked s2)'),A('(conflict u2 u3)')]
step('facts',*facts)
R1='(#$implies (#$and (#$isa ?U user) (#$isa ?D public)) (canread ?U ?D))'
R2='(#$implies (#$and (level ?U ?L) (needs ?D ?N) (#$greaterThanOrEqualTo ?L ?N) (#$isa ?D secret)) (canread ?U ?D))'
rules=[A(R1),A('(#$exceptWhen (banned ?U ?D) %s)'%R1),A(R2),A('(#$exceptWhen (locked ?D) %s)'%R2),
 A('(#$implies (#$isa ?U admin) (canwrite ?U ?D))'),
 A('(#$implies (#$and (actsfor ?U ?V) (owns ?V ?D)) (canwrite ?U ?D))'),
 A('(#$implies (#$and (#$isa ?U staff) (active ?U) (#$unknownSentence (risky ?U))) (trusted ?U))'),
 A('(#$implies (#$and (canwrite ?U ?D) (#$isa ?D secret) (#$isa ?U guest)) (risky ?U))'),
 A('(#$implies (#$and (#$isa ?D doc) (#$unknownSentence (#$thereExists ?U (owns ?U ?D)))) (orphan ?D))'),
 A('(#$implies (#$and (conflict ?U ?V) (canwrite ?U ?D)) (#$not (canwrite ?V ?D)))'),
 A('(#$implies (#$isa ?U guest) (#$not (canwrite ?U ?D)))','m2')]
step('rules',*rules)
step('read',*N('(canread u1 ?D)'),*N('(canread u4 ?D)'),*N('(canread u5 ?D)'),*N('(canread u6 ?D)'),*N('(canread ?U s1)'),*N('(canread ?U s2)'),*N('(canread ?U p1)'),*N('(canread u3 s1)'),*N('(canread u5 p1)'),*N('(#$not (canread u5 p1))'),*N('(#$not (canread u3 s1))'),*N('(#$not (canread u6 p2))'),*N('(#$not (canread u1 p2))'))
step('write',*N('(canwrite u1 ?D)'),*N('(canwrite u2 ?D)'),*N('(canwrite u4 ?D)'),*N('(canwrite ?U s1)'),*N('(canwrite ?U x1)'),*N('(#$not (canwrite u3 s1))'),*N('(#$not (canwrite u2 s2))'),*N('(#$not (canwrite ?U s1))'),*N('(owns ?U ?D)',()),*N('(#$not (owns u1 s1))',()),*N('(#$not (owns u2 s1))',()),*N('(actsfor u4 ?V)',()),*N('(actsfor ?U u1)',()))
step('derived',*N('(trusted ?U)',(D1,D2,D3)),*N('(risky ?U)',(D1,D2,D3)),*N('(orphan ?D)'),*N('(#$and (trusted ?U) (canwrite ?U ?D) (#$isa ?D secret))',(D1,D2)),*N('(#$and (#$isa ?U guest) (canread ?U ?D) (#$isa ?D secret))',(D1,D2)),*N('(#$and (#$isa ?D secret) (#$unknownSentence (#$thereExists ?U (#$and (#$isa ?U guest) (canread ?U ?D)))))',(D1,)),*N('(#$and (level ?U ?L) (needs s1 ?N) (#$lessThan ?L ?N))',()),*N('(#$and (canread ?U ?D) (banned ?U ?E))',(D1,)),*N('(#$and (delegate ?A ?B) (delegate ?B ?C) (canwrite ?A ?D) (#$unknownSentence (canread ?C ?D)))',(D1,)),*N('(#$and (conflict ?U ?V) (canwrite ?U ?D) (canwrite ?V ?D))',(D1,)))
step('local',*N('(canwrite u4 ?D)',(D1,D2),'m2'),*N('(#$not (canwrite u4 s1))',(D1,),'m2'),*N('(#$not (canwrite u4 s1))',(D1,)),*N('(risky ?U)',(D1,D2),'m2'),A('(owns u4 p2)','m2'),*N('(orphan ?D)',(D1,),'m2'),*N('(orphan ?D)',(D1,)),*N('(canwrite u4 p2)',(D1,),'m2'),*N('(#$not (canwrite u4 p2))',(D1,),'m2'))
step('bad',A('(owns s1 u1)'),A('(canread u1 u2)'),A('(level u1 8)'),A('(conflict u1 u1)'),A('(canread u5 p1)'),A('(banned u3 p1)'),A('(#$isa u4 staff)'),A('(#$isa s1 public)'),A('(#$not (owns u2 s1))'),*N('(canread u5 p1)',()),*N('(banned u3 p1)',()),*N('(owns u2 s1)',()))
step('change',U('(banned u5 p1)'),*N('(canread u5 ?D)'),U('(locked s2)'),*N('(canread ?U s2)'),A('(locked s1)'),*N('(canread ?U s1)'),U('(level u4 1)'),A('(level u4 6)'),U('(locked s1)'),*N('(#$and (#$isa ?U guest) (canread ?U ?D) (#$isa ?D secret))',(D1,)),U('(actsfor u2 u1)'),*N('(canwrite u4 ?D)'),*N('(canwrite u2 ?D)'),U('(#$genlPreds owns canwrite)',UV),*N('(canwrite ?U s1)'),*N('(canread ?U s1)'),A('(#$genlPreds owns canwrite)',UV),*N('(canwrite ?U s1)'),U('(#$negationPreds banned canread)',UV),*N('(#$not (canread u3 s1))'),*N('(canread u3 s1)'))
step('killed','(cyc-kill *u2*)','(csetq *u2* (cyc-create-new-ephemeral "ClycAcU2"))',*N('(canwrite ?U s1)'),*N('(orphan ?D)'),*N('(trusted ?U)',(D1,D2)),*N('(actsfor ?U ?V)',()),'(cyc-kill *secret*)','(csetq *secret* (cyc-create-new-ephemeral "ClycAcSecret"))',*N('(canread u4 ?D)'),*N('(#$isa s1 ?C)',()),*N('(risky ?U)'))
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

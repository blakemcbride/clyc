import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='partscen'

terms=[(n,'ClycPa'+n.capitalize()) for n in 'm m2 machine car bike part engine wheel material steel rubber alu car1 car2 bike1 bike2 trike1 sp1 sp2 engof wheelof partsfor boxof'.split()]+[(n,'clycPa'+n.capitalize()) for n in 'haspart madeof weight contains engweight heavier fits sparefor'.split()]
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
def N(q,ds=(D1,),mt='m'): return [Q(q,mt)]+[Q(q,mt,d) for d in ds]
def N0(q,mt='m'): return [Q(q,mt)]
setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa m2 #$Microtheory)',UV),A('(#$genlMt m2 m)',UV)]
setup+=[A('(#$isa %s #$Collection)'%c,UV) for c in 'machine car bike part engine wheel material'.split()]+[A('(#$genls car machine)',UV),A('(#$genls bike machine)',UV),A('(#$genls engine part)',UV),A('(#$genls wheel part)',UV),A('(#$disjointWith machine part)',UV),A('(#$disjointWith engine wheel)',UV),A('(#$disjointWith car bike)',UV),A('(#$disjointWith material part)',UV),A('(#$disjointWith material machine)',UV)]
def bp(p,a,b,extra=()):
    l=[A('(#$isa %s #$BinaryPredicate)'%p,UV),A('(#$arg1Isa %s %s)'%(p,a),UV),A('(#$arg2Isa %s %s)'%(p,b),UV)]
    return l+[A('(#$isa %s %s)'%(p,e),UV) for e in extra]
setup+=bp('haspart','machine','part')+bp('madeof','part','material')+bp('weight','#$Thing','#$Integer')+bp('contains','machine','material')+bp('engweight','machine','#$Integer')+bp('heavier','part','part')+bp('fits','part','part',('#$SymmetricBinaryPredicate',))+bp('sparefor','part','machine')
setup+=[A('(#$isa engof #$UnaryFunction)',UV),A('(#$isa engof #$ReifiableFunction)',UV),A('(#$arg1Isa engof machine)',UV),A('(#$resultIsa engof engine)',UV),
 A('(#$isa wheelof #$BinaryFunction)',UV),A('(#$isa wheelof #$ReifiableFunction)',UV),A('(#$arg1Isa wheelof machine)',UV),A('(#$arg2Isa wheelof #$Integer)',UV),A('(#$resultIsa wheelof wheel)',UV),
 A('(#$isa partsfor #$UnaryFunction)',UV),A('(#$isa partsfor #$ReifiableFunction)',UV),A('(#$isa partsfor #$CollectionDenotingFunction)',UV),A('(#$arg1Genl partsfor machine)',UV),A('(#$resultIsa partsfor #$Collection)',UV),A('(#$resultGenl partsfor part)',UV),
 A('(#$isa boxof #$UnaryFunction)',UV),A('(#$isa boxof #$UnreifiableFunction)',UV),A('(#$arg1Isa boxof #$Thing)',UV),A('(#$resultIsa boxof #$Individual)',UV)]
setup+=[A('(#$isa %s material)'%x,UV) for x in 'steel rubber alu'.split()]
step('setup',*setup)
facts=[A('(#$isa car1 car)'),A('(#$isa car2 car)'),A('(#$isa bike1 bike)'),
 A('(haspart car1 (engof car1))'),A('(madeof (engof car1) steel)'),A('(weight (engof car1) 150)'),A('(weight (engof car2) 180)'),
 A('(haspart car1 (wheelof car1 1))'),A('(haspart car1 (wheelof car1 2))'),A('(haspart bike1 (wheelof bike1 1))'),A('(haspart bike1 (wheelof bike1 2))'),
 A('(madeof (wheelof car1 1) rubber)'),A('(madeof (wheelof car1 2) rubber)'),A('(madeof (wheelof bike1 1) alu)'),A('(weight (wheelof car1 1) 12)'),A('(weight (wheelof bike1 1) 2)'),
 A('(#$isa (wheelof bike1 1) (partsfor bike))'),A('(#$isa (wheelof car1 1) (partsfor car))'),A('(#$isa (engof car1) (partsfor car))'),A('(#$isa sp1 (partsfor car))'),A('(#$isa sp1 wheel)'),
 A('(weight (boxof car1) 5)'),A('(weight (boxof (engof car1)) 1)'),A('(fits (wheelof car1 1) (wheelof car1 2))'),A('(fits sp1 (wheelof car1 1))')]
step('facts',*facts)
rules=[A('(#$implies (#$and (haspart ?M ?P) (madeof ?P ?X)) (contains ?M ?X))'),
 A('(#$implies (weight (engof ?M) ?W) (engweight ?M ?W))'),
 A('(#$implies (#$and (weight ?P ?A) (weight ?Q ?B) (#$isa ?P part) (#$isa ?Q part) (#$greaterThan ?A ?B)) (heavier ?P ?Q))'),
 A('(#$implies (#$and (#$isa ?P (partsfor car)) (#$isa ?M car)) (sparefor ?P ?M))'),
 A('(#$implies (#$isa ?M bike) (haspart ?M (engof ?M)))','m',FW),
 A('(#$implies (#$and (#$termOfUnit ?P (wheelof ?M ?N)) (#$isa ?M bike)) (madeof ?P alu))','m',FW)]
step('rules',*rules)
step('terms',*N0('(#$termOfUnit ?T (engof ?M))'),*N0('(#$termOfUnit ?T (wheelof car1 ?N))'),*N0('(#$termOfUnit ?T (wheelof ?M 1))'),*N0('(#$termOfUnit ?T (wheelof ?M ?N))'),*N0('(#$natFunction ?T wheelof)'),*N0('(#$natArgument ?T 1 car1)'),*N0('(#$natArgument ?T 2 2)'),*N0('(#$termOfUnit ?T (partsfor ?C))'),*N0('(#$termOfUnit ?T (boxof ?C))'),*N0('(#$isa (engof car1) ?C)'),*N0('(#$isa (engof car2) engine)'),*N0('(#$isa (wheelof car2 7) wheel)'),*N0('(#$isa (wheelof car2 7) engine)'),*N0('(#$not (#$isa (wheelof car2 7) engine))'),*N0('(#$isa (boxof car1) ?C)'),*N0('(#$genls (partsfor car) ?C)'),*N0('(#$genls (partsfor bike) part)'),*N0('(#$isa ?X (partsfor car))'),*N0('(#$isa ?X wheel)'),*N0('(#$isa ?X engine)'),*N0('(#$isa ?X part)'))
step('facts2',*N0('(haspart car1 ?P)'),*N0('(haspart bike1 ?P)'),*N0('(haspart ?M (engof ?M))'),*N0('(haspart ?M (wheelof ?M ?N))'),*N0('(madeof ?P alu)'),*N0('(madeof (wheelof bike1 ?N) ?X)'),*N0('(weight (engof ?M) ?W)'),*N0('(weight (boxof ?X) ?W)'),*N0('(weight (boxof car1) ?W)'),*N0('(weight ?X 5)'),*N0('(fits ?X (wheelof car1 1))'),*N0('(fits (wheelof car1 ?N) ?Y)'),*N0('(#$and (haspart ?M ?P) (#$isa ?P wheel) (weight ?P ?W))'),*N0('(#$and (haspart ?M ?P) (#$natFunction ?P engof))'),*N0('(#$and (#$natFunction ?P wheelof) (#$natArgument ?P 2 ?N) (#$greaterThan ?N 1))'),*N0('(#$equals ?X (engof car1))'),*N0('(#$equals (wheelof car1 ?N) (wheelof ?M 2))'),*N0('(#$different (engof car1) (engof car2))'))
step('derived',*N('(contains car1 ?X)'),*N('(contains ?M ?X)'),*N('(contains bike1 alu)'),*N('(engweight ?M ?W)'),*N('(engweight car2 ?W)'),*N('(heavier ?P ?Q)'),*N('(heavier (engof car2) ?Q)'),*N('(heavier ?P (wheelof bike1 1))'),*N('(sparefor ?P car2)'),*N('(sparefor ?P ?M)'),*N('(sparefor sp1 bike1)'),*N('(#$and (sparefor ?P car2) (#$isa ?P wheel))'),*N('(#$and (contains ?M ?X) (#$isa ?M bike))'),*N('(#$and (heavier ?P ?Q) (madeof ?Q rubber))'))
step('bad',A('(haspart car1 (engof steel))'),A('(haspart car1 (wheelof car1 steel))'),A('(madeof (engof car1) (engof car2))'),A('(#$isa (engof car1) wheel)'),A('(haspart (engof car1) (engof car1))'),A('(weight (wheelof car1) 3)'),A('(#$isa car1 (partsfor car))'),A('(#$isa sp2 (partsfor steel))'),A('(weight (boxof steel) 2)'),*N0('(#$termOfUnit ?T (engof ?M))'),*N0('(#$termOfUnit ?T (wheelof ?M ?N))'))
step('grow',A('(#$isa bike2 bike)'),*N0('(haspart bike2 ?P)'),*N0('(#$termOfUnit ?T (engof ?M))'),A('(haspart bike2 (wheelof bike2 1))'),*N0('(madeof (wheelof bike2 1) ?X)'),*N('(contains bike2 ?X)'),A('(#$isa trike1 bike)','m2'),A('(haspart trike1 (wheelof trike1 3))','m2'),*N0('(haspart trike1 ?P)','m2'),*N0('(haspart trike1 ?P)'),*N0('(madeof (wheelof trike1 3) ?X)','m2'),*N0('(#$termOfUnit ?T (wheelof trike1 ?N))'),*N('(contains ?M alu)',(D1,),'m2'),U('(#$isa bike2 bike)'),*N0('(haspart bike2 ?P)'),*N0('(madeof (wheelof bike2 1) ?X)'))
step('killed','(cyc-kill *car1*)','(csetq *car1* (cyc-create-new-ephemeral "ClycPaCar1"))',*N0('(#$termOfUnit ?T (engof ?M))'),*N0('(#$termOfUnit ?T (wheelof ?M ?N))'),*N0('(#$isa ?X (partsfor car))'),*N0('(fits ?X ?Y)'),*N0('(weight ?X ?W)'),*N('(heavier ?P ?Q)'),'(cyc-kill *wheelof*)','(csetq *wheelof* (cyc-create-new-ephemeral "ClycPaWheelof"))',*N0('(haspart ?M ?P)'),*N0('(madeof ?P ?X)'),*N0('(#$isa ?X wheel)'),'(cyc-kill *car*)','(csetq *car* (cyc-create-new-ephemeral "ClycPaCar"))',*N0('(#$termOfUnit ?T (partsfor ?C))'),*N0('(#$isa sp1 ?C)'),*N0('(#$isa car2 ?C)'))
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

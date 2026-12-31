import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'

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
def N(q,ds=(D1,D2),mt='m'): return [Q(q,mt)]+[Q(q,mt,d) for d in ds]

name='dishscen'
terms=[(n,'ClycDi'+n.capitalize()) for n in 'm m2 dish ingr plant animalp allergen'.split()+['d%d'%k for k in range(1,6)]+['i%d'%k for k in range(1,9)]+['a%d'%k for k in range(1,3)]]+[(n,'clycDi'+n.capitalize()) for n in 'uses amount has swap vegan simple unsafe heavy light safefor rich allplant shares kcal dense none twoplus'.split()]
setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa m2 #$Microtheory)',UV),A('(#$genlMt m2 m)',UV)]
setup+=[A('(#$isa %s #$Collection)'%c,UV) for c in 'dish ingr plant animalp allergen'.split()]+[A('(#$genls plant ingr)',UV),A('(#$genls animalp ingr)',UV),A('(#$disjointWith plant animalp)',UV),A('(#$disjointWith dish ingr)',UV),A('(#$disjointWith dish allergen)',UV),A('(#$disjointWith ingr allergen)',UV)]
def bp(p,a,b,extra=()):
    l=[A('(#$isa %s #$BinaryPredicate)'%p,UV),A('(#$arg1Isa %s %s)'%(p,a),UV),A('(#$arg2Isa %s %s)'%(p,b),UV)]
    return l+[A('(#$isa %s %s)'%(p,e),UV) for e in extra]
setup+=bp('uses','dish','ingr')+bp('has','ingr','allergen')+bp('swap','ingr','ingr',('#$SymmetricBinaryPredicate',))+bp('unsafe','dish','allergen')+bp('safefor','dish','allergen')+bp('shares','dish','dish')+bp('kcal','ingr','#$Integer')+bp('heavy','dish','ingr')
setup+=[A('(#$isa amount #$TernaryPredicate)',UV),A('(#$arg1Isa amount dish)',UV),A('(#$arg2Isa amount ingr)',UV),A('(#$arg3Isa amount #$Mass)',UV)]
for u_,c in (('vegan','dish'),('simple','dish'),('light','dish'),('rich','dish'),('allplant','dish'),('dense','ingr'),('none','dish'),('twoplus','dish')): setup+=[A('(#$isa %s #$UnaryPredicate)'%u_,UV),A('(#$arg1Isa %s %s)'%(u_,c),UV)]
setup+=[A('(#$completeExtentAsserted uses)',UV),A('(#$arg2Format kcal #$SingleEntry)',UV)]
step('setup',*setup)
PL=(1,2,3,4,5); AN=(6,7,8)
facts=[A('(#$isa d%d dish)'%k) for k in range(1,6)]+[A('(#$isa i%d plant)'%k) for k in PL]+[A('(#$isa i%d animalp)'%k) for k in AN]+[A('(#$isa a%d allergen)'%k) for k in (1,2)]
US={1:((1,'Gram',200),(2,'Gram',50)),2:((1,'Gram',100),(6,'Gram',300),(3,'Kilogram',0.2)),3:((2,'Gram',20),(3,'Gram',30),(4,'Gram',40),(5,'Gram',10)),4:((7,'Kilogram',1),(8,'Gram',5)),5:()}
for d,l in US.items():
    for (i,u,q) in l: facts+=[A('(uses d%d i%d)'%(d,i)),A('(amount d%d i%d (#$%s %s))'%(d,i,u,q))]
KC={1:50,2:300,3:20,4:650,5:5,6:250,7:900,8:700}
facts+=[A('(kcal i%d %d)'%kv) for kv in KC.items()]+[A('(has i2 a1)'),A('(has i6 a2)'),A('(has i8 a1)'),A('(has i4 a1)'),A('(swap i2 i5)'),A('(swap i6 i7)')]
step('facts',*facts)
rules=[A('(#$implies (#$and (#$isa ?D dish) (#$forAll ?I (#$implies (uses ?D ?I) (#$isa ?I plant)))) (allplant ?D))'),
 A('(#$implies (#$and (#$isa ?D dish) (#$unknownSentence (#$thereExists ?I (#$and (uses ?D ?I) (#$isa ?I animalp))))) (vegan ?D))'),
 A('(#$implies (#$and (#$isa ?D dish) (#$extentCardinality (#$TheSetOf ?I (uses ?D ?I)) ?N) (#$lessThan ?N 3)) (simple ?D))'),
 A('(#$implies (#$and (uses ?D ?I) (has ?I ?A)) (unsafe ?D ?A))'),
 A('(#$implies (#$and (#$isa ?D dish) (#$isa ?A allergen) (#$unknownSentence (unsafe ?D ?A))) (safefor ?D ?A))'),
 A('(#$implies (#$and (amount ?D ?I ?Q) (#$greaterThan ?Q (#$Gram 150))) (heavy ?D ?I))'),
 A('(#$implies (#$and (#$isa ?D dish) (#$unknownSentence (#$thereExists ?I (heavy ?D ?I)))) (light ?D))'),
 A('(#$implies (#$and (uses ?D ?I) (kcal ?I ?K) (#$greaterThan ?K 600)) (rich ?D))'),
 A('(#$implies (#$and (uses ?D ?I) (uses ?E ?I) (#$different ?D ?E)) (shares ?D ?E))'),
 A('(#$implies (#$and (kcal ?I ?K) (#$greaterThanOrEqualTo ?K 300)) (dense ?I))'),
 A('(#$implies (#$and (#$isa ?D dish) (#$unknownSentence (#$thereExists ?I (uses ?D ?I)))) (none ?D))'),
 A('(#$implies (#$and (#$isa ?D dish) (#$thereExistAtLeast 2 ?I (#$and (uses ?D ?I) (#$isa ?I plant)))) (twoplus ?D))')]
step('rules',*rules)
DS=(D1,D2)
step('univ',*N('(allplant ?D)',DS),*N('(allplant d1)',DS),*N('(allplant d2)',DS),*N('(allplant d5)',DS),*N('(vegan ?D)',DS),*N('(vegan d4)',DS),*N('(none ?D)',DS),*N('(simple ?D)',DS),*N('(simple d3)',DS),*N('(twoplus ?D)',DS),*N('(twoplus d2)',DS),*N('(#$forAll ?I (#$implies (uses d1 ?I) (#$isa ?I plant)))',()),*N('(#$forAll ?I (#$implies (uses d2 ?I) (#$isa ?I plant)))',()),*N('(#$forAll ?I (#$implies (uses d5 ?I) (#$isa ?I plant)))',()),*N('(#$forAll ?I (#$implies (uses d4 ?I) (#$isa ?I animalp)))',()),*N('(#$forAll ?I (#$implies (uses d4 ?I) (dense ?I)))',(D1,)),*N('(#$forAll ?I (#$implies (uses d3 ?I) (#$thereExists ?K (kcal ?I ?K))))',()),*N('(#$forAll ?I (#$implies (uses d3 ?I) (#$thereExists ?A (has ?I ?A))))',()),*N('(#$and (#$isa ?D dish) (#$forAll ?I (#$implies (uses ?D ?I) (#$isa ?I animalp))))',()),*N('(#$and (#$isa ?D dish) (#$forAll ?I (#$implies (uses ?D ?I) (#$unknownSentence (has ?I a2)))))',()),*N('(#$thereExistAtLeast 2 ?I (uses d1 ?I))',()),*N('(#$thereExistAtLeast 3 ?I (uses d1 ?I))',()),*N('(#$thereExistExactly 2 ?I (uses d1 ?I))',()),*N('(#$thereExistAtMost 1 ?I (uses d1 ?I))',()),*N('(#$and (#$isa ?D dish) (#$thereExistExactly 2 ?I (uses ?D ?I)))',()),*N('(#$and (#$isa ?D dish) (#$thereExistAtMost 2 ?I (uses ?D ?I)))',()),*N('(#$and (#$isa ?D dish) (#$thereExistAtLeast 3 ?I (uses ?D ?I)))',()))
step('qty',*N('(heavy ?D ?I)',DS),*N('(heavy d2 ?I)',DS),*N('(heavy d4 ?I)',DS),*N('(light ?D)',DS),*N('(amount d2 ?I ?Q)',()),*N('(amount ?D ?I (#$Gram 200))',()),*N('(amount ?D ?I (#$Kilogram 0.2))',()),*N('(#$and (amount ?D ?I ?Q) (#$greaterThan ?Q (#$Kilogram 0.25)))',()),*N('(#$and (amount ?D ?I ?Q) (#$lessThan ?Q (#$Gram 25)))',()),*N('(#$and (amount ?D ?I ?Q) (amount ?E ?J ?Q) (#$different ?D ?E))',()),*N('(#$and (amount d2 ?I ?Q) (#$evaluate ?T (#$TimesFn ?Q 2)))',()),*N('(#$and (amount d1 i1 ?Q) (amount d1 i2 ?R) (#$evaluate ?T (#$PlusFn ?Q ?R)))',()),*N('(#$and (amount d2 i1 ?Q) (amount d2 i3 ?R) (#$evaluate ?T (#$PlusFn ?Q ?R)))',()),*N('(#$and (amount d2 i1 ?Q) (amount d2 i3 ?R) (#$greaterThan ?R ?Q))',()),*N('(#$and (amount ?D ?I ?Q) (kcal ?I ?K) (#$greaterThan ?K 600) (#$greaterThan ?Q (#$Gram 100)))',()),*N('(#$equals (#$Gram 200) (#$Kilogram 0.2))',()),*N('(#$greaterThan (#$Kilogram 1) (#$Gram 999))',()),*N('(#$evaluate ?X (#$QuotientFn (#$Kilogram 1) (#$Gram 200)))',()))
step('allergy',*N('(unsafe ?D ?A)',DS),*N('(unsafe d1 ?A)',DS),*N('(unsafe ?D a2)',DS),*N('(safefor ?D ?A)',DS),*N('(safefor d5 ?A)',DS),*N('(safefor ?D a1)',DS),*N('(safefor d1 a1)',DS),*N('(rich ?D)',DS),*N('(dense ?I)',DS),*N('(shares ?D ?E)',DS),*N('(shares d1 ?E)',DS),*N('(shares d4 ?E)',DS),*N('(swap i5 ?X)',()),*N('(swap ?X ?Y)',()),*N('(#$and (uses ?D ?I) (swap ?I ?J) (#$unknownSentence (has ?J a1)))',()),*N('(#$and (unsafe ?D ?A) (vegan ?D))',DS),*N('(#$and (allplant ?D) (simple ?D))',DS),*N('(#$and (rich ?D) (light ?D))',DS),*N('(#$and (shares ?D ?E) (allplant ?D) (allplant ?E))',DS),*N('(#$and (#$isa ?D dish) (#$unknownSentence (rich ?D)) (#$unknownSentence (none ?D)))',DS),*N('(#$or (none ?D) (rich ?D))',DS),*N('(#$and (vegan ?D) (#$not (uses ?D i1)))',DS),*N('(#$and (safefor ?D a1) (safefor ?D a2))',DS))
step('bad',A('(uses d1 d2)'),A('(amount d1 i1 (#$Meter 2))'),A('(amount d1 i1 200)'),A('(kcal i1 60)'),A('(has i1 i2)'),A('(#$isa i1 animalp)'),A('(swap i1 d1)'),A('(amount d1 i1)'),*N('(kcal i1 ?K)',()),*N('(amount d1 i1 ?Q)',()))
step('change',A('(uses d5 i5)'),A('(amount d5 i5 (#$Gram 10))'),*N('(none ?D)',DS),*N('(allplant ?D)',DS),*N('(simple ?D)',DS),*N('(shares d5 ?E)',DS),U('(uses d2 i6)'),U('(amount d2 i6 (#$Gram 300))'),*N('(allplant ?D)',DS),*N('(vegan ?D)',DS),*N('(unsafe ?D a2)',DS),*N('(light ?D)',DS),*N('(twoplus ?D)',DS),A('(has i1 a2)'),*N('(safefor ?D a2)',DS),U('(kcal i7 900)'),A('(kcal i7 100)'),*N('(rich ?D)',DS),*N('(dense ?I)',DS),A('(uses d1 i8)'),*N('(allplant ?D)',DS),*N('(vegan ?D)',DS),*N('(simple ?D)',DS),*N('(#$forAll ?I (#$implies (uses d1 ?I) (#$isa ?I plant)))',()))
step('local',A('(uses d3 i7)','m2'),A('(has i3 a2)','m2'),*N('(allplant ?D)',DS,'m2'),*N('(allplant ?D)',DS),*N('(vegan d3)',DS,'m2'),*N('(unsafe d3 ?A)',DS,'m2'),*N('(safefor d3 ?A)',DS,'m2'),*N('(simple ?D)',DS,'m2'),*N('(#$forAll ?I (#$implies (uses d3 ?I) (#$isa ?I plant)))',(),'m2'),*N('(#$forAll ?I (#$implies (uses d3 ?I) (#$isa ?I plant)))',()))
step('killed','(cyc-kill *i1*)','(csetq *i1* (cyc-create-new-ephemeral "ClycDiI1"))',*N('(uses ?D ?I)',()),*N('(amount ?D ?I ?Q)',()),*N('(allplant ?D)',DS),*N('(shares ?D ?E)',DS),'(cyc-kill *plant*)','(csetq *plant* (cyc-create-new-ephemeral "ClycDiPlant"))',*N('(allplant ?D)',DS),*N('(vegan ?D)',DS),*N('(twoplus ?D)',DS),'(cyc-kill *uses*)','(csetq *uses* (cyc-create-new-ephemeral "clycDiUses"))',*N('(amount ?D ?I ?Q)',()),*N('(vegan ?D)',DS),*N('(rich ?D)',DS))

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



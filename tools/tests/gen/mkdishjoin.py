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

name='dishjoin'
terms=[(n,'ClycDj'+n.capitalize()) for n in 'm m2 dish ingr plant animalp allergen'.split()+['d%d'%k for k in range(1,6)]+['i%d'%k for k in range(1,9)]+['a%d'%k for k in range(1,3)]]+[(n,'clycDj'+n.capitalize()) for n in 'uses amount has swap vegan simple unsafe heavy light safefor rich allplant shares kcal dense none twoplus'.split()]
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
D12=(D1,D2)
step('y1',*N('(#$and (allplant ?D) (unsafe ?D ?A))',D12))
step('y2',*N('(#$and (vegan ?D) (rich ?D))',D12))
step('y3',*N('(#$and (vegan ?D) (heavy ?D ?I))',D12))
step('y4',*N('(#$and (simple ?D) (light ?D))',D12))
step('y5',*N('(#$and (unsafe ?D ?A) (unsafe ?E ?A) (#$different ?D ?E))',D12))
step('y6',*N('(#$and (shares ?D ?E) (unsafe ?D ?A) (safefor ?E ?A))',D12))
step('y7',*N('(#$and (shares ?D ?E) (vegan ?D) (#$unknownSentence (vegan ?E)))',D12))
step('y8',*N('(#$and (heavy ?D ?I) (dense ?I))',D12))
step('y9',*N('(#$and (heavy ?D ?I) (has ?I ?A))',D12))
step('y10',*N('(#$and (rich ?D) (uses ?D ?I) (dense ?I) (#$isa ?I plant))',D12))
step('y11',*N('(#$and (safefor ?D a1) (safefor ?D a2) (allplant ?D))',D12))
step('y12',*N('(#$and (twoplus ?D) (simple ?D))',D12))
step('y13',*N('(#$and (twoplus ?D) (unsafe ?D a1))',D12))
step('y14',*N('(#$and (none ?D) (allplant ?D))',D12))
step('y15',*N('(#$and (uses ?D ?I) (swap ?I ?J) (dense ?J))',D12))
step('y16',*N('(#$and (unsafe ?D ?A) (uses ?D ?I) (has ?I ?A) (swap ?I ?J) (#$unknownSentence (has ?J ?A)))',D12))
step('y17',*N('(#$and (light ?D) (uses ?D ?I) (kcal ?I ?K) (#$greaterThan ?K 500))',D12))
step('y18',*N('(#$and (amount ?D ?I ?Q) (dense ?I) (#$greaterThan ?Q (#$Gram 100)))',D12))
step('y19',*N('(#$and (allplant ?D) (#$extentCardinality (#$TheSetOf ?I (uses ?D ?I)) ?N))',D12))
step('y20',*N('(#$and (rich ?D) (#$forAll ?I (#$implies (uses ?D ?I) (#$isa ?I animalp))))',D12))
step('y21',*N('(#$and (#$isa ?D dish) (#$unknownSentence (allplant ?D)) (#$unknownSentence (rich ?D)))',D12))
step('y22',*N('(#$and (vegan ?D) (#$thereExistAtLeast 2 ?I (uses ?D ?I)))',D12))
step('y23',*N('(#$or (#$and (vegan ?D) (simple ?D)) (rich ?D))',D12))
step('y24',*N('(#$and (shares ?D ?E) (shares ?E ?F) (#$different ?D ?F))',D12))
step('y25',*N('(#$and (dense ?I) (has ?I ?A) (uses ?D ?I) (light ?D))',D12))
step('y26',*N('(#$and (unsafe ?D ?A) (#$not (uses ?D i2)))',D12))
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




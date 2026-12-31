import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='zoojoin'
terms=[(n,'ClycZj'+n.capitalize()) for n in 'm animal cat lion bird food meat seed keeper cage organ heart hfn cfn dfn leo lea tom rob jay rex zed beef fish corn k1 k2 k3 c1 c2'.split()]+[(n,'clycZj'+n.capitalize()) for n in 'eats haspart tends housed weight ration likes boss fed heavy lonely busy carnivore'.split()]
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
setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV)]
setup+=[A('(#$isa %s #$Collection)'%c,UV) for c in 'animal cat lion bird food meat seed keeper cage organ heart'.split()]
setup+=[A('(#$genls cat animal)',UV),A('(#$genls lion cat)',UV),A('(#$genls bird animal)',UV),A('(#$genls meat food)',UV),A('(#$genls seed food)',UV),A('(#$genls heart organ)',UV),A('(#$disjointWith cat bird)',UV),A('(#$disjointWith animal food)',UV),A('(#$disjointWith meat seed)',UV)]
def bp(p,a,b,extra=()):
    l=[A('(#$isa %s #$BinaryPredicate)'%p,UV),A('(#$arg1Isa %s %s)'%(p,a),UV),A('(#$arg2Isa %s %s)'%(p,b),UV)]
    return l+[A('(#$isa %s %s)'%(p,e),UV) for e in extra]
setup+=bp('eats','animal','food')+bp('haspart','animal','organ')+bp('tends','keeper','animal')+bp('housed','animal','cage')+bp('weight','animal','#$Integer')+bp('ration','animal','#$Integer')+bp('likes','animal','#$Thing')+bp('boss','keeper','keeper')
setup+=[A('(#$isa hfn #$UnaryFunction)',UV),A('(#$isa hfn #$ReifiableFunction)',UV),A('(#$arg1Isa hfn animal)',UV),A('(#$resultIsa hfn heart)',UV),
 A('(#$isa cfn #$UnaryFunction)',UV),A('(#$isa cfn #$ReifiableFunction)',UV),A('(#$arg1Isa cfn animal)',UV),A('(#$resultIsa cfn cage)',UV),
 A('(#$isa dfn #$UnaryFunction)',UV),A('(#$isa dfn #$ReifiableFunction)',UV),A('(#$isa dfn #$CollectionDenotingFunction)',UV),A('(#$arg1Isa dfn animal)',UV),A('(#$resultIsa dfn #$Collection)',UV),A('(#$resultGenl dfn food)',UV)]
for u_,c in (('fed','animal'),('heavy','animal'),('lonely','animal'),('busy','keeper'),('carnivore','animal')): setup+=[A('(#$isa %s #$UnaryPredicate)'%u_,UV),A('(#$arg1Isa %s %s)'%(u_,c),UV)]
step('setup',*setup)
facts=[A('(#$isa leo lion)'),A('(#$isa lea lion)'),A('(#$isa tom cat)'),A('(#$isa rob bird)'),A('(#$isa jay bird)'),A('(#$isa rex animal)'),
 A('(#$isa beef meat)'),A('(#$isa fish meat)'),A('(#$isa corn seed)'),A('(#$isa k1 keeper)'),A('(#$isa k2 keeper)'),A('(#$isa k3 keeper)'),A('(#$isa c1 cage)'),A('(#$isa c2 cage)'),
 A('(#$relationAllExists haspart animal heart)'),A('(#$relationAllInstance eats lion beef)'),A('(#$relationAllInstance eats bird corn)'),A('(#$relationInstanceAll tends k1 cat)'),A('(#$relationExistsAll tends keeper bird)'),A('(#$relationAllExists eats cat meat)'),
 A('(eats tom fish)'),A('(eats rex corn)'),A('(tends k2 rob)'),A('(tends k3 rex)'),A('(housed leo c1)'),A('(housed lea c1)'),A('(housed tom c2)'),A('(housed rob (cfn rob))'),
 A('(weight leo 190)'),A('(weight lea 130)'),A('(weight tom 5)'),A('(weight rob 1)'),A('(weight rex 60)'),A('(boss k1 k2)'),A('(boss k2 k3)'),
 A('(likes leo (hfn tom))'),A('(likes tom (dfn tom))'),A('(#$isa fish (dfn tom))'),A('(likes jay (#$TheSet corn beef))')]
step('facts',*facts)
rules=[A('(#$implies (eats ?A ?F) (fed ?A))'),
 A('(#$implies (#$and (weight ?A ?W) (#$greaterThan ?W 100)) (heavy ?A))'),
 A('(#$implies (#$and (weight ?A ?W) (#$evaluate ?R (#$QuotientFn ?W 10))) (ration ?A ?R))'),
 A('(#$implies (#$and (eats ?A ?F) (#$isa ?F meat)) (carnivore ?A))'),
 A('(#$implies (#$and (#$isa ?A animal) (housed ?A ?C) (#$unknownSentence (#$thereExists ?B (#$and (housed ?B ?C) (#$different ?A ?B))))) (lonely ?A))'),
 A('(#$implies (#$and (tends ?K ?A) (heavy ?A)) (busy ?K))'),
 A('(#$implies (#$and (boss ?K ?L) (busy ?L)) (busy ?K))'),
 A('(#$implies (#$isa ?A animal) (housed ?A (cfn ?A)))'),
 A('(#$implies (#$and (likes ?A ?S) (#$elementOf ?F ?S)) (eats ?A ?F))')]
step('rules',*rules)
D12=(D1,D2)
step('z1',*N('(#$and (fed ?A) (heavy ?A))',D12))
step('z2',*N('(#$and (carnivore ?A) (heavy ?A))',D12))
step('z3',*N('(#$and (eats ?A ?F) (#$isa ?F meat) (heavy ?A))',D12))
step('z4',*N('(#$and (carnivore ?A) (housed ?A ?C))',D12))
step('z5',*N('(#$and (carnivore ?A) (lonely ?A))',D12))
step('z6',*N('(#$and (tends ?K ?A) (carnivore ?A))',D12))
step('z7',*N('(#$and (busy ?K) (tends ?K ?A) (fed ?A))',D12))
step('z8',*N('(#$and (busy ?K) (boss ?K ?L))',D12))
step('z9',*N('(#$and (ration ?A ?R) (#$greaterThan ?R 12))',D12))
step('z10',*N('(#$and (ration ?A ?R) (ration ?B ?R) (#$different ?A ?B))',D12))
step('z11',*N('(#$and (haspart ?A ?P) (heavy ?A))',D12))
step('z12',*N('(#$and (haspart ?A ?P) (carnivore ?A))',D12))
step('z13',*N('(#$and (eats ?A ?F) (eats ?B ?F) (#$different ?A ?B))',D12))
step('z14',*N('(#$and (eats ?A ?F) (eats ?B ?F) (#$different ?A ?B) (heavy ?A) (heavy ?B))',D12))
step('z15',*N('(#$and (housed ?A ?C) (housed ?B ?C) (#$different ?A ?B))',D12))
step('z16',*N('(#$and (housed ?A ?C) (#$isa ?C cage) (lonely ?A))',D12))
step('z17',*N('(#$and (#$isa ?A lion) (eats ?A ?F))',D12))
step('z18',*N('(#$and (#$isa ?A cat) (fed ?A))',D12))
step('z19',*N('(#$and (#$isa ?A bird) (#$unknownSentence (carnivore ?A)))',D12))
step('z20',*N('(#$and (#$isa ?A animal) (#$unknownSentence (fed ?A)))',D12))
step('z21',*N('(#$and (tends ?K ?A) (#$unknownSentence (busy ?K)))',D12))
step('z22',*N('(#$and (weight ?A ?W) (weight ?B ?V) (#$greaterThan ?W ?V) (carnivore ?B))',D12))
step('z23',*N('(#$and (heavy ?A) (#$isa ?A ?C) (#$genls ?C cat))',D12))
step('z24',*N('(#$and (fed ?A) (#$extentCardinality (#$TheSetOf ?F (eats ?A ?F)) ?N))',D12))
step('z25',*N('(#$and (carnivore ?A) (#$thereExists ?K (tends ?K ?A)))',D12))
step('z26',*N('(#$or (heavy ?A) (lonely ?A))',D12))
step('z27',*N('(#$and (busy ?K) (#$isa ?K keeper) (#$unknownSentence (#$thereExists ?L (boss ?L ?K))))',D12))
step('z28',*N('(#$and (eats ?A ?F) (#$isa ?F ?T) (#$genls ?T food) (#$different ?T food))',D12))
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


import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='shopjoin'

terms=[(n,'ClycSq'+n.capitalize()) for n in 'm m2 item food tool cust ord'.split()+['i%d'%k for k in range(1,9)]+['c%d'%k for k in range(1,5)]+['o%d'%k for k in range(1,7)]]+[(n,'clycSq'+n.capitalize()) for n in 'price stock weight label orderof bought saleprice dearer samebuy ordertotal qty linecost cheap soldout heavy blocked shippable promo'.split()]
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
setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa m2 #$Microtheory)',UV),A('(#$genlMt m2 m)',UV)]
setup+=[A('(#$isa %s #$Collection)'%c,UV) for c in 'item food tool cust ord'.split()]+[A('(#$genls food item)',UV),A('(#$genls tool item)',UV),A('(#$disjointWith food tool)',UV),A('(#$disjointWith item cust)',UV),A('(#$disjointWith item ord)',UV),A('(#$disjointWith cust ord)',UV)]
def bp(p,a,b,extra=()):
    l=[A('(#$isa %s #$BinaryPredicate)'%p,UV),A('(#$arg1Isa %s %s)'%(p,a),UV),A('(#$arg2Isa %s %s)'%(p,b),UV)]
    return l+[A('(#$isa %s %s)'%(p,e),UV) for e in extra]
setup+=bp('price','item','#$Integer')+bp('stock','item','#$Integer')+bp('weight','item','#$Mass')+bp('label','item','#$CharacterString')+bp('orderof','ord','cust')+bp('bought','cust','item')+bp('saleprice','item','#$Integer')+bp('dearer','item','item')+bp('samebuy','cust','cust',('#$SymmetricBinaryPredicate',))+bp('ordertotal','ord','#$Integer')
setup+=[A('(#$isa %s #$TernaryPredicate)'%p,UV) for p in ('qty','linecost')]+[A('(#$arg1Isa %s ord)'%p,UV) for p in ('qty','linecost')]+[A('(#$arg2Isa %s item)'%p,UV) for p in ('qty','linecost')]+[A('(#$arg3Isa %s #$Integer)'%p,UV) for p in ('qty','linecost')]
for u_,c in (('cheap','item'),('soldout','item'),('heavy','item'),('blocked','ord'),('shippable','ord'),('promo','item')): setup+=[A('(#$isa %s #$UnaryPredicate)'%u_,UV),A('(#$arg1Isa %s %s)'%(u_,c),UV)]
setup+=[A('(#$arg2Format price #$SingleEntry)',UV),A('(#$arg2Format stock #$SingleEntry)',UV),A('(#$completeExtentAsserted qty)',UV)]
step('setup',*setup)
IT={1:('food',250,10,0.5,'apple pie'),2:('food',120,0,0.2,'bread'),3:('food',900,3,2,'cheese wheel'),4:('tool',1500,5,3,'hammer'),5:('tool',4000,1,12,'drill press'),6:('tool',300,0,0.1,'screwdriver'),7:('item',50,100,0.01,'paper bag'),8:('food',120,7,0.2,'bagel')}
facts=[]
for k,(c,p,s,w,l) in IT.items(): facts+=[A('(#$isa i%d %s)'%(k,c)),A('(price i%d %d)'%(k,p)),A('(stock i%d %d)'%(k,s)),A('(weight i%d (#$Kilogram %s))'%(k,w)),A('(label i%d "%s")'%(k,l))]
facts+=[A('(#$isa c%d cust)'%k) for k in (1,2,3,4)]+[A('(#$isa o%d ord)'%k) for k in range(1,7)]
OF={1:1,2:1,3:2,4:3,5:3,6:4}
QT=((1,1,2),(1,2,1),(2,4,1),(3,1,1),(3,3,2),(3,7,10),(4,5,1),(4,6,2),(5,8,12),(6,1,4),(6,4,1))
facts+=[A('(orderof o%d c%d)'%(o,c)) for o,c in OF.items()]
step('facts',*facts)
step('lines',*[A('(qty o%d i%d %d)'%t) for t in QT])
rules=[A('(#$implies (#$and (qty ?O ?I ?N) (price ?I ?P) (#$evaluate ?C (#$TimesFn ?N ?P))) (linecost ?O ?I ?C))'),
 A('(#$implies (#$and (price ?I ?P) (#$lessThan ?P 200)) (cheap ?I))'),
 A('(#$implies (stock ?I 0) (soldout ?I))'),
 A('(#$implies (#$and (weight ?I ?W) (#$greaterThan ?W (#$Kilogram 1))) (heavy ?I))'),
 A('(#$implies (#$and (qty ?O ?I ?N) (stock ?I ?S) (#$greaterThan ?N ?S)) (blocked ?O))'),
 A('(#$implies (#$and (#$isa ?O ord) (#$unknownSentence (blocked ?O))) (shippable ?O))'),
 A('(#$implies (#$and (orderof ?O ?C) (qty ?O ?I ?N)) (bought ?C ?I))'),
 A('(#$implies (#$and (bought ?C ?I) (bought ?D ?I) (#$different ?C ?D)) (samebuy ?C ?D))'),
 A('(#$implies (#$and (price ?I ?P) (price ?J ?Q) (#$greaterThan ?P ?Q)) (dearer ?I ?J))'),
 A('(#$implies (#$elementOf ?I (#$TheSet i1 i4 i5)) (promo ?I))'),
 A('(#$implies (#$and (promo ?I) (price ?I ?P) (#$evaluate ?S (#$QuotientFn (#$TimesFn ?P 9) 10))) (saleprice ?I ?S))'),
 A('(#$implies (#$and (#$isa ?I item) (#$unknownSentence (promo ?I)) (price ?I ?P)) (saleprice ?I ?P))')]
step('rules',*rules)
D12=(D1,D2)
step('h1',*N('(#$and (cheap ?I) (soldout ?I))',D12))
step('h2',*N('(#$and (cheap ?I) (bought ?C ?I))',D12))
step('h3',*N('(#$and (bought ?C ?I) (heavy ?I))',D12))
step('h4',*N('(#$and (bought ?C ?I) (promo ?I) (cheap ?I))',D12))
step('h5',*N('(#$and (linecost ?O ?I ?T) (#$greaterThan ?T 1000))',D12))
step('h6',*N('(#$and (linecost ?O ?I ?T) (cheap ?I))',D12))
step('h7',*N('(#$and (linecost ?O ?I ?T) (blocked ?O))',D12))
step('h8',*N('(#$and (blocked ?O) (orderof ?O ?C))',D12))
step('h9',*N('(#$and (shippable ?O) (orderof ?O ?C) (bought ?C ?I) (soldout ?I))',D12))
step('h10',*N('(#$and (samebuy ?C ?D) (bought ?C ?I) (heavy ?I))',D12))
step('h11',*N('(#$and (dearer ?I ?J) (cheap ?I))',D12))
step('h12',*N('(#$and (dearer ?I ?J) (dearer ?J ?K) (soldout ?K))',D12))
step('h13',*N('(#$and (saleprice ?I ?S) (#$lessThan ?S 200))',D12))
step('h14',*N('(#$and (saleprice ?I ?S) (price ?I ?S))',D12))
step('h15',*N('(#$and (saleprice ?I ?S) (price ?I ?P) (#$lessThan ?S ?P))',D12))
step('h16',*N('(#$and (bought ?C ?I) (bought ?C ?J) (dearer ?I ?J))',D12))
step('h17',*N('(#$and (bought ?C ?I) (#$isa ?I food) (#$unknownSentence (cheap ?I)))',D12))
step('h18',*N('(#$and (qty ?O ?I ?N) (soldout ?I))',D12))
step('h19',*N('(#$and (qty ?O ?I ?N) (shippable ?O) (heavy ?I))',D12))
step('h20',*N('(#$and (blocked ?O) (qty ?O ?I ?N) (stock ?I ?S) (#$evaluate ?D (#$DifferenceFn ?N ?S)))',D12))
step('h21',*N('(#$and (promo ?I) (#$unknownSentence (#$thereExists ?C (bought ?C ?I))))',D12))
step('h22',*N('(#$and (#$isa ?C cust) (#$unknownSentence (#$thereExists ?I (#$and (bought ?C ?I) (heavy ?I)))))',D12))
step('h23',*N('(#$and (samebuy ?C ?D) (samebuy ?D ?E) (#$different ?C ?E))',D12))
step('h24',*N('(#$and (linecost ?O ?I ?T) (linecost ?O ?J ?U) (#$greaterThan ?T ?U))',D12))
step('h25',*N('(#$or (soldout ?I) (heavy ?I))',D12))
step('h26',*N('(#$and (cheap ?I) (label ?I ?L))',D12))
step('h27',*N('(#$and (orderof ?O ?C) (#$extentCardinality (#$TheSetOf ?I (bought ?C ?I)) ?N))',D12))
step('h28',*N('(#$and (shippable ?O) (linecost ?O ?I ?T) (saleprice ?I ?S))',D12))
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


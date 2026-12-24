import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='tripscen'
terms=[(n,'ClycTr'+n.capitalize()) for n in 'm city port person pilot vehicle plane boat cargo cargotype a b c d e f p1 p2 s1 v1 amy ben cat dan mail coal'.split()]+[(n,'clycTr'+n.capitalize()) for n in 'trip leg dist crew between carries linked reach flies far home served hub meet'.split()]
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
def NS(*qs,mt='m'): return [Q(q,mt) for q in qs]
setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV)]
setup+=[A('(#$isa %s #$Collection)'%c,UV) for c in 'city port person pilot vehicle plane boat cargo'.split()]+[A('(#$genls port city)',UV),A('(#$genls pilot person)',UV),A('(#$genls plane vehicle)',UV),A('(#$genls boat vehicle)',UV),A('(#$disjointWith plane boat)',UV),A('(#$disjointWith city person)',UV),A('(#$disjointWith vehicle city)',UV),A('(#$disjointWith person vehicle)',UV)]
setup+=[A('(#$isa cargotype #$Collection)',UV),A('(#$isa cargotype #$SecondOrderCollection)',UV)]
def pred(p,kind,types,extra=()):
    l=[A('(#$isa %s %s)'%(p,kind),UV)]+[A('(#$arg%dIsa %s %s)'%(i+1,p,t),UV) for i,t in enumerate(types)]
    return l+[A('(#$isa %s %s)'%(p,e),UV) for e in extra]
setup+=pred('trip','#$TernaryPredicate',('vehicle','city','city'))+pred('leg','#$QuaternaryPredicate',('vehicle','city','city','#$Integer'))+pred('dist','#$TernaryPredicate',('city','city','#$Integer'))+pred('crew','#$TernaryPredicate',('vehicle','person','person'))+pred('between','#$TernaryPredicate',('city','city','city'))+pred('carries','#$TernaryPredicate',('vehicle','cargotype','#$Integer'))
setup+=pred('linked','#$BinaryPredicate',('city','city'),('#$SymmetricBinaryPredicate',))+pred('reach','#$BinaryPredicate',('city','city'),('#$TransitiveBinaryPredicate',))+pred('flies','#$BinaryPredicate',('person','vehicle'))+pred('far','#$BinaryPredicate',('city','city'))+pred('home','#$BinaryPredicate',('vehicle','city'))+pred('served','#$UnaryPredicate',('city',))+pred('hub','#$UnaryPredicate',('city',))
setup+=[A('(#$isa meet #$VariableArityPredicate)',UV),A('(#$arity trip 3)',UV),A('(#$argsIsa meet person)',UV),A('(#$isa meet #$CommutativePredicate)',UV),
 A('(#$isa dist #$PartiallyCommutativePredicate)',UV),A('(#$commutativeInArgs dist 1 2)',UV),A('(#$isa crew #$PartiallyCommutativePredicate)',UV),A('(#$commutativeInArgs crew 2 3)',UV),
 A('(#$functionalInArgs dist 3)',UV),A('(#$arg2Format home #$SingleEntry)',UV),A('(#$interArgIsa1-2 flies pilot plane)',UV),A('(#$arg2Genl carries cargo)',UV),A('(#$interArgDifferent trip 2 3)',UV)]
step('setup',*setup)
facts=[A('(#$isa %s city)'%c) for c in 'a b c d'.split()]+[A('(#$isa e port)'),A('(#$isa f port)'),A('(#$isa p1 plane)'),A('(#$isa p2 plane)'),A('(#$isa s1 boat)'),A('(#$isa v1 vehicle)'),
 A('(#$isa amy pilot)'),A('(#$isa ben pilot)'),A('(#$isa cat person)'),A('(#$isa dan person)'),A('(#$isa mail cargotype)'),A('(#$genls mail cargo)'),A('(#$isa coal cargotype)'),A('(#$genls coal cargo)'),
 A('(trip p1 a b)'),A('(trip p1 b c)'),A('(trip p2 c d)'),A('(trip s1 e f)'),A('(trip s1 f e)'),A('(trip v1 a e)'),
 A('(leg p1 a b 300)'),A('(leg p1 b c 500)'),A('(leg p2 c d 900)'),A('(leg s1 e f 40)'),
 A('(dist a b 300)'),A('(dist b c 500)'),A('(dist c d 900)'),A('(dist e f 40)'),A('(dist a e 20)'),
 A('(crew p1 amy cat)'),A('(crew p2 ben amy)'),A('(crew s1 dan cat)'),A('(between a b c)'),A('(between b c d)'),
 A('(carries p1 mail 10)'),A('(carries s1 coal 900)'),A('(carries p2 mail 30)'),A('(home p1 a)'),A('(home p2 c)'),A('(home s1 e)'),
 A('(flies amy p1)'),A('(flies cat s1)'),A('(meet amy ben)'),A('(meet amy cat dan)'),A('(meet ben)')]
step('facts',*facts)
rules=[A('(#$implies (trip ?V ?X ?Y) (linked ?X ?Y))'),
 A('(#$implies (linked ?X ?Y) (reach ?X ?Y))'),
 A('(#$implies (#$and (dist ?X ?Y ?N) (#$greaterThan ?N 400)) (far ?X ?Y))'),
 A('(#$implies (#$and (crew ?V ?P ?Q) (#$isa ?P pilot)) (flies ?P ?V))'),
 A('(#$implies (#$and (trip ?V ?X ?Y) (trip ?W ?Y ?Z) (#$different ?V ?W)) (hub ?Y))'),
 A('(#$implies (#$and (leg ?V ?X ?Y ?N) (leg ?V ?Y ?Z ?M) (#$evaluate ?S (#$PlusFn ?N ?M))) (leg ?V ?X ?Z ?S))'),
 A('(#$implies (#$or (trip ?V ?X ?Y) (trip ?V ?Y ?X)) (served ?X))'),
 A('(#$implies (#$and (between ?X ?Y ?Z) (dist ?X ?Y ?N) (dist ?Y ?Z ?M) (#$evaluate ?S (#$PlusFn ?N ?M))) (dist ?X ?Z ?S))')]
step('rules',*rules)
step('tern',*NS('(trip ?V ?X ?Y)','(trip p1 ?X ?Y)','(trip ?V a ?Y)','(trip ?V ?X e)','(trip ?V ?X ?X)','(trip s1 e f)','(#$and (trip ?V ?X ?Y) (trip ?V ?Y ?Z))','(#$and (trip ?V ?X ?Y) (trip ?V ?Y ?X))','(#$and (trip ?V ?X ?Y) (#$isa ?V plane) (#$isa ?Y port))','(leg ?V ?X ?Y ?N)','(leg p1 a ?Y ?N)','(#$and (leg ?V ?X ?Y ?N) (#$lessThan ?N 400))','(crew ?V ?P ?Q)','(crew ?V cat ?Q)','(crew ?V ?P cat)','(crew p2 amy ben)','(crew p2 ben amy)','(between ?X b ?Z)','(carries ?V ?C ?N)','(carries ?V mail ?N)','(#$and (carries ?V ?C ?N) (#$genls ?C cargo))','(home ?V ?C)'))
step('comm',*NS('(dist ?X ?Y ?N)','(dist a ?Y ?N)','(dist ?X a ?N)','(dist b a ?N)','(dist a b ?N)','(dist ?X ?Y 300)','(dist b a 300)','(#$not (dist b a 301))','(#$not (dist a b 301))','(meet ?X ?Y)','(meet ben amy)','(meet ?X ?Y ?Z)','(meet cat ?Y ?Z)','(meet dan cat amy)','(meet ?X)','(meet ben)','(linked ?X ?Y)','(linked b a)'))
step('derived',*N('(linked ?X ?Y)'),*N('(linked b ?Y)'),*N('(reach a ?Y)'),*N('(reach ?X d)'),*N('(far ?X ?Y)'),*N('(far c b)'),*N('(flies ?P ?V)'),*N('(flies amy ?V)'),*N('(hub ?Y)'),*N('(served ?X)'),*N('(leg p1 a c ?N)'),*N('(leg ?V ?X ?Y ?N)'),*N('(dist a c ?N)'),*N('(dist c a ?N)'),*N('(dist a d ?N)',(D1,D2,'(:max-transformation-depth 3)')),*N('(#$and (hub ?Y) (served ?Y) (#$isa ?Y port))'),*N('(#$and (flies ?P ?V) (home ?V ?C) (far ?C ?D))'))
step('bad',A('(trip p1 a a)'),A('(trip amy a b)'),A('(trip p1 a amy)'),A('(dist a b 301)'),A('(dist b a 301)'),A('(dist b a 300)'),A('(home p1 b)'),A('(flies ben s1)'),A('(flies dan p1)'),A('(flies dan s1)'),A('(carries p1 amy 5)'),A('(carries p1 city 5)'),A('(carries p1 cargo 5)'),A('(meet amy p1)'),A('(meet amy)'),A('(crew p1 cat amy)'),A('(leg p1 a b)'),A('(trip p1 a b c)'),A('(between a b)'),*NS('(flies ?P ?V)','(home p1 ?C)','(dist a b ?N)','(meet ?X)','(crew p1 ?P ?Q)','(carries p1 ?C ?N)'))
step('change',U('(#$commutativeInArgs dist 1 2)',UV),*NS('(#$or (dist b a ?N) (dist a b ?N))'),*N('(#$or (far c b) (far b c))',(D1,)),A('(#$commutativeInArgs dist 1 2)',UV),*NS('(dist b a ?N)'),U('(#$isa meet #$CommutativePredicate)',UV),*NS('(#$or (meet ben amy) (meet amy ben))','(meet ?X ?Y ?Z)'),A('(#$isa meet #$CommutativePredicate)',UV),*NS('(meet ben amy)'),U('(trip p1 b c)'),*N('(hub ?Y)',(D1,)),*N('(reach a ?Y)',(D2,)),*N('(served ?X)',(D1,)),U('(leg p1 b c 500)'),*N('(leg p1 a c ?N)',(D1,)),U('(dist b c 500)'),A('(dist c b 450)'),*NS('(dist b c ?N)'),*N('(dist a c ?N)',(D1,)),*N('(far ?X ?Y)',(D1,)),U('(#$interArgIsa1-2 flies pilot plane)',UV),A('(flies ben s1)'),*NS('(flies ?P ?V)'),U('(#$interArgDifferent trip 2 3)',UV),A('(trip p1 a a)'),*NS('(trip ?V ?X ?X)'),*N('(linked a a)',(D1,)))
step('killed','(cyc-kill *amy*)','(csetq *amy* (cyc-create-new-ephemeral "ClycTrAmy"))',*NS('(crew ?V ?P ?Q)','(meet ?X ?Y)','(meet ?X ?Y ?Z)'),*N('(flies ?P ?V)',(D1,)),'(cyc-kill *b*)','(csetq *b* (cyc-create-new-ephemeral "ClycTrB"))',*NS('(trip ?V ?X ?Y)','(leg ?V ?X ?Y ?N)','(dist ?X ?Y ?N)','(between ?X ?Y ?Z)'),*N('(reach a ?Y)',(D2,)),'(cyc-kill *dist*)','(csetq *dist* (cyc-create-new-ephemeral "clycTrDist"))',*N('(far ?X ?Y)',(D1,)),*NS('(#$commutativeInArgs ?P ?N ?M)','(#$isa ?P #$PartiallyCommutativePredicate)'))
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
import subprocess; subprocess.run(['sed','-i',r's/\*\([a-f]\)\*/*c\1*/g']+[T+name+x for x in ('-steps.txt','-clyc.lisp','-server.subl')])

import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='relfam'
terms=[('c1','ClycRfKind'),('c2','ClycRfOtherKind'),('i1','ClycRfItemA'),('i2','ClycRfItemB'),('i3','ClycRfItemC'),('i4','ClycRfItemD'),('i5','ClycRfItemE'),
('m','ClycRfMt'),('p','clycRfHolds'),('g','clycRfHoldsLoosely'),('gi','clycRfHeldBy'),('t3','clycRfTogether'),('t4','clycRfPairWith'),
('s','clycRfBeside'),('a','clycRfAbove'),('r','clycRfSameAs'),('f','ClycRfPartFn'),('fp','clycRfPartOf'),('q','clycRfLikes')]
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
def Q(s,mt='m',props=''): return '(length (new-cyc-query %s %s%s))'%(S(s),emit(mt),' (quote %s)'%props if props else '')
steps=[]
def step(tag,*forms): steps.append('(pr (list :%s %s))'%(tag,' '.join(forms)))
UV='#$UniversalVocabularyMt'
setup=[A('(#$isa c1 #$Collection)',UV),A('(#$isa c2 #$Collection)',UV),A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV)]
for i in 'i1 i2 i3'.split(): setup.append(A('(#$isa %s c1)'%i))
setup.append(A('(#$isa i4 c2)')); setup.append(A('(#$isa i5 c2)'))
for b in 'p g gi r q fp'.split(): setup.append(A('(#$isa %s #$BinaryPredicate)'%b,UV))
setup.append(A('(#$isa s #$SymmetricBinaryPredicate)',UV)); setup.append(A('(#$isa a #$AsymmetricBinaryPredicate)',UV))
for b in 'p g gi r q fp s a'.split():
    setup.append(A('(#$arg1Isa %s #$Thing)'%b,UV)); setup.append(A('(#$arg2Isa %s #$Thing)'%b,UV))
for t in 't3 t4'.split():
    setup.append(A('(#$isa %s #$TernaryPredicate)'%t,UV))
    for n in '123': setup.append(A('(#$arg%sIsa %s #$Thing)'%(n,t),UV))
setup+= [A('(#$isa t3 #$CommutativeRelation)',UV),A('(#$isa t4 #$PartiallyCommutativePredicate)',UV),A('(#$commutativeInArgs t4 1 2)',UV),
 A('(#$genlPreds p g)',UV),A('(#$genlInverse p gi)',UV),
 A('(#$isa f #$UnaryFunction)',UV),A('(#$isa f #$ReifiableFunction)',UV),A('(#$arg1Isa f #$Thing)',UV),A('(#$resultIsa f #$Thing)',UV)]
step('setup',*setup)
step('rei',A('(#$relationExistsInstance p c1 i4)'),Q('(p ?X i4)'),Q('(g ?X i4)'),Q('(gi i4 ?X)'),Q('(p ?X ?Y)'),
  Q('(p (#$RelationExistsInstanceFn p c1 i4) i4)'),Q('(g (#$RelationExistsInstanceFn g c1 i4) i4)'),Q('(g (#$RelationExistsInstanceFn p c1 i4) i4)'),
  Q('(gi i4 (#$RelationExistsInstanceFn gi c1 i4))'),Q('(p (#$RelationExistsInstanceFn p c2 i4) i4)'),
  Q('(#$relationExistsInstance p c1 i4)'),Q('(#$relationExistsInstance g c1 i4)'),Q('(#$relationExistsInstance p ?C i4)'),Q('(#$relationExistsInstance g ?C ?I)'),
  Q('(#$and (p ?X i4) (#$isa ?X c1))'),Q('(#$thereExists ?X (p ?X i4))'))
step('rie',A('(#$relationInstanceExists p i1 c2)'),Q('(p i1 ?Y)'),Q('(g i1 ?Y)'),Q('(gi ?Y i1)'),Q('(p ?X ?Y)'),
  Q('(p i1 (#$RelationInstanceExistsFn p i1 c2))'),Q('(g i1 (#$RelationInstanceExistsFn g i1 c2))'),Q('(gi (#$RelationInstanceExistsFn gi i1 c2) i1)'),
  Q('(p i1 (#$RelationInstanceExistsFn p i1 c1))'),Q('(#$relationInstanceExists g i1 c2)'),Q('(#$relationInstanceExists g i1 ?C)'),
  Q('(#$and (p i1 ?Y) (#$isa ?Y c2))'))
step('tvaopen',Q('(#$relationInstanceExists p i1 ?C)'),Q('(#$relationInstanceExists g ?I c2)'),Q('(#$relationInstanceExists p ?I c2)'),Q('(#$relationInstanceExists ?P i1 c2)'),Q('(#$relationInstanceExists g ?I ?C)'),
  Q('(#$relationExistsInstance g ?C i4)'),Q('(#$relationExistsInstance g c1 ?I)'),Q('(#$relationExistsInstance p c1 ?I)'),Q('(#$relationExistsInstance ?P c1 i4)'),Q('(#$relationExistsInstance p ?C ?I)'),
  Q('(#$relationInstanceExists g i1 #$Thing)'),Q('(#$relationExistsInstance g #$Thing i4)'))
step('exemplar',A('(p i2 i5)'),Q('(#$relationExistsInstance p c1 i5)'),Q('(#$relationExistsInstance g c1 i5)'),Q('(#$relationExistsInstance gi c1 i5)'),
  Q('(#$relationInstanceExists p i2 c2)'),Q('(#$relationInstanceExists g i2 c2)'),Q('(#$relationInstanceExists p i2 ?C)'),Q('(#$relationExistsInstance p ?C i5)'),
  Q('(#$relationExistsInstance p c2 i5)'),Q('(#$relationInstanceExists gi i5 c1)'),Q('(p ?X i5)'),Q('(p i2 ?X)'))
step('comm',A('(t3 i1 i2 i3)'),Q('(t3 i1 i2 i3)'),Q('(t3 i3 i1 i2)'),Q('(t3 i2 i1 i3)'),Q('(t3 ?X i1 i2)'),Q('(t3 i2 ?X ?Y)'),Q('(t3 ?X ?Y ?Z)'),Q('(t3 i1 i2 i4)'),Q('(t3 ?X i3 ?Y)'))
step('pcomm',A('(t4 i1 i2 i4)'),Q('(t4 i1 i2 i4)'),Q('(t4 i2 i1 i4)'),Q('(t4 i4 i2 i1)'),Q('(t4 i2 ?X i4)'),Q('(t4 ?X i1 ?Y)'),Q('(t4 ?X ?Y i4)'),Q('(t4 ?X ?Y ?Z)'),Q('(t4 i2 i1 ?Z)'))
step('commneg',A('(#$not (t3 i1 i2 i4))'),Q('(#$not (t3 i4 i1 i2))'),Q('(#$not (t3 i1 i2 i4))'),Q('(#$not (t3 i1 i2 i5))'),
  A('(#$not (t4 i1 i3 i4))'),Q('(#$not (t4 i3 i1 i4))'),Q('(#$not (t4 i4 i1 i3))'))
step('symneg',A('(#$not (s i1 i2))'),Q('(#$not (s i2 i1))'),Q('(#$not (s i1 i2))'),Q('(#$not (s i2 ?X))'),Q('(#$not (s i1 i3))'),
  A('(s i3 i4)'),Q('(s i4 i3)'),Q('(s i4 ?X)'),Q('(s ?X ?Y)'))
step('asym',A('(a i1 i2)'),Q('(#$not (a i2 i1))'),Q('(#$not (a i2 ?X))'),Q('(#$not (a ?X i1))'),Q('(#$not (a i1 i2))'),Q('(#$not (a i1 i3))'),Q('(#$not (a i1 i1))'),Q('(#$not (a ?X ?Y))'))
step('reflon',A('(#$reflexiveOn r c1)'),Q('(r i1 i1)'),Q('(r i1 ?X)'),Q('(r ?X i1)'),Q('(r i4 i4)'),Q('(r i4 ?X)'),Q('(r i1 i2)'),Q('(r ?X ?Y)'),Q('(r ?X ?X)'),Q('(#$not (r i1 i1))'))
step('nat',A('(q (f i1) i2)'),A('(q (f i2) i2)'),Q('(#$natFunction (f i1) ?F)'),Q('(#$natFunction (f i1) f)'),Q('(#$natFunction (f i1) #$JuvenileFn)'),Q('(#$natFunction ?N f)'),
  Q('(#$natArgument (f i1) ?N ?A)'),Q('(#$natArgument (f i1) 1 ?A)'),Q('(#$natArgument (f i1) ?N i1)'),Q('(#$natArgument (f i1) 1 i1)'),Q('(#$natArgument (f i1) 1 i2)'),
  Q('(#$natArgument ?T 1 i1)'),Q('(#$natArgument ?T ?N i2)'),Q('(#$natArgumentsEqual (f i1) (f i1))'),Q('(#$natArgumentsEqual (f i1) (f i2))'),
  Q('(#$natFunction (f i3) ?F)'),Q('(#$natArgument (f i3) 1 ?A)'))
step('collfn',A('(#$isa i1 c2)'),Q('(#$isa i1 (#$CollectionIntersection2Fn c1 c2))'),Q('(#$isa i2 (#$CollectionIntersection2Fn c1 c2))'),Q('(#$isa ?X (#$CollectionIntersection2Fn c1 c2))'),
  Q('(#$isa i2 (#$CollectionDifferenceFn c1 c2))'),Q('(#$isa i1 (#$CollectionDifferenceFn c1 c2))'),Q('(#$isa ?X (#$CollectionDifferenceFn c1 c2))'),
  Q('(#$isa i2 (#$CollectionSubsetFn c1 (#$TheSetOf ?Z (p ?Z i5))))'),Q('(#$isa i3 (#$CollectionSubsetFn c1 (#$TheSetOf ?Z (p ?Z i5))))'),Q('(#$isa ?X (#$CollectionSubsetFn c1 (#$TheSetOf ?Z (p ?Z i5))))'),
  Q('(#$isa ?X (#$CollectionSubsetFn c1 (#$TheSet i1 i2 i4)))'),Q('(#$isa i4 (#$CollectionSubsetFn c1 (#$TheSet i1 i2 i4)))'),
  Q('(#$genls (#$CollectionSubsetFn c1 (#$TheSet i1 i2)) (#$CollectionSubsetFn c1 (#$TheSet i1 i2 i3)))'),Q('(#$genls (#$CollectionSubsetFn c1 (#$TheSet i1 i2 i3)) (#$CollectionSubsetFn c1 (#$TheSet i1 i2)))'),
  Q('(#$genls (#$CollectionSubsetFn c1 (#$TheSet i1 i2)) c1)'),Q('(#$genls (#$CollectionIntersection2Fn c1 c2) c1)'),Q('(#$genls (#$CollectionDifferenceFn c1 c2) c1)'),Q('(#$genls (#$CollectionDifferenceFn c1 c2) c2)'))
step('subcoll',Q('(#$isa i2 (#$SubcollectionOfWithRelationToFn c1 p i5))'),Q('(#$isa i3 (#$SubcollectionOfWithRelationToFn c1 p i5))'),Q('(#$isa ?X (#$SubcollectionOfWithRelationToFn c1 p i5))'),
  Q('(#$isa ?X (#$SubcollectionOfWithRelationToFn c1 g i5))'),Q('(#$isa i5 (#$SubcollectionOfWithRelationFromFn c2 p i2))'),Q('(#$isa ?X (#$SubcollectionOfWithRelationFromFn c2 p i2))'),
  Q('(#$isa i2 (#$SubcollectionOfWithRelationToTypeFn c1 p c2))'),Q('(#$isa ?X (#$SubcollectionOfWithRelationToTypeFn c1 p c2))'),
  Q('(#$isa i5 (#$SubcollectionOfWithRelationFromTypeFn c2 p c1))'),Q('(#$isa ?X (#$SubcollectionOfWithRelationFromTypeFn c2 p c1))'),
  Q('(#$genls (#$SubcollectionOfWithRelationToFn c1 p i5) c1)'),Q('(#$isa i1 (#$SubcollectionOfWithRelationToFn c1 p i4))'))
step('fcp',A('(#$functionCorrespondingPredicate f fp 2)',UV),Q('(fp i1 ?X)'),Q('(fp i1 (f i1))'),Q('(fp i2 (f i1))'),Q('(fp ?X (f i1))'),Q('(fp i3 ?X)'),Q('(fp i3 (f i3))'),Q('(fp ?X ?Y)'),
  Q('(#$territoryOf #$France ?X)','#$EverythingPSC'),Q('(#$territoryOf #$France (#$TerritoryFn #$France))','#$EverythingPSC'),Q('(#$territoryOf ?X (#$TerritoryFn #$France))','#$EverythingPSC'),Q('(#$territoryOf #$France (#$TerritoryFn #$Germany))','#$EverythingPSC'))
step('between',Q('(#$and (#$genls #$Dog ?C) (#$genls ?C #$Animal))','#$EverythingPSC'),Q('(#$and (#$isa #$AbrahamLincoln ?O) (#$isa ?O #$PersonTypeByOccupation))','#$EverythingPSC'),
  Q('(#$and (#$isa i1 ?O) (#$genls ?O c1))'),Q('(#$and (#$genls c1 ?C) (#$genls ?C #$Thing))'))
step('thing',Q('(#$genls c2 #$Thing)'),Q('(#$isa i5 #$Thing)'),Q('(#$genls c2 ?X)'),Q('(#$isa i5 ?X)'),Q('(#$isa c2 #$Thing)'),Q('(#$isa i5 #$Individual)'),Q('(#$genls c2 #$Individual)'),
  Q('(#$genls c2 #$Thing)','#$EverythingPSC'),Q('(#$isa i5 #$Thing)','#$EverythingPSC'),Q('(#$isa p #$Thing)'),Q('(#$isa p #$Relation)'))
step('retract',U('(#$relationExistsInstance p c1 i4)'),Q('(p ?X i4)'),U('(#$relationInstanceExists p i1 c2)'),Q('(p i1 ?Y)'),U('(t3 i1 i2 i3)'),Q('(t3 i3 i1 i2)'),U('(#$reflexiveOn r c1)'),Q('(r i1 i1)'))
step('kill',*['(cyc-kill *%s*)'%v for v,_ in terms])
creates=['(csetq *%s* (cyc-create-new-ephemeral "%s"))'%t for t in terms]
body=creates+steps
open(T+name+'-steps.txt','w').write('\n'.join(body)+'\n')
hdr=['(in-package :clyc)',';; The same steps as %s-server.subl, both made from %s-steps.txt. Compare the (:TAG ...) lines.'%(name,name),
'(setf *inference-debug?* nil *print-circle* nil *print-pretty* nil)',
"(defmacro pr (form) `(handler-case (print ,form) (error (e) (print (list :error ',(second form) (remove #\\Newline (princ-to-string e)))))))",
' '.join('(defvar *%s* nil)'%v for v,_ in terms)]
open(T+name+'-clyc.lisp','w').write('\n'.join(hdr+body)+'\n')
open(T+name+'-server.subl','w').write('\n'.join(l.replace('(pr ','(print ',1) if l.startswith('(pr ') else l for l in body)+'\n(halt-cyc-image)\n')

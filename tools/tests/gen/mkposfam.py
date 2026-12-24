import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='posfam'
terms=[('c1','ClycPfKind'),('c2','ClycPfOtherKind'),('c3','ClycPfSubKind'),('c4','ClycPfSubSubKind'),('ct','ClycPfKindType'),('c5','ClycPfSortA'),('c6','ClycPfSortB'),
('i1','ClycPfItemA'),('i2','ClycPfItemB'),('i3','ClycPfItemC'),('i4','ClycPfItemD'),('i5','ClycPfItemE'),
('m','ClycPfMt'),('tr','clycPfAbove'),('tr2','clycPfDirectlyAbove'),('inv','clycPfBelow'),('r','clycPfNear'),('q','clycPfScore'),('p','clycPfHolds'),('p4','clycPfDeal'),('ra','clycPfAllHave'),('f','ClycPfPartFn')]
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
D1='(:max-transformation-depth 1)'
setup=[A('(#$isa %s #$Collection)'%c,UV) for c in 'c1 c2 c3 c4 c5 c6'.split()]+[A('(#$genls c3 c1)',UV),A('(#$genls c4 c3)',UV),A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),
 A('(#$isa ct #$Collection)',UV),A('(#$genls ct #$Collection)',UV),A('(#$isa ct #$SiblingDisjointCollectionType)',UV),A('(#$isa c5 ct)',UV),A('(#$isa c6 ct)',UV)]
setup+=[A('(#$isa i1 c1)'),A('(#$isa i2 c3)'),A('(#$isa i3 c4)'),A('(#$isa i4 c2)'),A('(#$isa i5 c5)')]
for b in 'tr2 inv q p ra'.split(): setup.append(A('(#$isa %s #$BinaryPredicate)'%b,UV))
setup+=[A('(#$isa tr #$TransitiveBinaryPredicate)',UV),A('(#$isa r #$ReflexiveBinaryPredicate)',UV),A('(#$isa r #$SymmetricBinaryPredicate)',UV),A('(#$isa p4 #$QuaternaryPredicate)',UV)]
for b in 'tr tr2 inv q p ra r'.split():
    setup.append(A('(#$arg1Isa %s #$Thing)'%b,UV)); setup.append(A('(#$arg2Isa %s #$Thing)'%b,UV))
for n in '1234': setup.append(A('(#$arg%sIsa p4 #$Thing)'%n,UV))
setup+=[A('(#$genlPreds tr2 tr)',UV),A('(#$genlInverse inv tr)',UV),A('(#$isa f #$UnaryFunction)',UV),A('(#$isa f #$ReifiableFunction)',UV),A('(#$arg1Isa f #$Thing)',UV),A('(#$resultIsa f c2)',UV)]
step('setup',*setup)
step('trans',A('(tr2 i1 i2)'),A('(tr i2 i3)'),A('(inv i4 i3)'),A('(tr2 i4 i5)'),Q('(tr i1 i2)'),Q('(tr i1 i3)'),Q('(tr i1 i4)'),Q('(tr i1 i5)'),Q('(tr i1 ?X)'),Q('(tr ?X i5)'),Q('(tr ?X ?Y)'),Q('(tr2 i1 i3)'),Q('(tr2 ?X ?Y)'),Q('(inv i5 i1)'),Q('(inv ?X i1)'),Q('(inv i5 ?X)'),Q('(tr i5 i1)'),Q('(tr i1 i1)'),Q('(#$and (tr i1 ?X) (tr ?X i5))'))
step('isa',Q('(#$isa i3 c1)'),Q('(#$isa ?X c1)'),Q('(#$isa ?X c3)'),Q('(#$isa i3 ?C)'),Q('(#$genls c4 ?X)'),Q('(#$genls ?X c1)'),Q('(#$nearestIsa i3 ?C)'),Q('(#$nearestGenls c4 ?C)'),Q('(#$nearestGenls ?X c1)'),Q('(#$nearestIsa ?X c3)'),Q('(#$nearestCommonGenls c3 c4 ?X)'),Q('(#$nearestCommonIsa i2 i3 ?X)'),Q('(#$nearestCommonSpecs c1 c3 ?X)'),
  Q('(#$disjointWith c5 c6)'),Q('(#$disjointWith c5 ?X)'),Q('(#$not (#$isa i5 c6))'),Q('(#$isa c5 ?X)'),Q('(#$extentCardinality c1 ?N)'),Q('(#$isa (f i1) c2)'),Q('(#$and (#$isa ?X c1) (#$isa ?X c3))'),Q('(#$and (#$isa ?X c1) (#$unknownSentence (#$isa ?X c3)))'))
step('refl',A('(r i1 i2)'),Q('(r i1 i1)'),Q('(r i2 i1)'),Q('(r i1 ?X)'),Q('(r ?X i2)'),Q('(r i4 i4)'),Q('(r i4 ?X)'),Q('(r (f i1) (f i1))'),Q('(r 5 5)'),Q('(r ?X ?X)'),Q('(r i1 i3)'))
step('rel',A('(#$relationAllInstance ra c1 i4)'),Q('(ra i1 i4)'),Q('(ra i3 i4)'),Q('(ra i4 i4)'),Q('(ra ?X i4)'),Q('(ra i3 ?X)'),Q('(ra ?X ?Y)'),A('(#$relationInstanceAll ra i5 c3)'),Q('(ra i5 i2)'),Q('(ra i5 i3)'),Q('(ra i5 i1)'),Q('(ra i5 ?X)'),Q('(ra ?X i3)'),
  A('(#$relationAllExists p c3 c2)'),Q('(p i2 ?X)'),Q('(p i3 ?X)'),Q('(p i1 ?X)'),Q('(#$thereExists ?X (p i3 ?X))'),Q('(#$relationAllExists p c4 c2)'),Q('(#$relationAllExists p c4 ?C)'),Q('(#$relationAllExists p ?C c2)'),Q('(#$relationAllExists p c1 c2)'),Q('(#$relationAllExists p c4 #$Thing)'),Q('(#$and (p i3 ?X) (#$isa ?X c2))'))
step('nums',A('(q i1 5)'),A('(q i2 7)'),A('(q i3 "seven")'),A('(q i4 (#$Meter 3))'),Q('(q i1 ?N)'),Q('(q ?X 7)'),Q('(q ?X "seven")'),Q('(q ?X (#$Meter 3))'),Q('(#$and (q ?X ?N) (#$greaterThan ?N 6))'),Q('(#$and (q ?X ?N) (#$isa ?N #$Integer))'),Q('(#$and (q i1 ?N) (#$evaluate ?M (#$PlusFn ?N 1)))'),Q('(#$and (q i1 ?N) (q i2 ?M) (#$greaterThan ?M ?N))'),Q('(#$and (q ?X ?N) (#$different ?N 5))'),Q('(q ?X 5.0)'),Q('(#$and (q ?X ?N) (#$integerBetween 1 ?N 6))'),Q('(#$elementOf ?X (#$TheSetOf ?Y (q ?Y 5)))'),Q('(#$and (q ?X ?N) (#$lessThan ?N (#$Meter 4)))'))
step('quat',A('(p4 i1 i2 i3 i4)'),A('(p4 i1 i2 i3 i5)'),A('(p4 i2 i2 i2 i2)'),Q('(p4 i1 i2 i3 i4)'),Q('(p4 i1 i2 i3 ?X)'),Q('(p4 ?A i2 ?B ?C)'),Q('(p4 ?A ?A ?A ?A)'),Q('(p4 ?A ?B ?B ?C)'),Q('(p4 ?A ?B ?C ?D)'),Q('(p4 i1 ?X ?Y i5)'),Q('(#$and (p4 ?A ?B ?C ?D) (#$isa ?D c5))'),Q('(#$and (p4 i1 ?B ?C ?D) (tr ?B ?C))'))
step('retract',U('(tr i2 i3)'),Q('(tr i1 i3)'),Q('(tr i1 ?X)'),U('(#$relationAllInstance ra c1 i4)'),Q('(ra i1 i4)'),U('(#$genls c4 c3)',UV),Q('(#$isa i3 c1)'),Q('(#$isa ?X c1)'),Q('(p i3 ?X)'))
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

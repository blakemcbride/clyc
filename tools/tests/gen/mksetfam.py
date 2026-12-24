import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='setfam'
terms=[('c%d'%k,'ClycSsKind%d'%k) for k in range(1,6)]+[('i%d'%k,'ClycSsItem%d'%k) for k in range(1,6)]+[('m','ClycSsMt'),('p1','clycSsA'),('p2','clycSsB')]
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


setup=[A('(#$isa c%d #$Collection)'%k,UV) for k in range(1,6)]+[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV)]
setup+=[A('(#$isa i%d #$Individual)'%k,UV) for k in range(1,6)]
for b_ in 'p1 p2'.split():
    setup+= [A('(#$isa %s #$BinaryPredicate)'%b_,UV),A('(#$arg1Isa %s #$Thing)'%b_,UV),A('(#$arg2Isa %s #$Thing)'%b_,UV)]
setup+=[A('(#$isa i1 c1)'),A('(#$isa i2 c1)'),A('(#$isa i2 c2)'),A('(#$isa i3 c2)'),A('(#$isa i4 c3)'),A('(#$genls c3 c1)',UV),A('(p1 i1 i2)'),A('(p1 i1 i3)'),A('(p1 i4 i3)'),A('(p2 i1 5)'),A('(p2 i2 7)')]
step('setup',*setup)
def E(col): return [Q('(#$isa ?X %s)'%col)]+[Q('(#$isa i%d %s)'%(k,col)) for k in (1,2,3,4,5)]+[Q('(#$not (#$isa i%d %s))'%(k,col)) for k in (1,3,5)]
step('union',*E('(#$CollectionUnionFn (#$TheSet c1 c2))'),Q('(#$genls c1 (#$CollectionUnionFn (#$TheSet c1 c2)))'),Q('(#$genls c3 (#$CollectionUnionFn (#$TheSet c1 c2)))'),Q('(#$genls (#$CollectionUnionFn (#$TheSet c1 c2)) ?X)'),Q('(#$genls ?X (#$CollectionUnionFn (#$TheSet c1 c2)))'))
step('inter',*E('(#$CollectionIntersection2Fn c1 c2)'),*E('(#$CollectionIntersectionFn (#$TheSet c1 c2))'),Q('(#$genls (#$CollectionIntersection2Fn c1 c2) ?X)'),Q('(#$genls (#$CollectionIntersection2Fn c1 c2) c1)'),Q('(#$genls c3 (#$CollectionIntersection2Fn c1 c2))'))
step('diff',*E('(#$CollectionDifferenceFn c1 c2)'),*E('(#$CollectionDifferenceFn c1 c3)'),Q('(#$genls (#$CollectionDifferenceFn c1 c2) c1)'),Q('(#$genls (#$CollectionDifferenceFn c1 c2) ?X)'),Q('(#$disjointWith (#$CollectionDifferenceFn c1 c2) c2)'))
step('subset',*E('(#$CollectionSubsetFn c1 (#$TheSet i1 i3))'),*E('(#$CollectionSubsetFn c1 (#$TheSetOf ?Y (p1 ?Y i3)))'),Q('(#$genls (#$CollectionSubsetFn c1 (#$TheSet i1 i3)) c1)'),Q('(#$genls (#$CollectionSubsetFn c1 (#$TheSet i1)) (#$CollectionSubsetFn c1 (#$TheSet i1 i2)))'))
step('sets',Q('(#$elementOf ?X (#$TheSet i1 i2 i1))'),Q('(#$elementOf i1 (#$TheSet i1 i2))'),Q('(#$elementOf i3 (#$TheSet i1 i2))'),Q('(#$not (#$elementOf i3 (#$TheSet i1 i2)))'),Q('(#$elementOf ?X (#$TheSetOf ?Y (p1 i1 ?Y)))'),Q('(#$elementOf i2 (#$TheSetOf ?Y (p1 i1 ?Y)))'),Q('(#$elementOf i4 (#$TheSetOf ?Y (p1 i1 ?Y)))'),Q('(#$not (#$elementOf i4 (#$TheSetOf ?Y (p1 i1 ?Y))))'),Q('(#$elementOf ?X (#$TheSetOf ?Y (#$and (p1 ?Y i3) (#$isa ?Y c1))))'),
 Q('(#$subsetOf (#$TheSet i1) (#$TheSet i1 i2))'),Q('(#$subsetOf (#$TheSet i1 i3) (#$TheSet i1 i2))'),Q('(#$subsetOf c3 c1)'),Q('(#$subsetOf (#$TheSet i1 i2) c1)'),Q('(#$extentCardinality c1 ?N)'),Q('(#$extentCardinality (#$TheSet i1 i2 i3) ?N)'),Q('(#$cardinality (#$TheSet i1 i2 i3) ?N)'),Q('(#$evaluate ?N (#$CardinalityFn (#$TheSet i1 i2 i3)))'),Q('(#$and (#$elementOf ?X (#$TheSet i1 i2 i4)) (p1 ?X i3))'),Q('(#$and (#$elementOf ?X (#$TheSet i1 i2 i4)) (#$isa ?X c1))'),Q('(#$and (p2 ?X ?N) (#$elementOf ?N (#$TheSet 5 6)))'),Q('(#$and (p2 ?X ?N) (#$greaterThan ?N 6))'),Q('(#$equals (#$TheSet i1 i2) (#$TheSet i2 i1))'),Q('(#$equals ?S (#$TheSet i2 i1))'))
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

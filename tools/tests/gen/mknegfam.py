import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='negfam'
terms=[('c1','ClycNfKind'),('c2','ClycNfOtherKind'),('c3','ClycNfSubKind'),('c4','ClycNfOtherSubKind'),('i1','ClycNfItemA'),('i2','ClycNfItemB'),('i3','ClycNfItemC'),('i4','ClycNfItemD'),
('m','ClycNfMt'),('m2','ClycNfLowMt'),('p','clycNfHolds'),('g','clycNfHoldsLoosely'),('n','clycNfRejects'),('ni','clycNfRejectedBy'),('q','clycNfLikes'),('tr','clycNfAbove'),('fu','clycNfOwner')]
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
setup=[A('(#$isa %s #$Collection)'%c,UV) for c in 'c1 c2 c3 c4'.split()]+[A('(#$genls c3 c1)',UV),A('(#$genls c4 c2)',UV),A('(#$disjointWith c1 c2)',UV),A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa m2 #$Microtheory)',UV),A('(#$genlMt m2 m)',UV)]
setup+=[A('(#$isa i1 c1)'),A('(#$isa i2 c3)'),A('(#$isa i3 c2)'),A('(#$isa i4 c4)')]
for b in 'p g n ni q'.split(): setup.append(A('(#$isa %s #$BinaryPredicate)'%b,UV))
setup+=[A('(#$isa tr #$TransitiveBinaryPredicate)',UV),A('(#$isa fu #$FunctionalPredicate)',UV),A('(#$isa fu #$BinaryPredicate)',UV),A('(#$functionalInArgs fu 2)',UV)]
for b in 'p g n ni q tr fu'.split():
    setup.append(A('(#$arg1Isa %s #$Thing)'%b,UV)); setup.append(A('(#$arg2Isa %s #$Thing)'%b,UV))
setup+=[A('(#$genlPreds p g)',UV),A('(#$negationPreds n g)',UV),A('(#$negationInverse ni g)',UV),A('(#$arg1Isa q c1)',UV),A('(#$arg2Isa q c2)',UV)]
step('setup',*setup)
step('isa',Q('(#$not (#$isa i1 c2))'),Q('(#$not (#$isa i1 c4))'),Q('(#$not (#$isa i2 c2))'),Q('(#$not (#$isa i1 c3))'),Q('(#$not (#$isa i1 c1))'),Q('(#$not (#$isa i3 c3))'),Q('(#$not (#$isa i4 ?X))'),Q('(#$not (#$isa ?X c2))'),
  A('(#$not (#$isa i1 c3))'),Q('(#$not (#$isa i1 c3))'),Q('(#$not (#$isa i1 c3))','m2'),Q('(#$not (#$isa i1 c3))','#$BaseKB'),Q('(#$not (#$isa ?X c3))'),Q('(#$isa i1 c3)'),Q('(#$not (#$isa i1 ?X))'))
step('genls',Q('(#$not (#$genls c3 c2))'),Q('(#$not (#$genls c3 c4))'),Q('(#$not (#$genls c1 c3))'),Q('(#$not (#$genls c3 c1))'),Q('(#$not (#$genls c3 ?X))'),Q('(#$not (#$disjointWith c3 c4))'),Q('(#$not (#$disjointWith c3 c1))'),Q('(#$disjointWith c3 c4)'),Q('(#$disjointWith c3 ?X)'),Q('(#$not (#$genlMt m m2))'),Q('(#$not (#$genlMt m2 m))'),Q('(#$not (#$genlPreds g p))'),Q('(#$not (#$genlPreds p g))'),Q('(#$not (#$genlPreds p n))'))
step('negpreds',A('(n i1 i2)'),Q('(#$not (g i1 i2))'),Q('(#$not (p i1 i2))'),Q('(#$not (g i2 i1))'),Q('(#$not (g i1 ?X))'),Q('(#$not (p i1 ?X))'),Q('(#$not (p ?X i2))'),Q('(#$not (p ?X ?Y))'),Q('(#$not (n i1 i2))'),
  A('(ni i3 i4)'),Q('(#$not (g i4 i3))'),Q('(#$not (p i4 i3))'),Q('(#$not (g i3 i4))'),Q('(#$not (p i4 ?X))'),Q('(#$not (p ?X i3))'),
  A('(p i1 i3)'),Q('(#$not (n i1 i3))'),Q('(#$not (ni i3 i1))'),Q('(#$not (n i1 ?X))'),Q('(#$not (ni ?X i1))'),Q('(#$not (n i3 i1))'))
step('falsegenl',A('(#$not (g i2 i3))'),Q('(#$not (g i2 i3))'),Q('(#$not (p i2 i3))'),Q('(#$not (p i2 ?X))'),Q('(#$not (g i2 ?X))'),Q('(#$not (p ?X i3))'),Q('(g i2 i3)'),Q('(#$not (g i2 i3))','m2'),Q('(#$not (g i2 i3))','#$BaseKB'),
  A('(#$not (p i4 i4))'),Q('(#$not (g i4 i4))'),Q('(#$not (p i4 i4))'))
step('argtype',Q('(#$not (q i3 i1))'),Q('(#$not (q i1 i3))'),Q('(#$not (q i3 i3))'),Q('(#$not (q i1 i1))'),Q('(#$not (q i3 ?X))'),Q('(#$not (q ?X i1))'),Q('(q i3 i1)'),Q('(#$not (q i2 i4))'))
step('trans',A('(tr i1 i2)'),A('(tr i2 i3)'),Q('(tr i1 i3)'),Q('(#$not (tr i3 i1))'),Q('(#$not (tr i1 i3))'),A('(#$not (tr i1 i4))'),Q('(#$not (tr i1 i4))'),Q('(#$not (tr i2 i4))'),Q('(#$not (tr i3 i4))'),Q('(#$not (tr i1 ?X))'),Q('(tr i1 ?X)'),Q('(tr ?X i3)'))
step('func',A('(fu i1 i2)'),Q('(#$not (fu i1 i3))'),Q('(#$not (fu i1 i2))'),Q('(#$not (fu i2 i3))'),Q('(#$not (fu i1 ?X))'),Q('(fu i1 ?X)'),A('(fu i1 i3)'),Q('(fu i1 ?X)'),Q('(#$not (fu i1 i4))'))
step('logic',Q('(#$not (#$and (p i1 i3) (n i1 i2)))'),Q('(#$not (#$and (p i1 i3) (g i1 i2)))'),Q('(#$not (#$or (g i1 i2) (g i2 i3)))'),Q('(#$not (#$or (g i1 i2) (p i1 i3)))'),Q('(#$not (#$not (p i1 i3)))'),Q('(#$not (#$not (g i1 i2)))'),Q('(#$not (#$implies (p i1 i3) (g i1 i2)))'),Q('(#$not (#$thereExists ?X (g i1 ?X)))'),Q('(#$unknownSentence (g i1 i2))'),Q('(#$unknownSentence (#$not (g i1 i2)))'),Q('(#$knownSentence (#$not (g i1 i2)))'),Q('(#$and (#$isa ?X c1) (#$not (g ?X i2)))'),Q('(#$and (#$isa ?X c1) (#$not (#$isa ?X c3)))'),Q('(#$and (#$isa ?X c1) (#$unknownSentence (#$isa ?X c3)))'))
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

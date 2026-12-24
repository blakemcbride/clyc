import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='metafam'
terms=[('c1','ClycMfKind'),('c2','ClycMfOtherKind'),('c3','ClycMfSubKind'),('i1','ClycMfItemA'),('i2','ClycMfItemB'),('i3','ClycMfItemC'),('i4','ClycMfItemD'),
('m','ClycMfMt'),('p','clycMfHolds'),('g','clycMfHoldsLoosely'),('q','clycMfLikes'),('f','ClycMfPartFn'),('u','clycMfMarked')]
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
setup=[A('(#$isa c1 #$Collection)',UV),A('(#$isa c2 #$Collection)',UV),A('(#$isa c3 #$Collection)',UV),A('(#$genls c3 c1)',UV),A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV)]
for i in 'i1 i2'.split(): setup.append(A('(#$isa %s c1)'%i))
setup.append(A('(#$isa i3 c3)')); setup.append(A('(#$isa i4 c2)'))
for b in 'p g q'.split(): setup.append(A('(#$isa %s #$BinaryPredicate)'%b,UV))
for b in 'p g q'.split():
    setup.append(A('(#$arg1Isa %s #$Thing)'%b,UV)); setup.append(A('(#$arg2Isa %s #$Thing)'%b,UV))
setup+= [A('(#$isa u #$UnaryPredicate)',UV),A('(#$arg1Isa u #$Thing)',UV),A('(#$genlPreds p g)',UV),
 A('(#$isa f #$UnaryFunction)',UV),A('(#$isa f #$ReifiableFunction)',UV),A('(#$arg1Isa f #$Thing)',UV),A('(#$resultIsa f c2)',UV),
 A('(p i1 i2)'),A('(p i1 i4)'),A('(q i2 i3)'),A('(u i1)'),A('(g i3 i4)'),A('(#$not (q i1 i1))'),A('(#$implies (q ?X ?Y) (p ?Y ?X))')]
step('setup',*setup)
step('elementof',Q('(#$elementOf i1 c1)'),Q('(#$elementOf i3 c1)'),Q('(#$elementOf i4 c1)'),Q('(#$elementOf ?X c1)'),Q('(#$elementOf ?X c3)'),Q('(#$elementOf i3 ?C)'),Q('(#$elementOf 5 #$Integer)'),Q('(#$elementOf "a" #$Integer)'),
  Q('(#$elementOf ?X (#$TheSet i1 i2))'),Q('(#$elementOf i1 (#$TheSet i1 i2))'),Q('(#$elementOf (f i1) c2)'),Q('(#$elementOf (f i1) ?C)'),Q('(#$not (#$elementOf i4 c1))'),Q('(#$not (#$elementOf i1 c1))'),Q('(#$not (#$elementOf i1 (#$TheSet i2 i3)))'))
step('isanaut',Q('(#$isa (f i1) c2)'),Q('(#$isa (f i1) c1)'),Q('(#$isa (f i1) ?C)'),Q('(#$isa ?X c2)'),A('(q (f i2) i1)'),Q('(#$isa ?X c2)'),Q('(#$isa (f i2) c2)'),Q('(#$quotedIsa (f i2) #$CycLNonAtomicTerm)'),Q('(#$quotedIsa (f i3) #$CycLNonAtomicTerm)'),Q('(#$quotedIsa (f i2) ?C)'),Q('(#$quotedIsa i1 #$CycLConstant)'),Q('(#$quotedIsa i1 ?C)'),Q('(#$quotedIsa 5 #$SubLInteger)'),Q('(#$quotedIsa "a" ?C)'))
step('apa',Q('(#$assertedPredicateArg i1 1 p)'),Q('(#$assertedPredicateArg i1 2 p)'),Q('(#$assertedPredicateArg i1 1 g)'),Q('(#$assertedPredicateArg i1 ?N ?P)'),Q('(#$assertedPredicateArg i1 1 ?P)'),Q('(#$assertedPredicateArg i1 ?N p)'),Q('(#$assertedPredicateArg ?T 1 p)'),Q('(#$assertedPredicateArg ?T 2 q)'),Q('(#$assertedPredicateArg ?T ?N q)'),Q('(#$assertedPredicateArg i4 ?N ?P)'),Q('(#$not (#$assertedPredicateArg i1 2 p))'))
step('asent',Q('(#$assertedSentence (p i1 i2))'),Q('(#$assertedSentence (p i1 ?X))'),Q('(#$assertedSentence (p ?X ?Y))'),Q('(#$assertedSentence (g i1 i2))'),Q('(#$assertedSentence (g ?X ?Y))'),Q('(#$assertedSentence (?P i1 i2))'),Q('(#$assertedSentence (?P i1 ?X))'),Q('(#$assertedSentence (#$not (q i1 i1)))'),Q('(#$assertedSentence (#$not (q i1 ?X)))'),Q('(#$assertedSentence (u ?X))'),
  Q('(#$exactlyAssertedSentence (p i1 i2))'),Q('(#$exactlyAssertedSentence (p i1 ?X))'),Q('(#$exactlyAssertedSentence (?P i1 i2))'),Q('(#$exactlyAssertedSentence (g i1 i2))'),Q('(#$assertedSentence (p i3 i2))'),Q('(#$assertedSentence (p i3 i2))','m',D1),Q('(#$knownSentence (p i3 i2))','m',D1),Q('(#$assertedSentence (#$implies (q ?X ?Y) (p ?Y ?X)))'))
step('ats',Q('(#$assertedTermSentences i1 ?S)'),Q('(#$assertedTermSentences i1 (p i1 i2))'),Q('(#$assertedTermSentences i1 (p i1 ?X))'),Q('(#$assertedTermSentences i1 (q i2 i3))'),Q('(#$assertedTermSentences ?T (p i1 i2))'),Q('(#$assertedTermSentences i4 ?S)'),Q('(#$assertedTermSentences p ?S)'),Q('(#$assertedTermSentences u ?S)'),
  Q('(#$assertedTermSetSentences (#$TheSet i1 i2) ?S)'),Q('(#$assertedTermSetSentences (#$TheSet i1 i2) (p i1 i2))'),Q('(#$assertedTermSetSentences (#$TheSet i1 i3) ?S)'),Q('(#$assertedTermSetSentences (#$TheSet i1) ?S)'),Q('(#$termFormulas i1 (p i1 i2))'),Q('(#$termFormulas ?X (p i1 i2))'),Q('(#$termFormulas ?X (p (f i1) i2))'))
step('decid',Q('(#$not (p i2 i1))'),Q('(#$not (u i2))'),A('(#$completeExtentDecidable u)',UV),Q('(#$not (u i2))'),Q('(#$not (u i1))'),Q('(u ?X)'),A('(#$completeExtentEnumerable p)',UV),Q('(#$not (p i2 i1))'),Q('(#$not (p i1 i2))'),Q('(p ?X ?Y)'),Q('(#$not (p i3 i2))'),Q('(#$not (p i3 i2))','m',D1),Q('(p i3 i2)','m',D1),Q('(#$not (g i2 i1))'),
  A('(#$completeExtentEnumerableForArg q 1)',UV),Q('(#$not (q i2 i4))'),Q('(#$not (q i4 i2))'),A('(#$completeExtentEnumerableForValueInArg g i3 1)',UV),Q('(#$not (g i3 i1))'),Q('(#$not (g i1 i3))'),Q('(#$not (g i3 i4))'),
  A('(#$completelyEnumerableCollection c3)',UV),Q('(#$not (#$isa i1 c3))'),Q('(#$not (#$isa i3 c3))'),Q('(#$not (#$isa i1 c2))'),A('(#$completelyDecidableCollection c2)',UV),Q('(#$not (#$isa i1 c2))'),Q('(#$not (#$isa i4 c2))'))
step('symbols',Q('(#$differentSymbols i1 i2)'),Q('(#$differentSymbols i1 i1)'),Q('(#$differentSymbols i1 i2 i3)'),Q('(#$differentSymbols i1 i2 i1)'),Q('(#$differentSymbols (f i1) (f i2))'),Q('(#$differentSymbols (f i1) (f i1))'),Q('(#$not (#$differentSymbols i1 i1))'),Q('(#$not (#$differentSymbols i1 i2))'),Q('(#$equalSymbols i1 i1)'),Q('(#$not (#$equalSymbols i1 i2))'),
  Q('(#$not (#$greaterThan 1 2))'),Q('(#$not (#$greaterThan 2 1))'),Q('(#$not (#$evaluate 3 (#$PlusFn 1 1)))'),Q('(#$not (#$evaluate 2 (#$PlusFn 1 1)))'),Q('(#$not (#$different i1 i2))'),Q('(#$not (#$different i1 i1))'),Q('(#$not (#$equals i1 i2))'))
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

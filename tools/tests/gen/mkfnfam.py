import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='fnfam'
terms=[('c1','ClycFnKind'),('c2','ClycFnOtherKind'),('c3','ClycFnPartKind'),('i1','ClycFnItemA'),('i2','ClycFnItemB'),('i3','ClycFnItemC'),
('m','ClycFnMt'),('f','ClycFnPartFn'),('g','ClycFnPairFn'),('u','ClycFnLooseFn'),('cf','ClycFnKindOfFn'),('p','clycFnHolds'),('q','clycFnLikes'),('o','clycFnOut'),('fp','clycFnPartOf')]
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
setup=[A('(#$isa %s #$Collection)'%c,UV) for c in 'c1 c2 c3'.split()]+[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$genls c3 c2)',UV)]
for b in 'p q o fp'.split():
    setup+= [A('(#$isa %s #$BinaryPredicate)'%b,UV),A('(#$arg1Isa %s #$Thing)'%b,UV),A('(#$arg2Isa %s #$Thing)'%b,UV)]
setup+=[A('(#$isa i1 c1)'),A('(#$isa i2 c1)'),A('(#$isa i3 c2)'),
 A('(#$isa f #$UnaryFunction)',UV),A('(#$isa f #$ReifiableFunction)',UV),A('(#$isa f #$IndividualDenotingFunction)',UV),A('(#$arg1Isa f c1)',UV),A('(#$resultIsa f c3)',UV),
 A('(#$isa g #$BinaryFunction)',UV),A('(#$isa g #$ReifiableFunction)',UV),A('(#$arg1Isa g #$Thing)',UV),A('(#$arg2Isa g #$Thing)',UV),A('(#$resultIsa g c2)',UV),
 A('(#$isa u #$UnaryFunction)',UV),A('(#$isa u #$UnreifiableFunction)',UV),A('(#$arg1Isa u #$Thing)',UV),A('(#$resultIsa u c2)',UV),
 A('(#$isa cf #$UnaryFunction)',UV),A('(#$isa cf #$ReifiableFunction)',UV),A('(#$isa cf #$CollectionDenotingFunction)',UV),A('(#$arg1Isa cf #$Collection)',UV),A('(#$resultIsa cf #$Collection)',UV),A('(#$resultGenlArg cf 1)',UV),A('(#$resultGenl cf c2)',UV)]
step('setup',*setup)
step('narts',A('(p (f i1) i2)'),Q('(p ?X i2)'),Q('(p (f i1) ?Y)'),Q('(p (f ?Z) i2)'),Q('(p (f i2) i2)'),Q('(#$isa (f i1) c3)'),Q('(#$isa (f i1) c2)'),Q('(#$isa (f i1) c1)'),Q('(#$isa (f i1) ?C)'),Q('(#$isa ?X c3)'),Q('(#$isa (f i2) c3)'),Q('(#$isa ?X c3)'),Q('(#$termOfUnit ?X (f i1))'),Q('(#$termOfUnit ?X (f ?Y))'),Q('(#$isa (f i3) c3)'),Q('(#$isa (f ?X) c3)'),Q('(#$and (#$isa ?X c1) (#$isa (f ?X) c3))'),Q('(#$and (#$isa ?X c1) (p (f ?X) ?Y))'))
step('binary',A('(q (g i1 i2) (g i2 i1))'),Q('(q (g i1 ?X) ?Y)'),Q('(q ?X (g i2 i1))'),Q('(q (g ?A ?B) (g ?B ?A))'),Q('(q (g ?A ?B) (g ?A ?B))'),Q('(#$isa (g i1 i2) c2)'),Q('(#$isa ?X c2)'),Q('(#$termOfUnit ?X (g ?A ?B))'),Q('(#$natFunction ?X g)'),Q('(#$natArgument ?X 2 i1)'),Q('(#$equals (g i1 i2) (g i1 i2))'),Q('(#$equals (g i1 i2) (g i2 i1))'),Q('(#$equals (g i1 ?X) (g ?Y i2))'),Q('(#$different (g i1 i2) (g i2 i1))'),Q('(q (g i1 i2) (g i1 (f i1)))'),A('(q (g (f i1) i2) i3)'),Q('(q (g (f ?X) ?Y) ?Z)'),Q('(q (g ?W ?Y) ?Z)'),Q('(#$isa (g (f i1) i2) ?C)'))
step('unreif',A('(p (u i1) i3)'),Q('(p (u i1) ?X)'),Q('(p ?X i3)'),Q('(p (u ?Y) i3)'),Q('(p (u i2) i3)'),Q('(#$isa (u i1) c2)'),Q('(#$isa (u i1) ?C)'),Q('(#$isa (u i2) c2)'),Q('(#$termOfUnit ?X (u i1))'),Q('(#$equals ?X (u i1))'),Q('(#$and (#$isa ?X c1) (p (u ?X) ?Y))'),Q('(#$assertedSentence (p (u i1) i3))'),Q('(#$natFunction (u i1) ?F)'))
step('colfn',A('(#$isa i3 (cf c1))'),Q('(#$isa i3 (cf c1))'),Q('(#$isa i3 c1)'),Q('(#$isa i3 ?C)'),Q('(#$genls (cf c1) c1)'),Q('(#$genls (cf c1) c2)'),Q('(#$genls (cf c1) ?C)'),Q('(#$isa ?X (cf c1))'),Q('(#$isa (cf c1) #$Collection)'),Q('(#$genls (cf c2) c2)'),Q('(#$genls (cf c3) c2)'),Q('(#$genls (cf c3) ?X)'),Q('(#$genls ?X c1)'),Q('(#$isa ?X c1)'),Q('(#$genls (cf c3) (cf c2))'),Q('(#$disjointWith (cf c1) ?X)'),Q('(#$nearestGenls (cf c1) ?X)'))
step('rules',A('(#$implies (#$isa ?X c1) (o ?X (f ?X)))'),Q('(o i1 ?Y)','m',D1),Q('(o ?X ?Y)','m',D1),Q('(o i1 (f i1))','m',D1),Q('(o i1 (f i2))','m',D1),Q('(o ?X (f i2))','m',D1),Q('(o i3 ?Y)','m',D1),
  A('(#$implies (p (f ?X) ?Y) (fp ?Y ?X))'),Q('(fp ?A ?B)','m',D1),Q('(fp i2 i1)','m',D1),Q('(fp i2 ?B)','m',D1),
  A('(#$implies (#$and (#$isa ?X c1) (q ?X ?Y)) (o ?Y (g ?X ?Y)))'),A('(q i1 i3)'),Q('(o i3 ?W)','m',D1),Q('(o ?V (g ?A ?B))','m',D1),Q('(o i3 (g i1 i3))','m',D1),
  A('(#$implies (#$isa ?X c3) (fp ?X ?X))','m',FW),Q('(fp ?X ?X)'),A('(p (f i2) i1)'),Q('(fp ?X ?X)'),Q('(fp ?X ?Y)'))
step('retract',U('(p (f i1) i2)'),Q('(p ?X i2)'),Q('(#$isa ?X c3)'),Q('(#$termOfUnit ?X (f ?Y))'),Q('(fp ?X ?X)'),'(cyc-kill *i2*)',Q('(#$isa ?X c3)'),Q('(#$termOfUnit ?X (f ?Y))'),Q('(#$termOfUnit ?X (g ?A ?B))'),Q('(fp ?X ?X)'),Q('(q ?X ?Y)'),'(cyc-kill *f*)',Q('(#$isa ?X c3)'),Q('(#$termOfUnit ?X (g ?A ?B))'),Q('(q ?X ?Y)'))
step('kill',*['(cyc-kill *%s*)'%v for v,_ in terms if v not in ('i2','f')])
creates=['(csetq *%s* (cyc-create-new-ephemeral "%s"))'%t for t in terms]
body=creates+steps
open(T+name+'-steps.txt','w').write('\n'.join(body)+'\n')
hdr=['(in-package :clyc)',';; The same steps as %s-server.subl, both made from %s-steps.txt. Compare the (:TAG ...) lines.'%(name,name),
'(setf *inference-debug?* nil *print-circle* nil *print-pretty* nil)',
"(defmacro pr (form) `(handler-case (print ,form) (error (e) (print (list :error ',(second form) (remove #\\Newline (princ-to-string e)))))))",
' '.join('(defvar *%s* nil)'%v for v,_ in terms)]
open(T+name+'-clyc.lisp','w').write('\n'.join(hdr+body)+'\n')
open(T+name+'-server.subl','w').write('\n'.join(l.replace('(pr ','(print ',1) if l.startswith('(pr ') else l for l in body)+'\n(halt-cyc-image)\n')

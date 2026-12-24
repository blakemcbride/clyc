import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='mtfam'
terms=[('c1','ClycMtKind'),('c2','ClycMtOtherKind'),('i1','ClycMtItemA'),('i2','ClycMtItemB'),('i3','ClycMtItemC'),('i4','ClycMtItemD'),
('ma','ClycMtTopMt'),('mb','ClycMtLeftMt'),('mc','ClycMtRightMt'),('md','ClycMtBottomMt'),('me','ClycMtAloneMt'),('p','clycMtHolds'),('q','clycMtLikes'),('o','clycMtOut'),('o2','clycMtOutTwo'),('dp','clycMtEverywhere')]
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
setup=[A('(#$isa %s #$Collection)'%c,UV) for c in 'c1 c2'.split()]+[A('(#$isa %s #$Microtheory)'%m,UV) for m in 'ma mb mc md me'.split()]
setup+=[A('(#$genlMt ma #$BaseKB)',UV),A('(#$genlMt mb ma)',UV),A('(#$genlMt mc ma)',UV),A('(#$genlMt md mb)',UV),A('(#$genlMt md mc)',UV),A('(#$genlMt me #$BaseKB)',UV)]
for b in 'p q o o2 dp'.split():
    setup+= [A('(#$isa %s #$BinaryPredicate)'%b,UV),A('(#$arg1Isa %s #$Thing)'%b,UV),A('(#$arg2Isa %s #$Thing)'%b,UV)]
setup+=[A('(#$isa i1 c1)','ma'),A('(#$isa i2 c1)','mb'),A('(#$isa i3 c1)','mc'),A('(#$isa i4 c2)','me')]
step('setup',*setup)
step('facts',A('(p i1 i2)','ma'),A('(p i2 i3)','mb'),A('(p i3 i4)','mc'),A('(p i4 i1)','md'),A('(p i1 i1)','me'),
  Q('(p ?X ?Y)','ma'),Q('(p ?X ?Y)','mb'),Q('(p ?X ?Y)','mc'),Q('(p ?X ?Y)','md'),Q('(p ?X ?Y)','me'),Q('(p ?X ?Y)','#$BaseKB'),Q('(p ?X ?Y)','#$EverythingPSC'),Q('(p ?X ?Y)','#$InferencePSC'),
  Q('(p ?X ?Y)','(#$MtUnionFn mb me)'),Q('(p i2 i3)','mc'),Q('(p i2 i3)','md'),Q('(#$isa ?X c1)','ma'),Q('(#$isa ?X c1)','mb'),Q('(#$isa ?X c1)','md'),Q('(#$isa ?X c1)','me'),Q('(#$isa i2 c1)','mc'))
step('ist',Q('(#$ist mb (p ?X ?Y))','ma'),Q('(#$ist mb (p ?X ?Y))','me'),Q('(#$ist ?M (p i2 i3))','ma'),Q('(#$ist ?M (p i2 i3))','md'),Q('(#$ist ?M (p i1 i2))','md'),Q('(#$ist ?M (p ?X ?Y))','me'),Q('(#$ist ?M (p ?X ?Y))','#$EverythingPSC'),Q('(#$ist md (#$and (p ?X ?Y) (p ?Y ?Z)))','me'),Q('(#$ist-Asserted ?M (p i2 i3))','me'),Q('(#$ist-Asserted mb (p ?X ?Y))','me'),Q('(#$ist-Asserted md (p i2 i3))','me'),
  Q('(#$ist mb (#$isa ?X c1))','me'),Q('(#$ist ?M (#$isa i2 c1))','md'),Q('(#$and (#$ist mb (p ?X ?Y)) (#$ist mc (p ?Y ?Z)))','me'),Q('(#$ist mb (#$ist mc (p ?X ?Y)))','me'),Q('(#$ist mb (#$not (p i3 i4)))','me'),Q('(#$ist mb (#$unknownSentence (p i3 i4)))','me'),Q('(#$ist mc (#$unknownSentence (p i3 i4)))','me'))
step('genlmt',Q('(#$genlMt md ?X)','ma'),Q('(#$genlMt ?X ma)','ma'),Q('(#$genlMt md ma)','me'),Q('(#$genlMt mb mc)','ma'),Q('(#$genlMt ?X mb)','#$BaseKB'),Q('(#$nearestGenlMt md ?X)','ma'),Q('(#$nearestGenlMt ?X ma)','ma'),Q('(#$mtVisible mb)','md'),Q('(#$mtVisible mb)','mc'),Q('(#$mtVisible ma)','md'),Q('(#$mtVisible #$BaseKB)','me'),Q('(#$not (#$mtVisible mb))','mc'),Q('(#$not (#$genlMt mb mc))','ma'),Q('(#$genlMt ma ma)','ma'),Q('(#$isa mb ?X)','ma'))
step('neg',A('(#$not (q i1 i2))','mb'),Q('(#$not (q i1 i2))','mb'),Q('(#$not (q i1 i2))','md'),Q('(#$not (q i1 i2))','ma'),Q('(#$not (q i1 i2))','mc'),Q('(#$ist ?M (#$not (q i1 i2)))','me'),
  A('(q i1 i2)','mc'),Q('(q i1 i2)','mc'),Q('(q i1 i2)','md'),Q('(#$not (q i1 i2))','md'),Q('(q i1 i2)','mb'),Q('(q ?X ?Y)','md'),Q('(#$not (q ?X ?Y))','md'),Q('(#$unknownSentence (q i1 i2))','mb'),Q('(#$unknownSentence (q i1 i2))','ma'),Q('(#$knownSentence (q i1 i2))','md'))
step('rules',A('(#$implies (p ?X ?Y) (o ?Y ?X))','ma'),Q('(o ?X ?Y)','ma',D1),Q('(o ?X ?Y)','mb',D1),Q('(o ?X ?Y)','md',D1),Q('(o ?X ?Y)','me',D1),Q('(o ?X ?Y)','#$EverythingPSC',D1),Q('(#$ist mb (o ?X ?Y))','me',D1),Q('(#$ist ?M (o i2 i1))','md',D1),
  A('(#$implies (p ?X ?Y) (o2 ?Y ?X))','mb',FW),Q('(o2 ?X ?Y)','mb'),Q('(o2 ?X ?Y)','ma'),Q('(o2 ?X ?Y)','md'),Q('(o2 ?X ?Y)','mc'),Q('(#$ist ?M (o2 ?X ?Y))','#$EverythingPSC'),A('(p i4 i4)','ma'),Q('(o2 ?X ?Y)','mb'),A('(p i3 i3)','md'),Q('(o2 ?X ?Y)','md'),Q('(o2 ?X ?Y)','mb'),Q('(#$ist ?M (o2 i3 i3))','#$EverythingPSC'))
step('decont',A('(dp i1 i2)','mb'),Q('(dp ?X ?Y)','mc'),Q('(dp ?X ?Y)','me'),A('(#$decontextualizedPredicate dp)',UV),Q('(dp ?X ?Y)','mc'),Q('(dp ?X ?Y)','me'),A('(dp i2 i3)','mc'),Q('(dp ?X ?Y)','me'),Q('(dp ?X ?Y)','mb'),Q('(#$ist ?M (dp i2 i3))','me'),Q('(#$ist ?M (dp i1 i2))','me'),Q('(#$ist-Asserted ?M (dp i2 i3))','me'))
step('same',A('(p i2 i3)','mc'),Q('(#$ist-Asserted ?M (p i2 i3))','me'),Q('(p i2 i3)','md'),U('(p i2 i3)','mb'),Q('(p i2 i3)','mb'),Q('(p i2 i3)','mc'),Q('(p i2 i3)','md'),Q('(o2 ?X ?Y)','mb'),U('(p i2 i3)','ma'),Q('(p i2 i3)','mc'),U('(p i2 i3)','md'),Q('(p i2 i3)','mc'),A('(p i2 i3)','ma'),Q('(#$ist-Asserted ?M (p i2 i3))','me'),Q('(o2 ?X ?Y)','mb'))
step('killmt',U('(#$genlMt md mb)',UV),Q('(p ?X ?Y)','md'),Q('(o2 ?X ?Y)','md'),Q('(#$genlMt md ?X)','ma'),'(cyc-kill *mb*)',Q('(p ?X ?Y)','md'),Q('(#$ist ?M (p ?X ?Y))','#$EverythingPSC'),Q('(#$ist ?M (o2 ?X ?Y))','#$EverythingPSC'),Q('(#$isa ?X c1)','md'),Q('(#$genlMt ?X ma)','ma'))
step('kill',*['(cyc-kill *%s*)'%v for v,_ in terms if v!='mb'])
creates=['(csetq *%s* (cyc-create-new-ephemeral "%s"))'%t for t in terms]
body=creates+steps
open(T+name+'-steps.txt','w').write('\n'.join(body)+'\n')
hdr=['(in-package :clyc)',';; The same steps as %s-server.subl, both made from %s-steps.txt. Compare the (:TAG ...) lines.'%(name,name),
'(setf *inference-debug?* nil *print-circle* nil *print-pretty* nil)',
"(defmacro pr (form) `(handler-case (print ,form) (error (e) (print (list :error ',(second form) (remove #\\Newline (princ-to-string e)))))))",
' '.join('(defvar *%s* nil)'%v for v,_ in terms)]
open(T+name+'-clyc.lisp','w').write('\n'.join(hdr+body)+'\n')
open(T+name+'-server.subl','w').write('\n'.join(l.replace('(pr ','(print ',1) if l.startswith('(pr ') else l for l in body)+'\n(halt-cyc-image)\n')

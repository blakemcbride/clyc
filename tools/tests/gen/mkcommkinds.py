import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='commkinds'
terms=[('c1','ClycCkKind'),('c2','ClycCkOtherKind'),('i1','ClycCkItemA'),('i2','ClycCkItemB'),('i3','ClycCkItemC'),('i4','ClycCkItemD'),
('m','ClycCkMt'),('m2','ClycCkSideMt'),('t3','clycCkTogether'),('t4','clycCkPairWith'),('s','clycCkBeside'),('q','clycCkLikes'),('q2','clycCkAdores'),('f','ClycCkPartFn'),
('o1','clycCkOutA'),('o2','clycCkOutB'),('o3','clycCkOutC'),('o4','clycCkOutD'),('o5','clycCkOutE'),('o6','clycCkOutF'),('o7','clycCkOutG'),('o8','clycCkOutH'),('o9','clycCkOutI'),('o10','clycCkOutJ'),('o11','clycCkOutK')]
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
FW='(:direction :forward)'
setup=[A('(#$isa c1 #$Collection)',UV),A('(#$isa c2 #$Collection)',UV),A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa m2 #$Microtheory)',UV),A('(#$genlMt m2 #$BaseKB)',UV)]
for i in 'i1 i2 i3 i4'.split(): setup.append(A('(#$isa %s c1)'%i,'#$BaseKB'))
for b in 'q q2 o4 o5 o6 o7 o8 o9 o10 o11'.split(): setup.append(A('(#$isa %s #$BinaryPredicate)'%b,UV))
setup.append(A('(#$isa s #$SymmetricBinaryPredicate)',UV))
for b in 'q q2 o4 o5 o6 o7 o8 o9 o10 o11 s'.split():
    setup.append(A('(#$arg1Isa %s #$Thing)'%b,UV)); setup.append(A('(#$arg2Isa %s #$Thing)'%b,UV))
for t in 't3 t4 o1 o2 o3'.split():
    setup.append(A('(#$isa %s #$TernaryPredicate)'%t,UV))
    for n in '123': setup.append(A('(#$arg%sIsa %s #$Thing)'%(n,t),UV))
setup+= [A('(#$isa t3 #$CommutativeRelation)',UV),A('(#$isa t4 #$PartiallyCommutativePredicate)',UV),A('(#$commutativeInArgs t4 1 2)',UV),
 A('(#$isa f #$UnaryFunction)',UV),A('(#$isa f #$ReifiableFunction)',UV),A('(#$arg1Isa f #$Thing)',UV),A('(#$resultIsa f #$Thing)',UV)]
step('setup',*setup)
step('bcomm',A('(#$implies (o1 ?X ?Y ?Z) (t3 ?X ?Y ?Z))'),A('(o1 i1 i2 i3)'),Q('(t3 i1 i2 i3)'),Q('(t3 i1 i2 i3)','m',D1),Q('(t3 i3 i2 i1)','m',D1),Q('(t3 i2 i3 i1)','m',D1),Q('(t3 ?X i1 ?Y)','m',D1),Q('(t3 ?A ?B ?C)','m',D1),Q('(t3 i1 i2 i4)','m',D1),Q('(t3 i1 ?X i3)','m',D1))
step('bpcomm',A('(#$implies (o2 ?X ?Y ?Z) (t4 ?X ?Y ?Z))'),A('(o2 i1 i2 i4)'),Q('(t4 i1 i2 i4)','m',D1),Q('(t4 i2 i1 i4)','m',D1),Q('(t4 i4 i1 i2)','m',D1),Q('(t4 i2 ?X i4)','m',D1),Q('(t4 ?X i2 i4)','m',D1),Q('(t4 ?X ?Y ?Z)','m',D1),Q('(t4 ?X ?Y i4)','m',D1))
step('bcommneg',A('(#$implies (o3 ?X ?Y ?Z) (#$not (t3 ?X ?Y ?Z)))'),A('(o3 i1 i2 i4)'),Q('(#$not (t3 i1 i2 i4))','m',D1),Q('(#$not (t3 i4 i2 i1))','m',D1),Q('(#$not (t3 i4 ?X i1))','m',D1),Q('(#$not (t3 i1 i2 i3))','m',D1))
step('fcomm',A('(#$implies (t3 ?X ?Y i4) (o4 ?X ?Y))','m',FW),A('(t3 i4 i1 i2)'),Q('(o4 ?X ?Y)'),Q('(o4 i1 i2)'),Q('(o4 i2 i1)'),A('(t3 i2 i3 i4)'),Q('(o4 ?X ?Y)'))
step('fpcomm',A('(#$implies (t4 ?X i3 ?Z) (o5 ?X ?Z))','m',FW),A('(t4 i3 i1 i4)'),Q('(o5 ?X ?Y)'),Q('(o5 i1 i4)'),A('(t4 i2 i3 i4)'),Q('(o5 ?X ?Y)'),A('(t4 i4 i1 i3)'),Q('(o5 ?X ?Y)'))
step('fist',A('(#$implies (#$ist m2 (q ?X ?Y)) (o6 ?X ?Y))','m',FW),A('(q i1 i2)','m2'),Q('(o6 ?X ?Y)'),A('(q i3 i4)','m'),Q('(o6 ?X ?Y)'),
  A('(#$implies (#$ist m2 (#$not (q ?X ?Y))) (o7 ?X ?Y))','m',FW),A('(#$not (q i3 i1))','m2'),Q('(o7 ?X ?Y)'))
step('fnatfn',A('(#$implies (#$natFunction ?N f) (o8 ?N ?N))','m',FW),A('(q2 (f i1) i2)'),Q('(o8 ?X ?Y)'),A('(q2 (f i2) i2)'),Q('(o8 ?X ?Y)'))
step('fsymneg',A('(#$implies (#$not (s ?X i1)) (o9 ?X ?X))','m',FW),A('(#$not (s i1 i2))'),Q('(o9 ?X ?Y)'),A('(#$not (s i3 i1))'),Q('(o9 ?X ?Y)'))
step('fnotgenls',A('(#$implies (#$not (#$genls ?X c1)) (o10 ?X ?X))','m',FW),A('(#$not (#$genls c2 c1))'),Q('(o10 ?X ?Y)'),Q('(#$not (#$genls c2 c1))'),
  A('(#$implies (#$not (#$genlMt ?X m2)) (o10 ?X ?X))','m',FW),A('(#$not (#$genlMt m m2))',UV),Q('(o10 ?X ?Y)'))
step('fgenlpreds',A('(#$implies (#$genlPreds ?P q) (o11 ?P ?P))','m',FW),Q('(o11 ?X ?Y)'),A('(#$genlPreds q2 q)',UV),Q('(o11 ?X ?Y)'),Q('(o11 q2 q2)'))
step('retract',U('(o1 i1 i2 i3)'),Q('(t3 i3 i2 i1)','m',D1),U('(t3 i4 i1 i2)'),Q('(o4 ?X ?Y)'),U('(t4 i3 i1 i4)'),Q('(o5 ?X ?Y)'),U('(q i1 i2)','m2'),Q('(o6 ?X ?Y)'),U('(#$not (s i1 i2))'),Q('(o9 ?X ?Y)'))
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

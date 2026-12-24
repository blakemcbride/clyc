import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='fwdfam'
terms=[('c1','ClycFxKind1')]+[('i%d'%k,'ClycFxItem%d'%k) for k in range(1,5)]+[('m','ClycFxMt'),('m2','ClycFxLowMt'),('f1','ClycFxFn')]+[('p%d'%k,'clycFxPred%d'%k) for k in range(1,10)]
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


setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa m2 #$Microtheory)',UV),A('(#$genlMt m2 m)',UV),A('(#$isa c1 #$Collection)',UV)]
setup+=[A('(#$isa i%d #$Individual)'%k,UV) for k in range(1,5)]
for k in range(1,10):
    setup+= [A('(#$isa p%d #$BinaryPredicate)'%k,UV),A('(#$arg1Isa p%d #$Thing)'%k,UV),A('(#$arg2Isa p%d #$Thing)'%k,UV)]
step('setup',*setup)
def B(q): return [Q(q,'m'),Q(q,'m2'),Q(q,'#$EverythingPSC')]
R1='(#$implies (p1 ?X ?Y) (p2 ?X ?Y))'
step('exceptwhen',A(R1,'m',FW),A('(#$exceptWhen (p3 ?X ?Y) %s)'%R1,'m'),A('(p3 i1 i2)','m'),A('(p1 i1 i2)','m'),A('(p1 i1 i3)','m'),*B('(p2 i1 ?X)'),A('(p3 i1 i3)','m'),*B('(p2 i1 ?X)'),U('(p3 i1 i2)','m'),*B('(p2 i1 ?X)'),A('(p1 i2 i2)','m'),U('(p3 i1 i3)','m'),*B('(p2 ?X ?Y)'))
R2='(#$implies (p4 ?X ?Y) (p5 ?X ?Y))'
step('pragma',A(R2,'m',FW),A('(#$pragmaticRequirement (#$different ?Y i2) (#$ist m %s))'%R2,'m'),A('(p4 i1 i2)','m'),A('(p4 i1 i3)','m'),*B('(p5 i1 ?X)'),A('(#$pragmaticRequirement (p3 ?X ?X) (#$ist m %s))'%R2,'m'),A('(p4 i2 i4)','m'),*B('(p5 ?X ?Y)'),A('(p3 i3 i3)','m'),A('(p4 i3 i4)','m'),*B('(p5 ?X ?Y)'))
R3='(#$implies (p6 ?X ?Y) (p7 ?X ?Y))'
step('except',A(R3,'m',FW),A('(p6 i1 i2)','m'),A('(#$except (#$ist m %s))'%R3,'m2'),A('(p6 i1 i3)','m2'),A('(p6 i1 i4)','m'),*B('(p7 i1 ?X)'),U('(#$except (#$ist m %s))'%R3,'m2'),A('(p6 i2 i2)','m2'),*B('(p7 ?X ?Y)'),A('(#$except (#$ist m (p6 i1 i4)))','m2'),*B('(p7 ?X ?Y)'))
R4='(#$implies (#$and (p8 ?X ?Y) (#$isa ?Y c1)) (p9 ?X ?Y))'
step('lower',A(R4,'m',FW),A('(p8 i1 i2)','m'),A('(#$isa i2 c1)','m2'),A('(p8 i1 i3)','m2'),A('(#$isa i3 c1)','m'),A('(p8 i1 i4)','m2'),A('(#$isa i4 c1)','m2'),*B('(p9 i1 ?X)'),Q('(#$ist ?M (p9 i1 i2))','#$EverythingPSC'),U('(#$isa i2 c1)','m2'),*B('(p9 i1 ?X)'),'(cyc-kill *p8*)','(csetq *p8* (cyc-create-new-ephemeral "clycFxPred8"))',*B('(p9 i1 ?X)'))
step('skolem',A('(#$implies (p1 ?X ?Y) (#$thereExists ?Z (#$and (p3 ?X ?Z) (p4 ?Z ?Y))))','m',FW),Q('(p3 i2 ?Z)','m'),Q('(#$and (p3 i2 ?Z) (p4 ?Z i2))','m'),A('(p1 i4 i4)','m'),Q('(p3 i4 ?Z)','m'),U('(p1 i4 i4)','m'),Q('(p3 i4 ?Z)','m'),A('(#$isa f1 #$UnaryFunction)',UV),A('(#$isa f1 #$ReifiableFunction)',UV),A('(#$arg1Isa f1 #$Thing)',UV),A('(#$resultIsa f1 c1)',UV),A('(#$implies (p6 ?X ?Y) (p8 ?X (f1 ?Y)))','m',FW),Q('(p8 i1 ?Z)','m'),Q('(#$isa ?X c1)','m'),Q('(#$termOfUnit ?X (f1 ?Y))','m'))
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

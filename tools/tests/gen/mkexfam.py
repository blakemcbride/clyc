import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='exfam'
terms=[('c1','ClycExKind1')]+[('i%d'%k,'ClycExItem%d'%k) for k in range(1,4)]+[('m','ClycExMt'),('m2','ClycExLowMt')]+[('p%d'%k,'clycExPred%d'%k) for k in range(1,5)]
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


setup=[A('(#$isa c1 #$Collection)',UV),A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa m2 #$Microtheory)',UV),A('(#$genlMt m2 m)',UV)]
setup+=[A('(#$isa i%d #$Individual)'%k,UV) for k in range(1,4)]
for k in range(1,5):
    setup+= [A('(#$isa p%d #$BinaryPredicate)'%k,UV),A('(#$arg1Isa p%d #$Thing)'%k,UV),A('(#$arg2Isa p%d #$Thing)'%k,UV)]
step('setup',*setup)
def B(q,props=''): return [Q(q,'m',props),Q(q,'m2',props),Q(q,'#$EverythingPSC',props)]
step('fact',A('(p1 i1 i2)','m'),A('(p1 i1 i3)','m'),A('(#$except (#$ist m (p1 i1 i2)))','m2'),*B('(p1 i1 ?X)'),*B('(p1 i1 i2)'),*B('(#$not (p1 i1 i2))'),*B('(#$except ?A)'),*B('(#$assertedSentence (p1 i1 i2))'),*B('(#$knownSentence (p1 i1 i2))'),U('(#$except (#$ist m (p1 i1 i2)))','m2'),*B('(p1 i1 ?X)'))
step('rule',A('(#$implies (p1 ?X ?Y) (p2 ?X ?Y))','m'),*B('(p2 i1 ?X)',D1),A('(#$except (#$ist m (#$implies (p1 ?X ?Y) (p2 ?X ?Y))))','m2'),*B('(p2 i1 ?X)',D1),U('(#$except (#$ist m (#$implies (p1 ?X ?Y) (p2 ?X ?Y))))','m2'),*B('(p2 i1 ?X)',D1))
step('forward',A('(#$implies (p1 ?X ?Y) (p3 ?X ?Y))','m',FW),*B('(p3 i1 ?X)'),A('(#$except (#$ist m (p3 i1 i2)))','m2'),*B('(p3 i1 ?X)'),A('(#$except (#$ist m (p1 i1 i3)))','m2'),*B('(p3 i1 ?X)'),*B('(p1 i1 ?X)'),*B('(p2 i1 ?X)',D1))
step('same',A('(p4 i1 i2)','m'),A('(#$except (#$ist m (p4 i1 i2)))','m'),*B('(p4 i1 ?X)'),A('(#$except (p4 i1 i2))','m2'),A('(#$except (#$ist m (p4 i2 i2)))','m2'),A('(p4 i1 i3)','m2'),A('(#$except (#$ist m2 (p4 i1 i3)))','m'),*B('(p4 i1 ?X)'))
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

import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='hierfam'
terms=[('c%d'%k,'ClycHfKind%d'%k) for k in range(1,5)]+[('i%d'%k,'ClycHfItem%d'%k) for k in range(1,5)]+[('m','ClycHfMt'),('m2','ClycHfLowMt'),('f1','ClycHfFn')]+[('p%d'%k,'clycHfPred%d'%k) for k in range(1,7)]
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


setup=[A('(#$isa c%d #$Collection)'%k,UV) for k in range(1,5)]+[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa m2 #$Microtheory)',UV),A('(#$genlMt m2 m)',UV)]
setup+=[A('(#$isa i%d #$Individual)'%k,UV) for k in range(1,5)]
for k in range(1,7):
    setup+= [A('(#$isa p%d #$BinaryPredicate)'%k,UV),A('(#$arg1Isa p%d #$Thing)'%k,UV),A('(#$arg2Isa p%d #$Thing)'%k,UV)]
step('setup',*setup)
P=lambda: [Q('(p1 ?X ?Y)'),Q('(p1 i1 i2)'),Q('(p1 i2 i1)'),Q('(#$not (p1 i1 i3))'),Q('(#$not (p1 i3 i1))')]
step('genlpreds',A('(p2 i1 i2)'),A('(#$genlPreds p2 p1)',UV),*P(),Q('(#$genlPreds p2 ?X)'),U('(#$genlPreds p2 p1)',UV),*P(),Q('(#$genlPreds p2 ?X)'),A('(#$genlPreds p2 p1)',UV),A('(#$genlPreds p1 p2)',UV),A('(p1 i3 i4)'),Q('(p2 ?X ?Y)'),Q('(p1 ?X ?Y)'),Q('(#$genlPreds p1 ?X)'),U('(#$genlPreds p1 p2)',UV),U('(#$genlPreds p2 p1)',UV),Q('(p2 ?X ?Y)'),Q('(p1 ?X ?Y)'),U('(p1 i3 i4)'),U('(p2 i1 i2)'))
step('inverse',A('(p3 i2 i1)'),A('(#$genlInverse p3 p1)',UV),*P(),Q('(#$genlInverse p3 ?X)'),U('(#$genlInverse p3 p1)',UV),*P(),Q('(#$genlInverse p3 ?X)'),U('(p3 i2 i1)'))
step('negpreds',A('(p4 i1 i3)'),A('(#$negationPreds p4 p1)',UV),*P(),Q('(#$negationPreds p4 ?X)'),Q('(#$negationPreds p1 ?X)'),A('(p1 i1 i3)'),U('(#$negationPreds p4 p1)',UV),*P(),Q('(#$negationPreds p1 ?X)'),A('(p1 i1 i3)'),U('(p1 i1 i3)'),A('(p5 i1 i3)'),A('(#$negationInverse p5 p1)',UV),*P(),Q('(#$negationInverse p1 ?X)'),U('(#$negationInverse p5 p1)',UV),*P(),Q('(#$negationInverse p1 ?X)'))
I=lambda: [Q('(#$isa i1 ?X)'),Q('(#$isa ?X c1)'),Q('(#$genls c2 ?X)'),Q('(#$genls ?X c1)'),Q('(#$isa i1 c1)'),Q('(#$not (#$isa i1 c1))'),Q('(#$quotedIsa i2 ?X)')]
step('genls',A('(#$isa i1 c2)'),A('(#$genls c2 c1)',UV),A('(#$quotedIsa i2 c2)'),*I(),U('(#$genls c2 c1)',UV),*I(),A('(#$genls c2 c3)',UV),A('(#$genls c3 c1)',UV),*I(),U('(#$genls c3 c1)',UV),*I(),A('(#$genls c3 c1)',UV),'(cyc-kill *c3*)','(csetq *c3* (cyc-create-new-ephemeral "ClycHfKind3"))',*I(),U('(#$isa i1 c2)'),*I())
M=lambda: [Q('(p6 ?X ?Y)','m'),Q('(p6 ?X ?Y)','m2'),Q('(#$genlMt m2 ?X)','m2'),Q('(#$ist ?M (p6 i1 i2))','m2')]
step('genlmt',A('(p6 i1 i2)','m'),A('(p6 i3 i4)','m2'),*M(),U('(#$genlMt m2 m)',UV),*M(),A('(#$genlMt m2 m)',UV),*M(),A('(#$genlMt m m2)',UV),*M(),U('(#$genlMt m m2)',UV),*M())
F=lambda: [Q('(#$isa (f1 i1) ?X)'),Q('(#$isa (f1 i1) c1)'),Q('(#$isa ?X c1)'),Q('(#$genls (f1 i1) ?X)'),Q('(#$admittedArgument (f1 i1) 1 p6)'),Q('(#$resultIsa f1 ?X)')]
step('result',A('(#$isa f1 #$UnaryFunction)',UV),A('(#$isa f1 #$ReifiableFunction)',UV),A('(#$arg1Isa f1 #$Thing)',UV),A('(#$resultIsa f1 c1)',UV),A('(p6 (f1 i1) i2)','m'),*F(),U('(#$resultIsa f1 c1)',UV),*F(),A('(#$resultIsa f1 c4)',UV),*F(),A('(p6 (f1 i2) i2)','m'),Q('(#$isa ?X c4)'),Q('(#$isa (f1 i2) ?X)'),A('(#$arg1Isa p6 c4)',UV),Q('(p6 ?X ?Y)','m'),Q('(#$admittedSentence (p6 i1 i2))'),Q('(#$not (p6 i1 i2))'),A('(p6 i3 i3)','m'),A('(p6 (f1 i3) i3)','m'))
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

import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='inhfam'
terms=[('c%d'%k,'ClycIhKind%d'%k) for k in range(1,6)]+[('ct','ClycIhType')]+[('i%d'%k,'ClycIhItem%d'%k) for k in range(1,4)]+[('m','ClycIhMt'),('f1','ClycIhFnA'),('f2','ClycIhFnB')]+[('p%d'%k,'clycIhPred%d'%k) for k in range(1,7)]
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


setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV)]+[A('(#$isa c%d #$Collection)'%k,UV) for k in range(1,6)]
setup+=[A('(#$isa i%d #$Individual)'%k,UV) for k in range(1,4)]
for k in range(1,7):
    setup+= [A('(#$isa p%d #$BinaryPredicate)'%k,UV)]
setup+=[A('(#$disjointWith c1 c2)',UV),A('(#$isa i1 c1)',UV),A('(#$isa i2 c2)',UV)]
step('setup',*setup)
step('genlpreds',A('(#$arg1Isa p1 c1)',UV),A('(#$arg2Isa p1 c2)',UV),A('(#$genlPreds p2 p1)',UV),A('(p2 i1 i2)'),A('(p2 i2 i1)'),A('(p2 i3 i3)'),Q('(#$argIsa p2 ?N ?C)'),Q('(#$admittedSentence (p2 i2 i1))'),Q('(#$admittedSentence (p2 i3 i3))'),Q('(#$admittedSentence (p2 i1 i2))'),Q('(#$not (p2 i2 i1))'),Q('(p1 ?X ?Y)'),Q('(p2 ?X ?Y)'),A('(#$genlInverse p3 p1)',UV),A('(p3 i2 i1)'),A('(p3 i1 i2)'),Q('(p1 ?X ?Y)'),Q('(#$admittedSentence (p3 i1 i2))'),Q('(#$not (p3 i1 i2))'))
step('arity',A('(#$isa p4 #$TernaryPredicate)',UV),A('(#$genlPreds p4 p1)',UV),A('(#$genlPreds p1 p4)',UV),A('(#$genlInverse p4 p1)',UV),A('(#$negationPreds p4 p1)',UV),Q('(#$genlPreds p4 ?X)'),Q('(#$negationPreds p4 ?X)'),A('(#$isa p5 #$UnaryPredicate)',UV),A('(#$genlPreds p5 p5)',UV),A('(#$genlPreds p5 p1)',UV))
step('typegenls',A('(#$isa ct #$Collection)',UV),A('(#$genls ct #$Collection)',UV),A('(#$typeGenls ct c1)',UV),A('(#$isa c3 ct)',UV),Q('(#$genls c3 ?X)'),Q('(#$genls c3 c1)'),Q('(#$isa c3 ?X)'),A('(#$isa c2 ct)',UV),Q('(#$genls c2 c1)'),A('(#$isa i3 ct)',UV),A('(#$isa i3 c3)'),Q('(#$isa i3 c1)'),U('(#$isa c3 ct)',UV),Q('(#$genls c3 c1)'),Q('(#$isa i3 c1)'))
step('funcs',A('(#$isa f1 #$UnaryFunction)',UV),A('(#$isa f2 #$UnaryFunction)',UV),A('(#$arg1Isa f1 #$Thing)',UV),A('(#$arg1Isa f2 #$Thing)',UV),A('(#$resultIsa f1 c4)',UV),A('(#$genlFuncs f2 f1)',UV),A('(#$arg1Isa p6 #$Thing)',UV),A('(#$arg2Isa p6 c4)',UV),A('(p6 i1 (f1 i1))'),A('(p6 i1 (f2 i1))'),Q('(#$isa (f1 i1) c4)'),Q('(#$isa (f2 i1) c4)'),Q('(#$isa (f2 i1) ?X)'),Q('(#$resultIsa f2 ?X)'),Q('(#$genlFuncs f2 ?X)'),Q('(#$admittedArgument (f2 i1) 2 p6)'),Q('(p6 i1 ?X)'))
step('inter',A('(#$arg1Isa p5 #$Thing)',UV),A('(#$isa p5 #$BinaryPredicate)',UV),A('(#$genls c5 c1)',UV),A('(#$isa i3 c5)'),A('(#$arg1Isa p6 c1)',UV),Q('(#$admittedArgument i3 1 p6)'),Q('(#$admittedArgument i2 1 p6)'),Q('(#$admittedArgument i3 1 p1)'),Q('(#$admittedArgument c5 1 p1)'),A('(#$arg1Genl p6 c1)',UV),A('(p6 c5 (f1 i1))'),A('(p6 i3 (f1 i1))'),Q('(p6 ?X ?Y)'))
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

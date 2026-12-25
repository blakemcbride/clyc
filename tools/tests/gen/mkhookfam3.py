import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='hookfam3'
terms=[('c%d'%k,'ClycH3Kind%d'%k) for k in range(1,4)]+[('i%d'%k,'ClycH3Item%d'%k) for k in range(1,5)]+[('m','ClycH3Mt'),('mx','ClycH3SideMt'),('f1','ClycH3Fn'),('pv','clycH3Var')]+[('p%d'%k,'clycH3Pred%d'%k) for k in range(1,3)]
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


setup=[A('(#$isa c%d #$Collection)'%k,UV) for k in range(1,4)]+[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa mx #$Microtheory)',UV),A('(#$genlMt mx #$BaseKB)',UV)]
setup+=[A('(#$isa i%d #$Individual)'%k,UV) for k in range(1,5)]
for k in range(1,3):
    setup+= [A('(#$isa p%d #$BinaryPredicate)'%k,UV),A('(#$arg1Isa p%d #$Thing)'%k,UV),A('(#$arg2Isa p%d #$Thing)'%k,UV)]
setup+=[A('(#$genls c2 c1)',UV)]
step('setup',*setup)

def F(fn,*args): return "(fif (fboundp (quote %s)) (funcall (quote %s) %s) :nofn)"%(fn,fn,' '.join(emit(a) for a in args))
step('qisa',F('quoted-isa?','i1','c3','m'),A('(#$quotedIsa i1 c3)'),F('quoted-isa?','i1','c3','m'),Q('(#$quotedIsa i1 ?X)'),U('(#$quotedIsa i1 c3)'),F('quoted-isa?','i1','c3','m'),Q('(#$quotedIsa i1 c3)'),A('(#$quotedIsa i1 c2)'),F('quoted-isa?','i1','c1','m'),U('(#$quotedIsa i1 c2)'),F('quoted-isa?','i1','c1','m'),F('quoted-isa?','i1','c2','m'))
NQ=lambda: [Q('(#$not (#$quotedIsa i2 c3))'),Q('(#$not (#$quotedIsa i2 c1))'),Q('(#$not (#$quotedIsa i2 #$Individual))'),Q('(#$not (#$quotedIsa i2 #$CycLConstant))'),Q('(#$not (#$quotedIsa i2 #$CycLVariable))'),Q('(#$not (#$quotedIsa 5 c3))')]
step('nqisa',*NQ(),A('(#$quotedIsa i2 c3)'),*NQ(),U('(#$quotedIsa i2 c3)'),*NQ())
step('tdo',A('(#$termDependsOn i3 i4)',UV),U('(#$termDependsOn i3 i4)',UV),'(null (find-constant "ClycH3Item3"))',Q('(#$termDependsOn ?X i4)','#$EverythingPSC'))
I=lambda: [Q('(p1 i1 i2)','mx'),Q('(p1 ?X ?Y)','mx'),Q('(p1 i1 i2)','m'),Q('(#$ist mx (p1 i1 i2))'),Q('(#$ist ?M (p1 i1 i2))'),Q('(#$ist mx (p1 ?X ?Y))','#$BaseKB')]
step('ist',A('(#$ist mx (p1 i1 i2))'),*I(),U('(#$ist mx (p1 i1 i2))'),*I(),A('(p1 i1 i2)','mx'),U('(#$ist mx (p1 i1 i2))'),*I())
N1=lambda: [F('negation-pred?','p1','p2','m'),F('negation-inverse?','p1','p2','m'),Q('(#$not (p2 i2 i1))'),Q('(#$not (p2 i1 i2))')]
step('neg',*N1(),A('(#$negationPreds p1 p2)',UV),*N1(),U('(#$negationPreds p1 p2)',UV),A('(#$negationInverse p1 p2)',UV),*N1(),U('(#$negationInverse p1 p2)',UV),*N1())
D=lambda: [F('disjoint-with?','c2','c3','m'),F('disjoint-with?','c3','c1','m'),Q('(#$disjointWith c2 c3)'),Q('(#$not (#$isa i2 c3))')]
step('disj',A('(#$isa i2 c2)'),*D(),A('(#$disjointWith c1 c3)',UV),*D(),U('(#$disjointWith c1 c3)',UV),*D())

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

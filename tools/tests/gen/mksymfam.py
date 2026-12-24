import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='symfam'
terms=[('i%d'%k,'ClycSyItem%d'%k) for k in range(1,5)]+[('m','ClycSyMt')]+[('p%d'%k,'clycSyPred%d'%k) for k in range(1,7)]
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


setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV)]
setup+=[A('(#$isa i%d #$Individual)'%k,UV) for k in range(1,5)]
for k in range(1,7):
    setup+= [A('(#$isa p%d #$BinaryPredicate)'%k,UV),A('(#$arg1Isa p%d #$Individual)'%k,UV),A('(#$arg2Isa p%d #$Individual)'%k,UV)]
step('setup',*setup)
def V(p): return [Q('(%s ?X ?Y)'%p),Q('(%s i2 i1)'%p),Q('(%s i1 i1)'%p),Q('(%s i1 i3)'%p),Q('(#$not (%s i2 i1))'%p),Q('(#$not (%s i1 i1))'%p),Q('(#$not (%s i3 i1))'%p),Q('(%s i1 ?X)'%p),Q('(%s ?X i1)'%p)]
step('symmetric',A('(p1 i1 i2)'),A('(p1 i2 i3)'),*V('p1'),A('(#$isa p1 #$SymmetricBinaryPredicate)',UV),*V('p1'),U('(#$isa p1 #$SymmetricBinaryPredicate)',UV),*V('p1'))
step('asymmetric',A('(p2 i1 i2)'),A('(p2 i2 i3)'),A('(#$isa p2 #$AsymmetricBinaryPredicate)',UV),*V('p2'),A('(p2 i2 i1)'),A('(p2 i1 i1)'),U('(#$isa p2 #$AsymmetricBinaryPredicate)',UV),*V('p2'),A('(p2 i2 i1)'),A('(#$isa p2 #$AsymmetricBinaryPredicate)',UV),*V('p2'))
step('transitive',A('(p3 i1 i2)'),A('(p3 i2 i3)'),A('(p3 i3 i4)'),A('(#$isa p3 #$TransitiveBinaryPredicate)',UV),*V('p3'),Q('(p3 i1 i4)'),U('(p3 i2 i3)'),*V('p3'),A('(p3 i2 i3)'),U('(#$isa p3 #$TransitiveBinaryPredicate)',UV),*V('p3'),Q('(p3 i1 i4)'))
step('reflexive',A('(p4 i1 i2)'),A('(#$isa p4 #$ReflexiveBinaryPredicate)',UV),*V('p4'),Q('(p4 i4 i4)'),Q('(p4 m m)'),U('(#$isa p4 #$ReflexiveBinaryPredicate)',UV),*V('p4'),A('(#$isa p5 #$IrreflexiveBinaryPredicate)',UV),A('(p5 i1 i1)'),A('(p5 i1 i2)'),*V('p5'),U('(#$isa p5 #$IrreflexiveBinaryPredicate)',UV),A('(p5 i1 i1)'),*V('p5'))
step('antisym',A('(#$isa p6 #$AntiSymmetricBinaryPredicate)',UV),A('(p6 i1 i2)'),A('(p6 i2 i1)'),A('(p6 i1 i1)'),*V('p6'),A('(#$isa p6 #$TransitiveBinaryPredicate)',UV),A('(#$isa p6 #$ReflexiveBinaryPredicate)',UV),A('(p6 i2 i3)'),*V('p6'),A('(#$isa p6 #$SymmetricBinaryPredicate)',UV),*V('p6'))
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

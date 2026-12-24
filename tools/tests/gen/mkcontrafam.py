import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='contrafam'
terms=[('i%d'%k,'ClycCoItem%d'%k) for k in range(1,5)]+[('m','ClycCoMt')]+[('p%d'%k,'clycCoPred%d'%k) for k in range(1,10)]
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
for k in range(1,10):
    setup+= [A('(#$isa p%d #$BinaryPredicate)'%k,UV),A('(#$arg1Isa p%d #$Thing)'%k,UV),A('(#$arg2Isa p%d #$Thing)'%k,UV)]
step('setup',*setup)
D2='(:max-transformation-depth 2)'
def N(q): return [Q(q,'m'),Q(q,'m',D1),Q(q,'m',D2)]
step('join',A('(#$implies (#$and (p1 ?X ?Y) (p2 ?Y ?Z)) (p3 ?X ?Z))'),A('(p1 i1 i2)'),A('(p2 i2 i3)'),A('(#$not (p3 i1 i4))'),A('(p2 i2 i4)'),A('(p1 i3 i2)'),*N('(p3 i1 ?X)'),*N('(#$not (p3 i1 ?X))'),*N('(#$not (p1 i1 i2))'),*N('(#$not (p2 i2 i4))'),*N('(#$not (p2 i2 ?X))'),*N('(#$not (p1 ?X i2))'),*N('(#$not (p3 i3 i4))'))
step('negante',A('(#$implies (#$and (p4 ?X ?Y) (#$not (p5 ?X ?Y))) (p6 ?X ?Y))'),A('(p4 i1 i2)'),A('(#$not (p5 i1 i2))'),A('(p4 i1 i3)'),A('(#$not (p6 i1 i3))'),A('(p4 i1 i4)'),*N('(p6 i1 ?X)'),*N('(p5 i1 ?X)'),*N('(p5 i1 i3)'),*N('(#$not (p4 i1 ?X))'),*N('(#$not (p6 i1 ?X))'))
step('disj',A('(#$implies (p7 ?X ?Y) (#$or (p8 ?X ?Y) (p9 ?X ?Y)))'),A('(p7 i1 i2)'),A('(#$not (p8 i1 i2))'),A('(p7 i1 i3)'),A('(#$not (p8 i2 i2))'),A('(#$not (p9 i2 i2))'),*N('(p9 i1 ?X)'),*N('(p8 i1 ?X)'),*N('(#$not (p7 i2 i2))'),*N('(#$not (p7 ?X ?Y))'),*N('(#$or (p8 i1 i3) (p9 i1 i3))'))
step('negconc',A('(#$implies (p1 ?X ?Y) (#$not (p4 ?Y ?X)))'),A('(p4 i4 i4)'),*N('(#$not (p4 i2 i1))'),*N('(#$not (p4 ?X i1))'),*N('(#$not (p1 i4 i4))'),*N('(#$not (p1 ?X i4))'),A('(#$equiv (p8 ?X ?Y) (p5 ?Y ?X))'),A('(p8 i3 i4)'),A('(#$not (p5 i1 i1))'),*N('(p5 i4 ?X)'),*N('(#$not (p8 i1 ?X))'),*N('(#$not (p5 i2 i1))'))
step('chain',A('(#$implies (p3 ?X ?Y) (p6 ?X ?Y))'),A('(#$implies (p6 ?X ?Y) (p9 ?X ?Y))'),A('(#$not (p9 i4 i4))'),*N('(#$not (p6 i4 i4))'),*N('(#$not (p3 i4 i4))'),*N('(#$not (p3 i4 ?X))'),*N('(p9 i1 ?X)'))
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

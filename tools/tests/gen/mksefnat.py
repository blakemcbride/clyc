import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='sefnat'
terms=[(n,'ClycSt'+n.capitalize()) for n in 'm a b c d t1 t2'.split()]+[('p%d'%k,'clycStPred%d'%k) for k in range(1,17)]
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
    if x.startswith('`'): return '(quote %s)'%x[1:]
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
D0='(:max-transformation-depth 0)'
def props(t,d=0): return '(quote (:return (:template %s) :max-transformation-depth %d))'%(t,d)
def R(q,t='?X',d=0,mt='m'): return '(sort (mapcar (function prin1-to-string) (new-cyc-query %s %s %s)) (function string<))'%(S(q),emit(mt),props(t,d))



setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV)]+[A('(#$isa %s #$Individual)'%c,UV) for c in 'a b c d'.split()]
for k in range(1,17): setup+=[A('(#$isa p%d #$BinaryPredicate)'%k,UV),A('(#$arg1Isa p%d #$Thing)'%k,UV),A('(#$arg2Isa p%d #$Thing)'%k,UV)]
step('setup',*setup)
def Y(q,d=0): return R(q,':y',d)
setup2=[]
for t_ in ('t1','t2'): setup2+=[A('(#$isa %s #$TernaryPredicate)'%t_,UV)]+[A('(#$arg%dIsa %s #$Thing)'%(k,t_),UV) for k in (1,2,3)]
step('setup2',*setup2)
J='(#$JuvenileFn #$Dog)'
S2='(#$TheSet 1 2)'
def case(p,fixed,argn):
    # the single-entry place holds b; c is tried there; FIXED fills the other place
    f=(lambda v: '(%s %s %s)'%(p,fixed,v)) if argn==2 else (lambda v: '(%s %s %s)'%(p,v,fixed))
    return [A(f('b')),Y('(#$not %s)'%f('c')),A(f('c')),Y(f('c'))]
step('b2',A('(#$arg2Format p1 #$SingleEntry)',UV),*case('p1','a',2),*case('p1',J,2),*case('p1','5',2),*case('p1','"s"',2),*case('p1',S2,2))
step('b1',A('(#$arg1Format p2 #$SingleEntry)',UV),*case('p2','a',1),*case('p2',J,1),*case('p2','5',1),*case('p2','"s"',1),*case('p2',S2,1))
def case3(t_,f1,f3):
    f=lambda v: '(%s %s %s %s)'%(t_,f1,v,f3)
    return [A(f('b')),Y('(#$not %s)'%f('c')),A(f('c')),Y(f('c'))]
step('t2',A('(#$singleEntryFormatInArgs t1 2)',UV),*case3('t1','a','d'),*case3('t1',J,'d'),*case3('t1','a','5'),*case3('t1','a',J),*case3('t1','d',S2),*case3('t1','d','"s"'))
# the value itself a function term
step('val',A('(#$arg2Format p3 #$SingleEntry)',UV),A('(p3 a %s)'%J),Y('(#$not (p3 a b))'),Y('(#$not (p3 a (#$JuvenileFn #$Cat)))'),A('(p3 d b)'),Y('(#$not (p3 d %s))'%J),Y('(#$not (p3 d %s))'%S2),A('(p3 d %s)'%J))

step('kill',*['(cyc-kill *%s*)'%v_ for v_,_ in terms])
creates=['(csetq *%s* (cyc-create-new-ephemeral "%s"))'%t for t in terms]
body=creates+steps
open(T+name+'-steps.txt','w').write('\n'.join(body)+'\n')
hdr=['(in-package :clyc)',';; The same steps as %s-server.subl, both made from %s-steps.txt. Compare the (:TAG ...) lines.'%(name,name),
'(setf *inference-debug?* nil *print-circle* nil *print-pretty* nil *read-default-float-format* (quote double-float))',
"(defmacro pr (form) `(handler-case (print ,form) (error (e) (print (list :error ',(second form) (remove #\\Newline (princ-to-string e)))))))",
' '.join('(defvar *%s* nil)'%v for v,_ in terms)]
open(T+name+'-clyc.lisp','w').write('\n'.join(hdr+body)+'\n')
open(T+name+'-server.subl','w').write('\n'.join(l.replace('(pr ','(print ',1) if l.startswith('(pr ') else l for l in body)+'\n(halt-cyc-image)\n')

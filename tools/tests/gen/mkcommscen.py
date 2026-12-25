import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='commscen'
terms=[(n,'ClycCm'+n.capitalize()) for n in 'm a b c d xx'.split()]+[(n,'ClycCm'+n[0].upper()+n[1:]) for n in 'cfFn tfFn vfFn pfFn'.split()]+[(n,'clycCm'+n[0].upper()+n[1:]) for n in 'pc pa pr pv pn own sx'.split()]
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




setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV)]+[A('(#$isa %s #$Individual)'%c,UV) for c in 'a b c d xx'.split()]
setup+=[A('(#$isa pc #$TernaryPredicate)',UV),A('(#$isa pc #$CommutativeRelation)',UV),A('(#$isa pa #$TernaryPredicate)',UV),A('(#$isa pa #$PartiallyCommutativePredicate)',UV),A('(#$commutativeInArgs pa 1 2)',UV),
 A('(#$isa pr #$QuaternaryPredicate)',UV),A('(#$isa pr #$PartiallyCommutativePredicate)',UV),A('(#$commutativeInArgsAndRest pr 2)',UV),A('(#$isa pv #$Predicate)',UV),A('(#$isa pv #$VariableArityRelation)',UV),A('(#$isa pv #$CommutativeRelation)',UV),A('(#$arityMin pv 2)',UV),
 A('(#$isa pn #$TernaryPredicate)',UV),A('(#$isa own #$BinaryPredicate)',UV),A('(#$isa sx #$BinaryPredicate)',UV)]
for p_ in 'pc pa pr pv pn own sx'.split(): setup+=[A('(#$argsIsa %s #$Thing)'%p_,UV)]
setup+=[A('(#$isa cfFn #$BinaryFunction)',UV),A('(#$isa cfFn #$CommutativeRelation)',UV),A('(#$isa tfFn #$TernaryFunction)',UV),A('(#$isa vfFn #$VariableArityFunction)',UV),A('(#$isa vfFn #$CommutativeRelation)',UV),A('(#$arityMin vfFn 1)',UV),
 A('(#$isa pfFn #$TernaryFunction)',UV),A('(#$isa pfFn #$PartiallyCommutativeRelation)',UV),A('(#$commutativeInArgs pfFn 2 3)',UV)]
for f_ in 'cfFn tfFn vfFn pfFn'.split(): setup+=[A('(#$isa %s #$ReifiableFunction)'%f_,UV),A('(#$argsIsa %s #$Thing)'%f_,UV),A('(#$resultIsa %s #$Individual)'%f_,UV)]
step('setup',*setup)
def Y(q,d=0): return R(q,':y',d)
def CNT(q,d=0): return '(length (new-cyc-query %s *m* (quote (:max-transformation-depth %d))))'%(S(q),d)
step('pc',A('(pc a b c)'),*[Y('(pc %s)'%x) for x in ('a b c','c b a','b a c','a c b','a b d','a a b')],CNT('(pc ?X ?Y ?Z)'),CNT('(pc a ?Y ?Z)'),CNT('(pc ?X a ?Z)'),CNT('(pc c ?Y a)'),A('(pc c a b)'),CNT('(pc ?X ?Y ?Z)'),U('(pc b c a)'),CNT('(pc ?X ?Y ?Z)'),Y('(pc a b c)'))
step('pa',A('(pa a b c)'),*[Y('(pa %s)'%x) for x in ('a b c','b a c','a c b','c b a')],CNT('(pa ?X ?Y c)'),CNT('(pa ?X ?Y ?Z)'),CNT('(pa b ?Y ?Z)'),U('(pa b a c)'),Y('(pa a b c)'))
step('pr',A('(pr a b c d)'),*[Y('(pr %s)'%x) for x in ('a b c d','a d c b','a c b d','b a c d','d c b a')],CNT('(pr a ?X ?Y ?Z)'),CNT('(pr ?W b ?Y ?Z)'))
step('pv',A('(pv a b c)'),A('(pv a b)'),*[Y('(pv %s)'%x) for x in ('c a b','b a','a c','a b c d','c b a')],CNT('(pv ?X ?Y ?Z)'),CNT('(pv ?X ?Y)'))
step('pn',A('(pn a b c)'),*[Y('(pn %s)'%x) for x in ('a b c','b a c','c b a')],CNT('(pn ?X ?Y ?Z)'))
step('cf',A('(own xx (cfFn a b))'),*[Y(q) for q in ('(own xx (cfFn b a))','(own xx (cfFn a b))','(#$equals (cfFn a b) (cfFn b a))','(#$equals (cfFn a b) (cfFn a c))')],CNT('(own xx ?F)'),CNT('(#$termOfUnit ?N (cfFn b a))'),A('(own a (cfFn b a))'),CNT('(own ?X (cfFn a b))'),
 A('(own xx (tfFn a b c))'),Y('(own xx (tfFn c b a))'),Y('(own xx (tfFn a b c))'),A('(own xx (vfFn a b c))'),Y('(own xx (vfFn c a b))'),Y('(own xx (vfFn a b))'),A('(own xx (pfFn a b c))'),Y('(own xx (pfFn a c b))'),Y('(own xx (pfFn b a c))'),CNT('(own xx ?F)'))
step('rule',A('(#$implies (pc ?X ?Y ?Z) (sx ?X ?Z))','m',FW),CNT('(sx ?X ?Y)'),A('(pc d d a)'),CNT('(sx ?X ?Y)'),A('(#$implies (pa ?X ?Y ?Z) (own ?X ?Z))'),CNT('(own ?X c)',1),Y('(own b c)',1),Y('(own a c)',1),Y('(own c a)',1))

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

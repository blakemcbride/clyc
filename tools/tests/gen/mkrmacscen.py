import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='rmacscen'
terms=[(n,'ClycRm'+n.capitalize()) for n in 'm c1 c2 c3 c4 c5 c6 a b c d t1'.split()]+[('p%d'%k,'clycRmPred%d'%k) for k in range(1,17)]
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



setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV)]+[A('(#$isa %s #$Collection)'%c,UV) for c in 'c1 c2 c3 c4 c5 c6'.split()]+[A('(#$isa %s #$Individual)'%c,UV) for c in 'a b c d'.split()]
for k in range(1,17): setup+=[A('(#$isa p%d #$BinaryPredicate)'%k,UV),A('(#$arg1Isa p%d #$Thing)'%k,UV),A('(#$arg2Isa p%d #$Thing)'%k,UV)]
setup+=[A('(#$isa t1 #$TernaryPredicate)',UV)]+[A('(#$arg%dIsa t1 #$Thing)'%k,UV) for k in (1,2,3)]
step('setup',*setup)
def N2(p,mt='m',d=0): return R('(%s ?X ?Y)'%p,'(?X ?Y)',d,mt)
step('pint',A('(#$predicateIntersection p1 p2 p3)'),A('(p2 a b)'),A('(p3 a b)'),A('(p2 c d)'),N2('p1'),N2('p1','m',1),R('(#$genlPreds p1 ?X)'),A('(p1 b c)'),N2('p2'),N2('p2','m',1),N2('p3','m',1))
step('puni',A('(#$predicateUnion p4 p5 p6)'),A('(p5 a b)'),A('(p6 c d)'),N2('p4'),N2('p4','m',1),R('(#$genlPreds ?X p4)'),A('(p4 b c)'),N2('p5','m',1))
step('cva',A('(#$conservativeViaArg p7 p8 2)'),A('(p7 a b)'),A('(p8 b c)'),A('(p8 d a)'),N2('p7'),N2('p7','m',1),R('(#$transitiveViaArg p7 ?P ?N)','(?P ?N)',1))
step('cint',A('(#$collectionIntersection2 c1 c2 c3)'),A('(#$isa a c2)'),A('(#$isa a c3)'),A('(#$isa b c2)'),R('(#$isa ?X c1)'),R('(#$isa ?X c1)','?X',1),R('(#$genls c1 c2)',':y'),R('(#$genls c1 c2)',':y',1),A('(#$isa c c1)'),R('(#$isa ?X c3)'),R('(#$isa ?X c3)','?X',1))
step('icond',A('(#$interArgCondIsa1-2 p9 c4 c5 c6)'),A('(#$isa a c4)'),A('(#$isa b c5)'),A('(p9 a b)'),A('(p9 a c)'),A('(p9 d b)'),R('(#$isa ?X c6)'),R('(#$isa ?X c6)','?X',1),A('(#$isa d c5)'),A('(p9 a d)'),R('(#$isa ?X c6)','?X',1))
step('iai13',A('(#$interArgIsa1-3 t1 c4 c2)'),A('(t1 a c d)'),A('(t1 a c b)'),A('(t1 c c d)'),R('(t1 ?X ?Y ?Z)','(?X ?Y ?Z)'),A('(#$interArgIsa2-1 p10 c5 c4)'),A('(p10 c b)'),A('(p10 a b)'),A('(p10 c a)'),N2('p10'))
step('evel',A('(p11 a (#$PlusFn 1 2))'),R('(p11 a ?X)'),A('(#$evaluateAtEL #$PlusFn)'),A('(p11 b (#$PlusFn 1 2))'),R('(p11 b ?X)'),R('(p11 b 3)',':y'))
step('cvai',A('(#$conservativeViaArgInverse p12 p13 1)'),A('(p12 a b)'),A('(p13 c a)'),A('(p13 a d)'),N2('p12','m',1),A('(#$transitiveViaArgWRTTypes p14 #$genls 2 c2 c3)'),R('(#$transitiveViaArg p14 ?P ?N)','(?P ?N)',1))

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

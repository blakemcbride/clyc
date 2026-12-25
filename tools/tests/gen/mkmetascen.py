import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='metascen'
terms=[(n,'ClycMe'+n.capitalize()) for n in 'm m2 m3 mx c1 c2 c3 a b c'.split()]+[('p%d'%k,'clycMePred%d'%k) for k in range(1,10)]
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

E='#$EverythingPSC'
setup=[A('(#$isa %s #$Microtheory)'%x,UV) for x in 'm m2 m3 mx'.split()]+[A('(#$genlMt %s #$BaseKB)'%x,UV) for x in 'm m2 m3 mx'.split()]+[A('(#$genlMt m m3)',UV)]
setup+=[A('(#$isa %s #$Collection)'%c,UV) for c in 'c1 c2 c3'.split()]+[A('(#$isa %s #$Individual)'%c,UV) for c in 'a b c'.split()]
for k in range(1,10): setup+=[A('(#$isa p%d #$BinaryPredicate)'%k,UV),A('(#$arg1Isa p%d #$Thing)'%k,UV),A('(#$arg2Isa p%d #$Thing)'%k,UV)]
step('setup',*setup)
def W(q,mt='m'): return R(q,':y',0,mt)
step('na',A('(#$notAssertible p1)',UV),A('(p1 a b)'),Q('(p1 a b)'),W('(#$admittedSentence (p1 a b))'),A('(#$notAssertibleCollection c1)',UV),A('(#$isa a c1)'),Q('(#$isa a c1)'),A('(#$genls c2 c1)',UV),A('(#$isa a c2)'),Q('(#$isa a c1)'),A('(#$notAssertibleMt mx)',UV),A('(p2 a b)','mx'),Q('(p2 a b)','mx'),U('(#$notAssertible p1)',UV),A('(p1 a b)'),Q('(p1 a b)'),A('(#$implies (p2 ?X ?Y) (p1 ?X ?Y))','m',FW),A('(#$notAssertible p1)',UV),A('(p2 b c)'),Q('(p1 b c)'))
step('decon',A('(p3 a b)'),Q('(p3 a b)','m2'),A('(#$decontextualizedPredicate p3)',UV),Q('(p3 a b)','m2'),Q('(p3 a b)','#$BaseKB'),A('(p3 b c)'),Q('(p3 b c)','m2'),R('(#$ist ?M (p3 b c))','?M',0,E),A('(#$decontextualizedCollection c3)',UV),A('(#$isa b c3)'),Q('(#$isa b c3)','m2'),Q('(#$isa ?X c3)','m2'),U('(#$decontextualizedPredicate p3)',UV),Q('(p3 a b)','m2'))
step('conv',A('(#$predicateConventionMt p4 m2)',UV),A('(p4 a b)'),Q('(p4 a b)'),Q('(p4 a b)','m2'),R('(#$ist ?M (p4 a b))','?M',0,E),A('(p4 b c)','m2'),R('(#$ist ?M (p4 b c))','?M',0,E),A('(#$collectionConventionMt c2 m2)',UV),A('(#$isa c c2)'),R('(#$ist ?M (#$isa c c2))','?M',0,E))
step('exc',A('(p5 a b)','m3'),Q('(p5 a b)'),A('(#$exceptMt m3)'),Q('(p5 a b)'),Q('(p5 ?X ?Y)'),Q('(p5 a b)','m3'),U('(#$exceptMt m3)'),Q('(p5 a b)'))
RQ=lambda: [R('(p7 ?X ?Y)','(?X ?Y)',1),R('(p7 a b)',':y',1),R('(p7 ?X ?Y)','(?X ?Y)',0)]
RU='(#$implies (p6 ?X ?Y) (p7 ?X ?Y))'
step('rel',A(RU),A('(p6 a b)'),*RQ(),A('(#$irrelevantAssertion %s)'%RU),*RQ(),U('(#$irrelevantAssertion %s)'%RU),A('(#$highlyRelevantAssertion %s)'%RU),*RQ(),A('(#$assertionUtility %s 0)'%RU),*RQ(),A('(#$backchainForbidden p7)',UV),*RQ(),U('(#$backchainForbidden p7)',UV),*RQ())
step('colx',A('(#$collectionExpansion c3 (p8 :ARG1 a))',UV),A('(p8 c a)'),Q('(#$isa c c3)'),Q('(#$isa ?X c3)'),Q('(#$isa b c3)'),A('(#$isa a c3)'),Q('(p8 a a)'),Q('(p8 ?X a)'))
step('sent',W('(#$sentenceEquiv (#$and (p6 a b) (p6 b a)) (#$and (p6 b a) (p6 a b)))'),W('(#$sentenceEquiv (p6 a b) (p6 b a))'),W('(#$sentenceEquiv (p6 a b) (p6 a b))'),W('(#$sentenceImplies (p6 a b) (p6 a b))'),R('(#$sentenceImplies (p6 a b) (p7 a b))',':y',1),W('(#$sentenceImplies (#$and (p6 a b) (p6 b a)) (p6 a b))'),W('(#$sentenceEquiv (#$not (#$not (p6 a b))) (p6 a b))'),W('(#$sentenceEquiv (#$implies (p6 a b) (p7 a b)) (#$or (#$not (p6 a b)) (p7 a b)))'))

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

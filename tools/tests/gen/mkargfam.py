import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='argfam'
terms=[('c%d'%k,'ClycAfKind%d'%k) for k in range(1,9)]+[('i%d'%k,'ClycAfItem%d'%k) for k in range(1,5)]+[('m','ClycAfMt'),('pv','clycAfVar'),('pr','clycAfRest'),('p3','clycAfInter'),('p4','clycAfPlain'),('p5','clycAfGenl')]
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


setup=[A('(#$isa c%d #$Collection)'%k,UV) for k in range(1,9)]+[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV)]
setup+=[A('(#$isa i%d #$Individual)'%k,UV) for k in range(1,5)]
setup+=[A('(#$disjointWith c1 c2)',UV),A('(#$isa i1 c1)','m'),A('(#$isa i2 c1)','m'),A('(#$isa i3 c2)','m')]
step('setup',*setup)
step('vararity',A('(#$isa pv #$Predicate)',UV),A('(#$isa pv #$VariableArityRelation)',UV),A('(#$arityMin pv 1)',UV),A('(#$arityMax pv 3)',UV),A('(#$argsIsa pv c1)',UV),
 A('(pv i1)'),A('(pv i1 i2)'),A('(pv i1 i2 i1)'),A('(pv i1 i2 i1 i2)'),A('(pv)'),A('(pv i3)'),A('(pv i1 i3)'),A('(pv i4)'),
 Q('(pv ?X)'),Q('(pv ?X ?Y)'),Q('(pv ?X ?Y ?Z)'),Q('(#$not (pv i3))'),Q('(#$not (pv i1 i3))'),Q('(#$admittedSentence (pv i1 i2 i1 i2))'),Q('(#$admittedArgument i3 2 pv)'),Q('(#$admittedArgument i2 7 pv)'),Q('(#$argsIsa pv ?X)'),Q('(#$argIsa pv 2 ?X)'),Q('(#$arity pv ?X)'))
step('rest',A('(#$isa pr #$Predicate)',UV),A('(#$isa pr #$VariableArityRelation)',UV),A('(#$arityMin pr 2)',UV),A('(#$arg1Isa pr c2)',UV),A('(#$argAndRestIsa pr 2 c1)',UV),
 A('(pr i3 i1)'),A('(pr i3 i1 i2)'),A('(pr i3 i1 i3)'),A('(pr i1 i1)'),A('(pr i3)'),A('(pr i3 i3)'),
 Q('(pr ?X ?Y)'),Q('(pr ?X ?Y ?Z)'),Q('(#$argIsa pr 3 ?X)'),Q('(#$argAndRestIsa pr ?N ?X)'),Q('(#$admittedArgument i3 4 pr)'),Q('(#$admittedArgument i1 4 pr)'))
step('inter',A('(#$isa p3 #$BinaryPredicate)',UV),A('(#$arg1Isa p3 #$Thing)',UV),A('(#$arg2Isa p3 #$Thing)',UV),A('(#$interArgIsa1-2 p3 c1 c3)',UV),A('(#$isa i4 c3)','m'),
 A('(p3 i1 i4)'),A('(p3 i1 i3)'),A('(p3 i3 i3)'),A('(p3 i1 i2)'),A('(p3 i1 c5)'),Q('(p3 ?X ?Y)'),Q('(#$not (p3 i1 i3))'),Q('(#$not (p3 i1 i2))'),Q('(#$admittedSentence (p3 i1 i3))'),Q('(#$admittedSentence (p3 i1 i2))'),Q('(#$admittedSentence (p3 i3 i2))'),Q('(#$interArgIsa1-2 p3 ?X ?Y)'),A('(#$disjointWith c3 c2)',UV),Q('(#$admittedSentence (p3 i1 i3))'),Q('(#$admittedSentence (p3 i2 i3))'),Q('(#$admittedSentence (p3 i2 i4))'),A('(p3 i2 i3)'),A('(p3 i2 i4)'),Q('(#$not (p3 i2 i3))'),Q('(p3 ?X ?Y)'))
step('arity',A('(#$isa p4 #$BinaryPredicate)',UV),A('(p4 i1)'),A('(p4 i1 i2 i3)'),A('(p4 i1 i2)'),A('(p4 i1 "abc")'),A('(p4 i1 5)'),A('(p4 c1 c2)'),A('(p4 m #$isa)'),Q('(p4 ?X ?Y)'),Q('(#$admittedSentence (p4 i1))'),Q('(#$not (p4 i1))'),Q('(#$arity p4 ?X)'),Q('(#$argIsa p4 1 ?X)'),
 A('(#$isa p5 #$BinaryPredicate)',UV),A('(#$arg1Genl p5 c1)',UV),A('(#$arg2Isa p5 #$Thing)',UV),A('(#$genls c4 c1)',UV),A('(p5 c4 i1)'),A('(p5 c1 i1)'),A('(p5 c2 i1)'),A('(p5 c6 i1)'),A('(p5 i1 i1)'),Q('(p5 ?X ?Y)'),Q('(#$admittedArgument c6 1 p5)'),Q('(#$admittedArgument i1 1 p5)'),Q('(#$not (p5 i1 i1))'),Q('(#$not (p5 c2 i1))'))
step('disj',A('(#$isa i1 c2)'),A('(#$isa i4 c1)'),A('(#$isa i4 c2)'),Q('(#$isa i4 ?X)'),Q('(#$not (#$isa i1 c2))'),Q('(#$not (#$isa i4 c2))'),Q('(#$disjointWith c1 ?X)'),Q('(#$disjointWith c4 c2)'),Q('(#$not (#$disjointWith c1 c2))'),Q('(#$not (#$disjointWith c1 c5))'),
 U('(#$disjointWith c1 c2)',UV),A('(#$isa i1 c2)'),Q('(#$isa i1 ?X)'),Q('(#$disjointWith c1 c2)'),A('(#$disjointWith c1 c2)',UV),Q('(#$disjointWith c1 c2)'),Q('(#$isa i1 ?X)'),Q('(#$not (#$isa i2 c2))'),A('(#$disjointWith c7 c7)',UV),A('(#$disjointWith c1 c4)',UV),A('(#$genls c5 c1)',UV),A('(#$genls c5 c2)',UV),Q('(#$genls c5 ?X)'),Q('(#$isa ?X c5)'),A('(#$isa i2 c5)'))
step('cycle',A('(#$genls c6 c7)',UV),A('(#$genls c7 c6)',UV),A('(#$isa i3 c6)'),Q('(#$isa i3 ?X)'),Q('(#$genls c6 ?X)'),Q('(#$genls ?X c6)'),Q('(#$nearestGenls c6 ?X)'),Q('(#$not (#$genls c6 c7))'),Q('(#$coExtensional c6 ?X)'),Q('(#$isa ?X c7)'),A('(#$coExtensional c8 c3)',UV),Q('(#$isa i4 ?X)'),Q('(#$genls c8 ?X)'),Q('(#$isa ?X c8)'),Q('(#$coExtensional c8 ?X)'),Q('(#$coExtensional c3 ?X)'),U('(#$genls c7 c6)',UV),Q('(#$genls ?X c6)'),Q('(#$isa i3 ?X)'))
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

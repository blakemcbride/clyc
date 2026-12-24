import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='hookfam'
terms=[('c%d'%k,'ClycHkKind%d'%k) for k in range(1,4)]+[('i%d'%k,'ClycHkItem%d'%k) for k in range(1,5)]+[('m','ClycHkMt'),('mx','ClycHkSideMt'),('f1','ClycHkFn'),('pv','clycHkVar')]+[('p%d'%k,'clycHkPred%d'%k) for k in range(1,3)]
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
E=lambda: [Q('(#$isa i1 c1)'),Q('(#$isa i1 ?X)'),Q('(#$elementOf i1 ?X)'),Q('(#$isa ?X c1)'),Q('(#$elementOf ?X c1)')]
step('elementof',A('(#$elementOf i1 c2)'),*E(),U('(#$elementOf i1 c2)'),*E(),A('(#$elementOf i1 (#$TheSet i1 i2))'),Q('(#$elementOf i1 ?X)'))
G=lambda: [Q('(#$genls (f1 c2) (f1 c1))'),Q('(#$genls (f1 c2) ?X)'),Q('(#$genls ?X (f1 c1))'),Q('(#$isa (f1 c2) ?X)')]
step('pgia',A('(#$isa f1 #$UnaryFunction)',UV),A('(#$isa f1 #$CollectionDenotingFunction)',UV),A('(#$isa f1 #$ReifiableFunction)',UV),A('(#$arg1Isa f1 #$Collection)',UV),A('(#$resultIsa f1 #$Collection)',UV),A('(p1 (f1 c1) (f1 c2))'),*G(),A('(#$preservesGenlsInArg f1 1)',UV),*G(),U('(#$preservesGenlsInArg f1 1)',UV),*G())
step('maxarity',A('(#$isa pv #$Predicate)',UV),A('(#$isa pv #$VariableArityRelation)',UV),A('(#$arityMin pv 1)',UV),A('(#$arityMax pv 2)',UV),A('(#$argsIsa pv #$Thing)',UV),A('(pv i1 i2 i3)'),U('(#$arityMax pv 2)',UV),A('(#$arityMax pv 3)',UV),A('(pv i1 i2 i3)'),Q('(pv ?X ?Y ?Z)'),A('(pv i1 i2 i3 i4)'),U('(#$arityMin pv 1)',UV),A('(#$arityMin pv 3)',UV),A('(pv i1)'),Q('(#$admittedSentence (pv i1 i2))'),Q('(#$arityMax pv ?X)'),Q('(#$arityMin pv ?X)'))
step('quoted',A('(#$quotedIsa i1 c3)'),Q('(#$quotedIsa i1 ?X)'),Q('(#$quotedIsa ?X c3)'),U('(#$quotedIsa i1 c3)'),Q('(#$quotedIsa i1 ?X)'),Q('(#$quotedIsa ?X c3)'),Q('(#$not (#$quotedIsa i1 c3))'))
R=lambda: [Q('(p2 i2 ?X)'),Q('(p2 i2 i4)'),Q('(p2 ?X i4)'),Q('(#$not (p2 i3 i4))')]
step('relall',A('(#$isa i2 c2)'),A('(#$relationAllInstance p2 c1 i4)'),*R(),U('(#$relationAllInstance p2 c1 i4)'),*R(),A('(#$relationInstanceAll p2 i4 c1)'),Q('(p2 i4 ?X)'),Q('(p2 i4 i2)'),U('(#$relationInstanceAll p2 i4 c1)'),Q('(p2 i4 ?X)'))
T2=lambda: [Q('(p1 i1 c1)'),Q('(p1 i1 ?X)'),Q('(p1 ?X c1)')]
step('tva',A('(p1 i1 c2)'),A('(#$transitiveViaArg p1 #$genls 2)',UV),*T2(),U('(#$transitiveViaArg p1 #$genls 2)',UV),*T2(),A('(#$transitiveViaArgInverse p1 #$genls 2)',UV),A('(p1 i2 c1)'),Q('(p1 i2 c2)'),Q('(p1 i2 ?X)'),U('(#$transitiveViaArgInverse p1 #$genls 2)',UV),Q('(p1 i2 c2)'))
step('depends',A('(#$termDependsOn i3 i4)',UV),A('(#$definingMt i2 mx)',UV),Q('(#$termDependsOn ?X i4)','#$EverythingPSC'),'(cyc-kill *i4*)','(null (find-constant "ClycHkItem3"))','(cyc-kill *mx*)','(null (find-constant "ClycHkItem2"))','(csetq *i4* (cyc-create-new-ephemeral "ClycHkItem4"))','(csetq *mx* (cyc-create-new-ephemeral "ClycHkSideMt"))','(null (csetq *i3* (cyc-create-new-ephemeral "ClycHkItem3")))','(null (csetq *i2* (cyc-create-new-ephemeral "ClycHkItem2")))')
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

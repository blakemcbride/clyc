import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='ctlfam'
terms=[('c1','ClycCtKind1'),('c2','ClycCtKind2')]+[('i%d'%k,'ClycCtItem%d'%k) for k in range(1,4)]+[('m','ClycCtMt'),('m2','ClycCtLowMt'),('m3','ClycCtSideMt')]+[('p%d'%k,'clycCtPred%d'%k) for k in range(1,8)]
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


setup=[A('(#$isa c1 #$Collection)',UV),A('(#$isa c2 #$Collection)',UV),A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa m2 #$Microtheory)',UV),A('(#$genlMt m2 m)',UV),A('(#$isa m3 #$Microtheory)',UV),A('(#$genlMt m3 #$BaseKB)',UV)]
setup+=[A('(#$isa i%d #$Individual)'%k,UV) for k in range(1,4)]
for k in range(1,8):
    setup+= [A('(#$isa p%d #$BinaryPredicate)'%k,UV),A('(#$arg1Isa p%d #$Thing)'%k,UV),A('(#$arg2Isa p%d #$Thing)'%k,UV)]
step('setup',*setup)
def B(q,props=''): return [Q(q,'m',props),Q(q,'m2',props),Q(q,'#$BaseKB',props),Q(q,'#$EverythingPSC',props)]
step('exceptmt',A('(p1 i1 i2)','m'),A('(p1 i1 i3)','m2'),A('(#$implies (p1 ?X ?Y) (p2 ?X ?Y))','m'),A('(#$exceptMt m)','m2'),*B('(p1 i1 ?X)'),*B('(p2 i1 ?X)',D1),*B('(#$isa i1 ?X)'),U('(#$exceptMt m)','m2'),*B('(p1 i1 ?X)'))
step('notassertible',A('(#$notAssertible p3)',UV),A('(p3 i1 i2)','m'),A('(#$not (p3 i1 i2))','m'),A('(#$implies (p1 ?X ?Y) (p3 ?X ?Y))','m'),*B('(p3 i1 ?X)',D1),A('(#$notAssertibleCollection c1)',UV),A('(#$isa i1 c1)','m'),A('(#$genls c2 c1)',UV),A('(#$isa i2 c2)','m'),*B('(#$isa ?X c1)'),A('(#$notAssertibleMt m3)',UV),A('(p1 i2 i2)','m3'),A('(#$isa i3 c2)','m3'),Q('(p1 i2 ?X)','m3'),U('(#$notAssertible p3)',UV),A('(p3 i1 i2)','m'),*B('(p3 i1 ?X)'))
step('convention',A('(#$predicateConventionMt p4 m)',UV),A('(p4 i1 i2)','m2'),A('(p4 i1 i3)','#$BaseKB'),*B('(p4 i1 ?X)'),*B('(#$assertionMt (p4 i1 i2) ?M)'),A('(#$collectionConventionMt c2 m)',UV),A('(#$isa i1 c2)','m2'),*B('(#$isa ?X c2)'),A('(#$decontextualizedPredicate p5)',UV),A('(p5 i1 i2)','m2'),*B('(p5 i1 ?X)'),A('(#$decontextualizedCollection c2)',UV),A('(#$isa i3 c2)','m2'),*B('(#$isa ?X c2)'),A('(#$genls c2 c1)','m2'),*B('(#$genls c2 ?X)'))
step('complete',A('(p6 i1 i2)','m'),*B('(#$not (p6 i1 i3))'),A('(#$completeExtentAsserted p6)',UV),*B('(#$not (p6 i1 i3))'),*B('(#$not (p6 i1 i2))'),*B('(#$unknownSentence (p6 i1 i3))'),A('(#$minimizeExtent p7)',UV),A('(p7 i1 i2)','m'),*B('(#$not (p7 i1 i3))'),A('(#$completelyEnumerableCollection c1)',UV),*B('(#$not (#$isa i3 c1))'),*B('(#$not (#$isa i2 c1))'))
step('pragma',A('(#$implies (p1 ?X ?Y) (p7 ?Y ?X))','m'),*B('(p7 ?X i1)',D1),A('(#$pragmaticRequirement (#$different ?Y i2) (#$ist m (#$implies (p1 ?X ?Y) (p7 ?Y ?X))))','m'),*B('(p7 ?X i1)',D1),A('(#$highlyRelevantAssertion (#$ist m (p1 i1 i2)))','m'),A('(#$backchainForbidden p7)','m'),*B('(p7 ?X i1)',D1),A('(#$knownAntecedentRule (#$ist m (#$implies (p1 ?X ?Y) (p7 ?Y ?X))))','m'))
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

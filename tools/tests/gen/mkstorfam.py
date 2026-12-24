import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='storfam'
terms=[('c1', 'ClycSfKind'), ('c2', 'ClycSfSubKind'), ('i1', 'ClycSfItemA'), ('i2', 'ClycSfItemB'), ('m', 'ClycSfMt'), ('m2', 'ClycSfLowMt'), ('p1', 'clycSfA'), ('p2', 'clycSfB'), ('p3', 'clycSfC'), ('p4', 'clycSfD'), ('pa', 'clycSfE')]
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


setup=[A('(#$isa %s #$Collection)'%c,UV) for c in 'c1 c2'.split()]+[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa m2 #$Microtheory)',UV),A('(#$genlMt m2 m)',UV)]
for b_ in 'p1 p2 p3 p4 pa'.split():
    setup+= [A('(#$isa %s #$BinaryPredicate)'%b_,UV),A('(#$arg1Isa %s #$Thing)'%b_,UV),A('(#$arg2Isa %s #$Thing)'%b_,UV)]
setup+=[A('(#$isa i%d #$Individual)'%k,UV) for k in (1,2)]
step('setup',*setup)
B=lambda s,props='':[Q(s,'m',props),Q(s,'m2',props),Q(s,'#$BaseKB',props),Q(s,'#$EverythingPSC',props)]
step('ist',A('(#$ist m2 (p1 i1 i2))','m'),*B('(p1 ?X ?Y)'),*B('(#$assertionMt (p1 i1 i2) ?M)'),U('(#$ist m2 (p1 i1 i2))','m'),*B('(p1 ?X ?Y)'),A('(#$ist m2 (p1 i1 i2))','#$BaseKB'),U('(p1 i1 i2)','m2'),*B('(p1 ?X ?Y)'))
step('istnest',A('(#$ist m (#$ist m2 (p2 i1 i2)))','#$BaseKB'),*B('(p2 ?X ?Y)'),*B('(#$ist ?M (p2 i1 i2))'),A('(#$ist m2 (#$not (p4 i1 i2)))','m'),*B('(#$not (p4 i1 i2))'),A('(#$ist m2 (#$implies (p2 ?X ?Y) (p3 ?X ?Y)))','m'),*B('(p3 ?X ?Y)',D1))
step('istand',A('(#$ist m2 (#$and (pa i1 i2) (pa i2 i1)))','m'),*B('(pa ?X ?Y)'),A('(#$and (#$ist m (pa i1 i1)) (#$ist m2 (pa i2 i2)))','#$BaseKB'),*B('(pa ?X ?Y)'))
step('creator',A('(#$myCreator i1 #$Guest)','#$BookkeepingMt'),A('(#$myCreationTime i1 20200102)','#$BookkeepingMt'),A('(#$myCreationSecond i1 101112)','#$BookkeepingMt'),A('(#$myCreationPurpose i1 #$OpenCycProject)','#$BookkeepingMt'),Q('(#$myCreator i1 ?X)','#$BookkeepingMt'),Q('(#$myCreationTime i1 ?X)','#$BookkeepingMt'),Q('(#$myCreationSecond i1 ?X)','#$BookkeepingMt'),Q('(#$myCreationPurpose i1 ?X)','#$BookkeepingMt'),Q('(#$myCreationTime i1 20200102)','#$BookkeepingMt'),Q('(#$myCreator i1 ?X)','#$EverythingPSC'),Q('(#$myCreator i1 ?X)','m'),A('(#$myCreator i2 #$Guest)','m'),Q('(#$myCreator i2 ?X)','#$EverythingPSC'),U('(#$myCreator i1 #$Guest)','#$BookkeepingMt'),Q('(#$myCreator i1 ?X)','#$BookkeepingMt'))
step('direction',A('(p4 i2 i1)','m'),A('(#$assertionDirection (p4 i2 i1) #$Forward-AssertionDirection)','m'),*B('(#$assertionDirection (p4 i2 i1) ?D)'),A('(#$assertionDirection (#$ist m (p4 i2 i1)) #$Code-AssertionDirection)','#$BaseKB'),*B('(#$assertionDirection (p4 i2 i1) ?D)'),*B('(p4 i2 ?X)'))
step('name',A('(#$constantName i2 "ClycSfRenamedItem")','#$BaseKB'),'(constant-name *i2*)',Q('(#$constantName i2 ?N)','#$BaseKB'),Q('(#$constantName ?X "ClycSfRenamedItem")','#$BaseKB'))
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

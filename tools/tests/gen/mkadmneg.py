import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='admneg'
terms=[(n,'ClycAn'+n.capitalize()) for n in 'm a b'.split()]+[('p%d'%k,'clycAnPred%d'%k) for k in range(1,17)]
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



setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV)]+[A('(#$isa %s #$Individual)'%c,UV) for c in 'a b'.split()]
for k in range(1,9): setup+=[A('(#$isa p%d #$UnaryPredicate)'%k,UV),A('(#$arg1Isa p%d #$Thing)'%k,UV)]
for k in range(13,17): setup+=[A('(#$isa p%d #$UnaryPredicate)'%k,UV),A('(#$arg1Isa p%d #$Thing)'%k,UV)]
for k in range(9,13): setup+=[A('(#$isa p%d #$BinaryPredicate)'%k,UV),A('(#$arg1Isa p%d #$Thing)'%k,UV),A('(#$arg2Isa p%d #$Thing)'%k,UV)]
step('setup',*setup)
def Y(q,d=0): return R(q,':y',d)
G='#$getMeasurementAtTimes'
# contrapositive with a residual negation that only the not-admitted rule gives
step('contra',A('(#$implies (p1 ?X) (#$arity ?X 4))'),Y('(#$not (#$arity %s 4))'%G),Y('(#$not (p1 %s))'%G),Y('(#$not (p1 %s))'%G,1),Y('(#$not (p1 #$isa))',1),Y('(#$not (p1 #$Dog))',1))
# the same with a negation other modules give
step('contra2',A('(#$implies (p2 ?X) (#$isa ?X #$Dog))'),Y('(#$not (#$isa #$PlanetMars #$Dog))'),Y('(#$not (p2 #$PlanetMars))',1),Y('(#$not (p2 #$isa))',1),A('(#$implies (p3 ?X) (#$genls ?X #$Dog))'),Y('(#$not (p3 #$Planet))',1),Y('(#$not (p3 #$PlanetMars))',1))
# a negated literal in the antecedent
step('ante',A('(#$implies (#$and (p4 ?X) (#$not (#$arity ?X 4))) (p5 ?X))'),A('(p4 %s)'%G),A('(p4 #$isa)'),A('(p4 #$Dog)'),R('(p5 ?X)','?X',1),Y('(p5 %s)'%G,1),A('(#$implies (#$and (p4 ?X) (#$not (#$isa ?X #$Dog))) (p6 ?X))'),A('(p4 #$PlanetMars)'),R('(p6 ?X)','?X',1))
# a binary predicate with a single-entry place
step('sef',A('(#$arg2Format p9 #$SingleEntry)',UV),A('(p9 a 1)'),Y('(#$not (p9 a 2))'),A('(#$implies (p7 ?X) (p9 ?X 2))'),Y('(#$not (p7 a))',1),Y('(#$not (p7 b))',1),A('(#$implies (#$and (p4 ?X) (#$not (p9 a 2))) (p8 ?X))'),R('(p8 ?X)','?X',1),R('(#$and (p4 ?X) (#$not (p9 a 2)))','?X'))
# an ill-typed argument
step('ill',A('(#$arg2Isa p10 #$Collection)',UV),A('(#$implies (p11 ?X ?Y) (p10 ?X ?Y))'),Y('(#$not (p10 a b))'),Y('(#$not (p11 a b))',1),Y('(#$not (p11 a #$Dog))',1),A('(#$implies (#$and (p11 ?X ?Y) (#$not (p10 ?X ?Y))) (p12 ?X ?Y))'),A('(p11 a b)'),A('(p11 a #$Dog)'),R('(p12 ?X ?Y)','(?X ?Y)',1))

# which of the two it is: the sense of the question or the size of what is left
step('split',A('(#$implies (#$not (p9 ?X 2)) (p13 ?X))'),Y('(p13 a)',1),Y('(p13 b)',1),A('(#$implies (#$and (p4 ?X) (p14 ?X)) (p9 ?X 2))'),A('(p4 a)'),Y('(#$not (p14 a))',1),Y('(#$not (p14 b))',1),A('(#$implies (#$and (p4 ?X) (p15 ?Y)) (p9 ?X 2))'),R('(#$not (p15 ?Y))','?Y',1),Y('(#$not (p15 b))',1),A('(#$implies (p16 ?X) (#$and (p9 ?X 2) (p4 ?X)))'),Y('(#$not (p16 a))',1))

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

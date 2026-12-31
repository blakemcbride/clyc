import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'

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


D2='(:max-transformation-depth 2)'
def N(q,ds=(D1,D2),mt='m'): return [Q(q,mt)]+[Q(q,mt,d) for d in ds]

name='schoolscen'
terms=[(n,'ClycSc'+n.capitalize()) for n in 'm m2 person student teacher course lab room advfn'.split()+['s%d'%k for k in range(1,7)]+['t%d'%k for k in range(1,4)]+['k%d'%k for k in range(1,7)]+['r%d'%k for k in range(1,4)]]+[(n,'clycSc'+n.capitalize()) for n in 'enrolled teaches taughtby prereq directprereq classmate grade credits heldin capacity passed failed eligible overfull instructs earned star advises sameroom busy senior'.split()]


setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa m2 #$Microtheory)',UV),A('(#$genlMt m2 m)',UV)]
setup+=[A('(#$isa %s #$Collection)'%c,UV) for c in 'person student teacher course lab room'.split()]+[A('(#$genls student person)',UV),A('(#$genls teacher person)',UV),A('(#$genls lab course)',UV),A('(#$disjointWith person course)',UV),A('(#$disjointWith person room)',UV),A('(#$disjointWith course room)',UV)]
def bp(p,a,b,extra=()):
    l=[A('(#$isa %s #$BinaryPredicate)'%p,UV),A('(#$arg1Isa %s %s)'%(p,a),UV),A('(#$arg2Isa %s %s)'%(p,b),UV)]
    return l+[A('(#$isa %s %s)'%(p,e),UV) for e in extra]
setup+=bp('enrolled','student','course')+bp('teaches','teacher','course')+bp('taughtby','course','teacher')+bp('prereq','course','course',('#$TransitiveBinaryPredicate',))+bp('directprereq','course','course')+bp('classmate','student','student',('#$SymmetricBinaryPredicate',))+bp('credits','course','#$Integer')+bp('heldin','course','room')+bp('capacity','room','#$Integer')+bp('passed','student','course')+bp('failed','student','course')+bp('eligible','student','course')+bp('instructs','teacher','student')+bp('advises','teacher','student')+bp('sameroom','course','course')
setup+=[A('(#$isa %s #$TernaryPredicate)'%p,UV) for p in ('grade','earned')]+[A('(#$arg1Isa %s student)'%p,UV) for p in ('grade','earned')]+[A('(#$arg2Isa %s course)'%p,UV) for p in ('grade','earned')]+[A('(#$arg3Isa %s #$Integer)'%p,UV) for p in ('grade','earned')]
for u_,c in (('overfull','course'),('star','student'),('busy','teacher'),('senior','student')): setup+=[A('(#$isa %s #$UnaryPredicate)'%u_,UV),A('(#$arg1Isa %s %s)'%(u_,c),UV)]
setup+=[A('(#$genlPreds directprereq prereq)',UV),A('(#$genlInverse taughtby teaches)',UV),A('(#$negationPreds passed failed)',UV),A('(#$arg2Format credits #$SingleEntry)',UV),A('(#$arg2Format heldin #$SingleEntry)',UV),A('(#$isa advfn #$UnaryFunction)',UV),A('(#$isa advfn #$ReifiableFunction)',UV),A('(#$arg1Isa advfn student)',UV),A('(#$resultIsa advfn teacher)',UV),A('(#$completeExtentAsserted enrolled)',UV)]
step('setup',*setup)
facts=[A('(#$isa s%d student)'%k) for k in range(1,7)]+[A('(#$isa t%d teacher)'%k) for k in range(1,4)]+[A('(#$isa k%d course)'%k) for k in range(1,5)]+[A('(#$isa k5 lab)'),A('(#$isa k6 lab)')]+[A('(#$isa r%d room)'%k) for k in range(1,4)]
CR={1:3,2:4,3:3,4:5}
facts+=[A('(credits k%d %d)'%kv) for kv in CR.items()]+[A('(#$relationAllInstance credits lab 2)')]
facts+=[A('(directprereq k2 k1)'),A('(directprereq k3 k2)'),A('(directprereq k4 k3)'),A('(directprereq k6 k5)'),A('(directprereq k4 k5)')]
facts+=[A('(teaches t1 k1)'),A('(teaches t1 k2)'),A('(teaches t2 k3)'),A('(teaches t2 k5)'),A('(teaches t3 k4)'),A('(taughtby k6 t3)')]
facts+=[A('(heldin k1 r1)'),A('(heldin k2 r1)'),A('(heldin k3 r2)'),A('(heldin k4 r3)'),A('(heldin k5 r2)'),A('(heldin k6 r3)'),A('(capacity r1 3)'),A('(capacity r2 2)'),A('(capacity r3 10)')]
step('facts',*facts)
EN=((1,1),(2,1),(3,1),(4,1),(1,2),(2,2),(1,3),(3,3),(5,3),(1,4),(6,5),(5,5),(6,6),(4,5))
GR=((1,1,95),(2,1,70),(3,1,40),(4,1,60),(1,2,88),(2,2,59),(1,3,91),(3,3,75),(5,5,100),(6,5,30))
step('enrol',*[A('(enrolled s%d k%d)'%t) for t in EN],*[A('(grade s%d k%d %d)'%t) for t in GR],A('(classmate s5 s6)'))
rules=[A('(#$implies (#$and (grade ?S ?K ?G) (#$greaterThanOrEqualTo ?G 60)) (passed ?S ?K))'),
 A('(#$implies (#$and (grade ?S ?K ?G) (#$lessThan ?G 60)) (failed ?S ?K))'),
 A('(#$implies (#$and (enrolled ?S ?K) (enrolled ?T ?K) (#$different ?S ?T)) (classmate ?S ?T))'),
 A('(#$implies (#$and (teaches ?T ?K) (enrolled ?S ?K)) (instructs ?T ?S))'),
 A('(#$implies (#$and (heldin ?K ?R) (capacity ?R ?C) (#$extentCardinality (#$TheSetOf ?S (enrolled ?S ?K)) ?N) (#$greaterThan ?N ?C)) (overfull ?K))'),
 A('(#$implies (#$and (passed ?S ?K) (credits ?K ?C)) (earned ?S ?K ?C))'),
 A('(#$implies (#$and (grade ?S ?K ?G) (#$greaterThan ?G 90)) (star ?S))'),
 A('(#$implies (#$isa ?S student) (advises (advfn ?S) ?S))'),
 A('(#$implies (#$and (heldin ?K ?R) (heldin ?L ?R) (#$different ?K ?L)) (sameroom ?K ?L))'),
 A('(#$implies (#$and (teaches ?T ?K) (teaches ?T ?L) (#$different ?K ?L)) (busy ?T))'),
 A('(#$implies (#$and (#$isa ?S student) (#$isa ?K course) (#$unknownSentence (#$thereExists ?P (#$and (directprereq ?K ?P) (#$unknownSentence (passed ?S ?P)))))) (eligible ?S ?K))'),
 A('(#$implies (#$and (passed ?S ?K) (prereq ?K ?L) (prereq ?L ?J)) (senior ?S))')]
step('rules',*rules)
step('single',*N('(passed ?S ?K)'),*N('(passed s1 ?K)'),*N('(failed ?S ?K)'),*N('(passed s3 k1)'),*N('(#$not (passed s3 k1))'),*N('(#$not (failed s1 k1))'),*N('(#$not (failed ?S k1))'),*N('(star ?S)'),*N('(star s5)'),*N('(earned s1 ?K ?C)'),*N('(earned ?S k1 ?C)'),*N('(earned ?S ?K 2)'),*N('(overfull ?K)'),*N('(overfull k1)'),*N('(overfull k4)'),*N('(busy ?T)'),*N('(senior ?S)'))
step('taxo',*N('(prereq k4 ?K)',()),*N('(prereq ?K k1)',()),*N('(prereq k3 k1)',()),*N('(prereq k1 k3)',()),*N('(#$not (prereq k1 k3))',()),*N('(prereq ?X ?Y)',()),*N('(directprereq ?X ?Y)',()),*N('(taughtby k1 ?T)',()),*N('(taughtby ?K t2)',()),*N('(teaches t3 ?K)',()),*N('(teaches ?T k6)',()),*N('(taughtby ?K ?T)',()),*N('(teaches ?T ?K)',()),*N('(credits k5 ?C)',()),*N('(credits ?K 2)',()),*N('(credits ?K ?C)',()),*N('(credits k6 3)',()),*N('(#$not (credits k6 3))',()),*N('(#$isa k5 course)',()),*N('(#$isa ?X course)',()))
step('sym',*N('(classmate s6 ?X)'),*N('(classmate s5 ?X)'),*N('(classmate ?X s1)'),*N('(classmate s1 s2)'),*N('(classmate s2 s1)'),*N('(classmate s1 s1)'),*N('(classmate s1 s6)'),*N('(classmate ?X ?Y)'),*N('(sameroom k1 ?L)'),*N('(sameroom ?K ?L)'),*N('(instructs t1 ?S)'),*N('(instructs ?T s1)'),*N('(instructs ?T ?S)'))
step('fn',*N('(advises ?T s1)'),*N('(advises (advfn s1) ?S)'),*N('(advises (advfn s1) s1)'),*N('(advises (advfn s1) s2)'),*N('(advises ?T ?S)'),*N('(#$isa (advfn s1) teacher)',()),*N('(#$isa (advfn s1) ?C)',()),*N('(#$and (advises ?T s1) (#$isa ?T teacher))',(D1,)),*N('(#$and (advises ?T s1) (#$equals ?T (advfn ?W)))',(D1,)),*N('(#$equals (advfn s1) (advfn s1))',()),*N('(#$different (advfn s1) (advfn s2))',()),*N('(#$natFunction (advfn s1) ?F)',()),*N('(#$natArgument (advfn s1) 1 ?A)',()))
step('elig',*N('(eligible s1 ?K)',(D1,D2)),*N('(eligible s3 ?K)',(D1,D2)),*N('(eligible ?S k2)',(D1,D2)),*N('(eligible ?S k1)',(D1,D2)),*N('(eligible s5 k6)',(D1,D2)),*N('(eligible s6 k6)',(D1,D2)),*N('(eligible ?S k4)',(D1,D2)))
step('closed',*N('(#$not (enrolled s1 k5))',()),*N('(#$not (enrolled s1 k1))',()),*N('(#$unknownSentence (enrolled s6 k1))',()),*N('(#$and (#$isa ?S student) (#$unknownSentence (enrolled ?S k1)))',()),*N('(#$extentCardinality (#$TheSetOf ?S (enrolled ?S k1)) ?N)',()),*N('(#$extentCardinality (#$TheSetOf ?K (enrolled s1 ?K)) ?N)',()),*N('(#$extentCardinality (#$TheSetOf ?S (passed ?S k1)) ?N)',(D1,)),*N('(#$and (#$isa ?K course) (#$extentCardinality (#$TheSetOf ?S (enrolled ?S ?K)) ?N) (#$greaterThan ?N 2))',()),*N('(#$and (#$isa ?K course) (#$unknownSentence (#$thereExists ?S (enrolled ?S ?K))))',()),*N('(#$elementOf ?S (#$TheSetOf ?X (enrolled ?X k3)))',()),*N('(#$evaluate ?N (#$PlusFn 1 (#$CardinalityFn (#$TheSetOf ?S (enrolled ?S k1)))))',()))
step('joins',*N('(#$and (enrolled ?S ?K) (teaches t1 ?K))',()),*N('(#$and (enrolled ?S ?K) (taughtby ?K t2))',()),*N('(#$and (enrolled ?S ?K) (#$isa ?K lab))',()),*N('(#$and (grade ?S ?K ?G) (credits ?K ?C) (#$evaluate ?P (#$TimesFn ?G ?C)) (#$greaterThan ?P 300))',()),*N('(#$and (passed ?S ?K) (prereq ?L ?K))',(D1,)),*N('(#$and (passed ?S ?K) (failed ?S ?L))',(D1,)),*N('(#$and (passed ?S ?K) (#$unknownSentence (star ?S)))',(D1,)),*N('(#$and (enrolled ?S ?K) (#$unknownSentence (grade ?S ?K ?G)))',()),*N('(#$and (enrolled ?S ?K) (#$not (grade ?S ?K 95)))',()),*N('(#$and (teaches ?T ?K) (heldin ?K ?R) (capacity ?R ?C) (#$lessThan ?C 5))',()),*N('(#$and (classmate ?X ?Y) (star ?X) (star ?Y))',(D1,)),*N('(#$and (instructs ?T ?S) (failed ?S ?K) (teaches ?T ?K))',(D1,)),*N('(#$or (star ?S) (failed ?S k5))',(D1,)),*N('(#$and (prereq ?K k1) (credits ?K ?C) (#$greaterThan ?C 3))',()),*N('(#$and (#$isa ?T teacher) (#$unknownSentence (busy ?T)))',(D1,)),*N('(#$and (heldin ?K ?R) (#$isa ?K lab) (capacity ?R ?C))',()),*N('(#$thereExists ?K (#$and (enrolled s1 ?K) (enrolled s6 ?K)))',()),*N('(#$thereExists ?K (#$and (enrolled s5 ?K) (enrolled s6 ?K)))',()),*N('(#$implies (enrolled s1 ?K) (passed s1 ?K))',(D1,)),*N('(#$forAll ?K (#$implies (enrolled s2 ?K) (grade s2 ?K ?G)))',()))
step('joins2',*N('(#$and (grade ?S ?K ?G) (prereq ?L ?K))',()),*N('(#$and (prereq ?L ?K) (grade ?S ?K ?G))',()),*N('(#$and (enrolled s1 ?K) (prereq ?L ?K))',()),*N('(#$and (prereq ?L ?K) (credits ?K 3))',()),*N('(#$and (prereq ?K ?L) (credits ?K 5))',()),*N('(#$and (passed s1 ?K) (prereq ?L ?K))',(D1,)),*N('(#$and (prereq ?L ?K) (passed s1 ?K))',(D1,)),*N('(#$and (enrolled ?S ?K) (prereq ?K ?L) (#$isa ?L lab))',()),*N('(#$and (prereq ?A ?B) (prereq ?B ?C))',()),*N('(#$and (prereq ?A ?B) (directprereq ?B ?C))',()),*N('(#$and (directprereq ?A ?B) (prereq ?B ?C))',()),*N('(#$and (teaches ?T ?K) (prereq ?K ?L) (teaches ?T ?L))',()),*N('(#$and (credits ?K 2) (heldin ?K ?R))',()),*N('(#$and (heldin ?K ?R) (credits ?K 2))',()),*N('(#$and (enrolled ?S ?K) (credits ?K 2))',()),*N('(#$and (credits ?K ?C) (#$isa ?K lab))',()),*N('(#$and (#$isa ?K lab) (credits ?K ?C))',()))
step('univ',*N('(#$forAll ?K (#$implies (enrolled s2 ?K) (passed s2 ?K)))',(D1,)),*N('(#$forAll ?K (#$implies (enrolled s3 ?K) (passed s3 ?K)))',(D1,)),*N('(#$forAll ?K (#$implies (enrolled s6 ?K) (#$isa ?K lab)))',()),*N('(#$forAll ?K (#$implies (enrolled s5 ?K) (#$isa ?K lab)))',()),*N('(#$forAll ?K (#$implies (#$isa ?K lab) (credits ?K 2)))',()),*N('(#$forAll ?S (#$implies (enrolled ?S k6) (enrolled ?S k5)))',()),*N('(#$forAll ?S (#$implies (enrolled ?S k5) (enrolled ?S k6)))',()),*N('(#$forAll ?K (#$implies (enrolled s1 ?K) (grade s1 ?K ?G)))',()),*N('(#$forAll ?K (#$implies (enrolled s6 ?K) (enrolled ?S ?K)))',()))
step('joins3',*N('(#$and (grade ?S ?K ?G) (#$greaterThanOrEqualTo ?G 60) (prereq ?L ?K))',()),*N('(#$and (passed ?S ?K) (directprereq ?L ?K))',(D1,)),*N('(#$and (prereq ?L ?K) (passed ?S ?K))',(D1,)),*N('(#$and (failed ?S ?K) (prereq ?L ?K))',(D1,)),*N('(#$and (star ?S) (enrolled ?S ?K) (prereq ?K ?L))',(D1,)),*N('(#$and (passed ?S ?K) (prereq ?K ?L))',(D1,)))
step('univ2',*N('(#$forAll ?K (#$implies (teaches t1 ?K) (heldin ?K r1)))',()),*N('(#$forAll ?K (#$implies (teaches t2 ?K) (heldin ?K r2)))',()),*N('(#$forAll ?K (#$implies (teaches t1 ?K) (#$isa ?K lab)))',()),*N('(#$forAll ?K (#$implies (heldin ?K r2) (#$isa ?K lab)))',()),*N('(#$forAll ?K (#$implies (heldin ?K r1) (teaches t1 ?K)))',()),*N('(#$forAll ?K (#$implies (directprereq k1 ?K) (#$isa ?K lab)))',()),*N('(#$forAll ?X (#$implies (#$isa ?X lab) (#$isa ?X course)))',()),*N('(#$forAll ?X (#$implies (#$isa ?X course) (#$isa ?X lab)))',()),*N('(#$forAll ?S (#$implies (#$and (enrolled ?S k1) (enrolled ?S k2)) (enrolled ?S k3)))',()),*N('(#$forAll ?S (#$implies (#$and (enrolled ?S k2) (enrolled ?S k3)) (enrolled ?S k4)))',()),*N('(#$forAll ?S (#$implies (enrolled ?S k3) (star ?S)))',(D1,)),*N('(#$forAll ?S (#$implies (enrolled ?S k6) (failed ?S k5)))',(D1,)),*N('(#$forAll ?S (#$implies (enrolled ?S k6) (grade ?S k5 30)))',()),*N('(#$forAll ?S (#$implies (enrolled ?S k4) (#$thereExists ?G (grade ?S k1 ?G))))',()),*N('(#$forAll ?S (#$implies (enrolled ?S k2) (#$and (enrolled ?S k1) (#$isa ?S student))))',()),*N('(#$forAll ?S (#$implies (enrolled ?S k2) (#$or (enrolled ?S k3) (enrolled ?S k6))))',()),*N('(#$forAll ?S (#$implies (enrolled ?S k6) (#$not (enrolled ?S k1))))',()),*N('(#$forAll ?S (#$implies (enrolled ?S k1) (#$not (enrolled ?S k6))))',()),*N('(#$forAll ?S (#$forAll ?K (#$implies (enrolled ?S ?K) (#$isa ?K course))))',()),*N('(#$forAll ?S (#$forAll ?K (#$implies (enrolled ?S ?K) (#$isa ?K lab))))',()),*N('(#$not (#$thereExists ?S (#$and (enrolled ?S k6) (enrolled ?S k1))))',()),*N('(#$not (#$thereExists ?S (#$and (enrolled ?S k5) (enrolled ?S k3))))',()),*N('(#$and (#$isa ?T student) (#$forAll ?K (#$implies (enrolled ?T ?K) (#$isa ?K lab))))',()),*N('(#$forAll ?X (#$implies (#$elementOf ?X (#$TheSet k5 k6)) (#$isa ?X lab)))',()),*N('(#$forAll ?X (#$implies (#$elementOf ?X (#$TheSet k5 k1)) (#$isa ?X lab)))',()),*N('(#$forAll ?X (#$implies (#$elementOf ?X (#$TheSet 1 2)) (#$greaterThan ?X 1)))',()),*N('(#$forAll ?X (#$implies (#$elementOf ?X (#$TheSet 1 2)) (#$greaterThan ?X 0)))',()))
step('bad',A('(credits k1 4)'),A('(heldin k1 r2)'),A('(enrolled t1 k1)'),A('(enrolled s1 r1)'),A('(grade s1 k1 "A")'),A('(grade s1 k1)'),A('(prereq s1 k1)'),A('(#$isa s1 course)'),A('(classmate s1 t1)'),A('(failed s1 k1)'),A('(passed s3 k1)'),A('(advises (advfn t1) s1)'),A('(credits k5 3)'),*N('(credits k1 ?C)',()),*N('(heldin k1 ?R)',()),*N('(failed s1 k1)'),*N('(passed s3 k1)'),*N('(credits k5 ?C)',()),*N('(classmate s1 ?X)',()))
step('change',U('(grade s2 k2 59)'),A('(grade s2 k2 61)'),*N('(passed s2 ?K)'),*N('(failed ?S ?K)'),*N('(earned s2 ?K ?C)'),*N('(eligible s2 ?K)',(D1,D2)),U('(enrolled s4 k1)'),*N('(overfull ?K)'),*N('(classmate s4 ?X)'),*N('(instructs t1 ?S)'),U('(directprereq k3 k2)'),*N('(prereq k4 ?K)',()),*N('(prereq ?K k1)',()),*N('(senior ?S)'),A('(directprereq k3 k2)'),*N('(prereq ?X ?Y)',()),A('(capacity r3 0)'),*N('(overfull ?K)'),U('(teaches t1 k2)'),*N('(busy ?T)'),*N('(taughtby k2 ?T)',()),U('(taughtby k6 t3)'),*N('(teaches t3 ?K)',()),A('(teaches t3 k6)'),*N('(taughtby k6 ?T)',()))
step('local',A('(grade s3 k1 99)','m2'),A('(enrolled s6 k1)','m2'),A('(directprereq k1 k5)','m2'),A('(isa k1 lab)','m2') if False else A('(teaches t3 k1)','m2'),*N('(star ?S)',(D1,),'m2'),*N('(star ?S)',(D1,)),*N('(passed s3 k1)',(D1,),'m2'),*N('(failed s3 k1)',(D1,),'m2'),*N('(classmate s6 ?X)',(D1,),'m2'),*N('(prereq k4 ?K)',(),'m2'),*N('(prereq k4 ?K)',()),*N('(busy ?T)',(D1,),'m2'),*N('(overfull ?K)',(D1,),'m2'),*N('(#$not (enrolled s6 k1))',(),'m2'),*N('(#$not (enrolled s6 k1))',()),*N('(#$extentCardinality (#$TheSetOf ?S (enrolled ?S k1)) ?N)',(),'m2'),*N('(eligible s6 k1)',(D1,D2),'m2'),*N('(#$ist m2 (enrolled s6 k1))',(),'m'),*N('(#$ist ?M (enrolled s6 ?K))',(),'#$BaseKB'))
step('killed','(cyc-kill *s1*)','(csetq *s1* (cyc-create-new-ephemeral "ClycScS1"))',*N('(enrolled ?S ?K)',()),*N('(grade ?S ?K ?G)',()),*N('(star ?S)'),*N('(classmate ?X ?Y)'),'(cyc-kill *k1*)','(csetq *k1* (cyc-create-new-ephemeral "ClycScK1"))',*N('(prereq ?X ?Y)',()),*N('(directprereq ?X ?Y)',()),*N('(enrolled ?S ?K)',()),*N('(passed ?S ?K)'),*N('(heldin ?K ?R)',()),'(cyc-kill *advfn*)','(csetq *advfn* (cyc-create-new-ephemeral "ClycScAdvfn"))',*N('(advises ?T ?S)'),'(cyc-kill *lab*)','(csetq *lab* (cyc-create-new-ephemeral "ClycScLab"))',*N('(credits ?K ?C)',()),*N('(#$isa k5 course)',()))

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


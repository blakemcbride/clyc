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

name='schooljoin'
terms=[(n,'ClycSj'+n.capitalize()) for n in 'm m2 person student teacher course lab room advfn'.split()+['s%d'%k for k in range(1,7)]+['t%d'%k for k in range(1,4)]+['k%d'%k for k in range(1,7)]+['r%d'%k for k in range(1,4)]]+[(n,'clycSj'+n.capitalize()) for n in 'enrolled teaches taughtby prereq directprereq classmate grade credits heldin capacity passed failed eligible overfull instructs earned star advises sameroom busy senior'.split()]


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
D12=(D1,D2)
step('j1',*N('(#$and (passed ?S ?K) (prereq ?K ?L) (passed ?S ?L))',D12))
step('j2',*N('(#$and (passed ?S ?K) (prereq ?L ?K) (enrolled ?S ?L))',D12))
step('j3',*N('(#$and (failed ?S ?K) (prereq ?L ?K) (enrolled ?S ?L))',D12))
step('j4',*N('(#$and (classmate ?S ?T) (passed ?S ?K) (failed ?T ?K))',D12))
step('j5',*N('(#$and (classmate ?S ?T) (star ?S) (#$unknownSentence (star ?T)))',D12))
step('j6',*N('(#$and (instructs ?T ?S) (star ?S))',D12))
step('j7',*N('(#$and (instructs ?T ?S) (advises ?A ?S))',D12))
step('j8',*N('(#$and (taughtby ?K ?T) (passed ?S ?K) (busy ?T))',D12))
step('j9',*N('(#$and (taughtby ?K ?T) (prereq ?K ?L) (taughtby ?L ?T))',D12))
step('j10',*N('(#$and (earned ?S ?K ?C) (#$greaterThan ?C 3))',D12))
step('j11',*N('(#$and (earned ?S ?K ?C) (earned ?S ?L ?D) (#$different ?K ?L) (#$evaluate ?T (#$PlusFn ?C ?D)))',D12))
step('j12',*N('(#$and (earned ?S ?K ?C) (#$isa ?K lab))',D12))
step('j13',*N('(#$and (sameroom ?K ?L) (prereq ?K ?L))',D12))
step('j14',*N('(#$and (sameroom ?K ?L) (taughtby ?K ?T) (taughtby ?L ?T))',D12))
step('j15',*N('(#$and (overfull ?K) (taughtby ?K ?T))',D12))
step('j16',*N('(#$and (eligible ?S ?K) (#$unknownSentence (enrolled ?S ?K)) (#$isa ?K lab))',D12))
step('j17',*N('(#$and (passed ?S ?K) (credits ?K 2))',D12))
step('j18',*N('(#$and (senior ?S) (classmate ?S ?T))',D12))
step('j19',*N('(#$and (classmate ?S ?T) (classmate ?T ?U) (#$different ?S ?U) (#$unknownSentence (classmate ?S ?U)))',D12))
step('j20',*N('(#$and (instructs ?T ?S) (instructs ?U ?S) (#$different ?T ?U))',D12))
step('j21',*N('(#$and (passed ?S ?K) (passed ?T ?K) (#$different ?S ?T) (star ?S) (star ?T))',D12))
step('j22',*N('(#$and (advises ?A ?S) (#$isa ?A teacher) (star ?S))',D12))
step('j23',*N('(#$and (prereq ?K ?L) (prereq ?L ?J) (passed ?S ?J))',D12))
step('j24',*N('(#$and (taughtby ?K ?T) (instructs ?T ?S) (failed ?S ?K))',D12))
step('j25',*N('(#$and (#$isa ?S student) (#$unknownSentence (#$thereExists ?K (passed ?S ?K))))',D12))
step('j26',*N('(#$and (#$isa ?K course) (#$unknownSentence (#$thereExists ?S (failed ?S ?K))) (#$thereExists ?T (passed ?T ?K)))',D12))
step('j27',*N('(#$and (passed ?S ?K) (#$not (enrolled ?S k2)))',D12))
step('j28',*N('(#$and (classmate s1 ?T) (#$forAll ?K (#$implies (enrolled ?T ?K) (enrolled s1 ?K))))',D12))
step('j29',*N('(#$and (#$isa ?S student) (#$extentCardinality (#$TheSetOf ?K (passed ?S ?K)) ?N))',D12))
step('j30',*N('(#$or (#$and (passed ?S k1) (star ?S)) (failed ?S k5))',D12))
step('j31',*N('(#$and (busy ?T) (instructs ?T ?S) (senior ?S))',D12))
step('j32',*N('(#$and (passed ?S ?K) (heldin ?K ?R) (capacity ?R ?C) (#$lessThan ?C 3))',D12))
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



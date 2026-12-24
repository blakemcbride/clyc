import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='crsscen'
terms=[(n,'ClycCr'+n.capitalize()) for n in 'm course student teacher dept room core elective sfn c1 c2 c3 c4 c5 e1 e2 sa sb sc sd t1 t2 t3 d1 d2 r1 r2'.split()]+[(n,'clycCr'+n.capitalize()) for n in 'prereq needs passed cantake taking teaches indept mentor knows peer credits total inroom clash harder blocked intro advanced senior fresh overloaded popular empty'.split()]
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
D3='(:max-transformation-depth 3)'
D4='(:max-transformation-depth 4)'
def N(q,ds=(D1,D2,D3),mt='m'): return [Q(q,mt)]+[Q(q,mt,d) for d in ds]
def NS(*qs,mt='m'): return [Q(q,mt) for q in qs]
setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV)]
setup+=[A('(#$isa %s #$Collection)'%c,UV) for c in 'course student teacher dept room core elective'.split()]+[A('(#$genls core course)',UV),A('(#$genls elective course)',UV),A('(#$disjointWith core elective)',UV),A('(#$disjointWith course student)',UV),A('(#$disjointWith student teacher)',UV)]
def bp(p,a,b,extra=()):
    l=[A('(#$isa %s #$BinaryPredicate)'%p,UV),A('(#$arg1Isa %s %s)'%(p,a),UV),A('(#$arg2Isa %s %s)'%(p,b),UV)]
    return l+[A('(#$isa %s %s)'%(p,e),UV) for e in extra]
setup+=bp('prereq','course','course')+bp('needs','course','course')+bp('passed','student','course')+bp('cantake','student','course')+bp('taking','student','course')+bp('teaches','teacher','course')+bp('indept','course','dept')+bp('mentor','teacher','student')+bp('knows','student','teacher')+bp('peer','student','student')+bp('credits','course','#$Integer')+bp('total','student','#$Integer')+bp('inroom','course','room')+bp('clash','course','course')+bp('harder','course','course')+bp('blocked','student','course')
for u_,c in (('intro','course'),('advanced','course'),('senior','student'),('fresh','student'),('overloaded','teacher'),('popular','course'),('empty','course')): setup+=[A('(#$isa %s #$UnaryPredicate)'%u_,UV),A('(#$arg1Isa %s %s)'%(u_,c),UV)]
setup+=[A('(#$isa sfn #$UnaryFunction)',UV),A('(#$isa sfn #$ReifiableFunction)',UV),A('(#$arg1Isa sfn course)',UV),A('(#$resultIsa sfn course)',UV),A('(#$backchainForbidden harder)',UV),A('(#$backchainRequired blocked)',UV)]
step('setup',*setup)
facts=[A('(#$isa %s core)'%c) for c in 'c1 c2 c3 c4'.split()]+[A('(#$isa %s elective)'%c) for c in 'e1 e2'.split()]+[A('(#$isa c5 course)')]+[A('(#$isa %s student)'%s_) for s_ in 'sa sb sc sd'.split()]+[A('(#$isa %s teacher)'%t_) for t_ in 't1 t2 t3'.split()]+[A('(#$isa d1 dept)'),A('(#$isa d2 dept)'),A('(#$isa r1 room)'),A('(#$isa r2 room)')]
facts+=[A('(prereq c1 c2)'),A('(prereq c2 c3)'),A('(prereq c3 c4)'),A('(prereq c1 e1)'),A('(prereq e1 e2)'),A('(prereq c2 e2)'),A('(prereq c4 c5)'),
 A('(passed sa c1)'),A('(passed sa c2)'),A('(passed sa c3)'),A('(passed sb c1)'),A('(passed sc c1)'),A('(passed sc e1)'),A('(passed sc c2)'),
 A('(teaches t1 c1)'),A('(teaches t1 c2)'),A('(teaches t1 c3)'),A('(teaches t2 e1)'),A('(teaches t2 e2)'),A('(teaches t3 c4)'),
 A('(indept c1 d1)'),A('(indept c2 d1)'),A('(indept c3 d1)'),A('(indept c4 d2)'),A('(indept e1 d2)'),A('(indept e2 d2)'),
 A('(credits c1 3)'),A('(credits c2 4)'),A('(credits c3 4)'),A('(credits c4 5)'),A('(credits e1 2)'),A('(credits e2 2)'),
 A('(inroom c1 r1)'),A('(inroom c2 r1)'),A('(inroom e1 r2)'),A('(inroom c4 r2)'),A('(taking sb c2)'),A('(taking sd c1)'),A('(taking sa c4)'),A('(taking sc c3)'),
 A('(harder (sfn c1) c1)'),A('(prereq c1 (sfn c1))'),A('(teaches t3 (sfn c1))')]
step('facts',*facts)
rules=[A('(#$implies (prereq ?A ?B) (needs ?B ?A))'),
 A('(#$implies (#$and (prereq ?A ?B) (needs ?A ?C)) (needs ?B ?C))'),
 A('(#$implies (#$and (#$isa ?C course) (#$unknownSentence (#$thereExists ?P (prereq ?P ?C)))) (intro ?C))'),
 A('(#$implies (#$and (#$isa ?C course) (#$isa ?S student) (#$unknownSentence (#$thereExists ?P (#$and (prereq ?P ?C) (#$unknownSentence (passed ?S ?P)))))) (cantake ?S ?C))'),
 A('(#$implies (#$and (prereq ?P ?C) (#$isa ?S student) (#$unknownSentence (passed ?S ?P))) (blocked ?S ?C))'),
 A('(#$implies (#$and (needs ?C ?A) (needs ?A ?B) (needs ?B ?D)) (advanced ?C))'),
 A('(#$implies (#$and (taking ?S ?C) (teaches ?T ?C)) (knows ?S ?T))'),
 A('(#$implies (#$and (passed ?S ?C) (teaches ?T ?C)) (knows ?S ?T))'),
 A('(#$implies (#$and (knows ?S ?T) (knows ?R ?T) (#$different ?S ?R)) (peer ?S ?R))'),
 A('(#$implies (#$and (teaches ?T ?A) (teaches ?T ?B) (teaches ?T ?C) (#$different ?A ?B ?C)) (overloaded ?T))'),
 A('(#$implies (#$and (inroom ?A ?R) (inroom ?B ?R) (#$different ?A ?B)) (clash ?A ?B))'),
 A('(#$implies (#$and (prereq ?A ?B) (credits ?A ?N) (credits ?B ?M) (#$greaterThan ?M ?N)) (harder ?B ?A))'),
 A('(#$implies (#$and (passed ?S ?C) (advanced ?C)) (senior ?S))'),
 A('(#$implies (#$and (#$isa ?S student) (#$unknownSentence (#$thereExists ?C (passed ?S ?C)))) (fresh ?S))'),
 A('(#$implies (#$and (peer ?S ?R) (senior ?R) (knows ?S ?T) (overloaded ?T)) (mentor ?T ?S))'),
 A('(#$implies (#$and (#$isa ?C course) (#$unknownSentence (#$thereExists ?S (taking ?S ?C)))) (empty ?C))')]
step('rules',*rules)
step('needs',*N('(needs c4 ?X)',(D1,D2,D3,D4)),*N('(needs ?X c1)',(D1,D2,D3,D4)),*N('(needs e2 ?X)'),*N('(needs ?X ?Y)',(D1,D2,D3,D4)),*N('(needs c5 c1)',(D1,D2,D3,D4)),*N('(needs c1 ?X)',(D1,)),*N('(needs (sfn c1) ?X)',(D1,)))
step('unk',*N('(intro ?C)',(D1,)),*N('(cantake sa ?C)',(D1,D2)),*N('(cantake sb ?C)',(D1,D2)),*N('(cantake sd ?C)',(D1,)),*N('(cantake ?S c4)',(D1,)),*N('(cantake ?S e2)',(D1,)),*N('(blocked sb ?C)',(D1,)),*N('(blocked ?S c2)',(D1,)),*N('(blocked ?S ?C)',(D1,)),*N('(fresh ?S)',(D1,)),*N('(empty ?C)',(D1,)))
step('join',*N('(advanced ?C)'),*N('(knows ?S ?T)',(D1,)),*N('(knows sa ?T)',(D1,)),*N('(peer ?S ?R)',(D1,D2)),*N('(peer sa ?R)',(D1,D2)),*N('(overloaded ?T)',(D1,)),*N('(clash ?A ?B)',(D1,)),*N('(harder ?A ?B)',(D1,)),*N('(harder c2 c1)',(D1,)),*N('(senior ?S)',(D1,D2,D3,D4)),*N('(mentor ?T ?S)',(D2,D3)))
step('mixed',*N('(#$and (cantake ?S ?C) (#$unknownSentence (passed ?S ?C)) (#$unknownSentence (taking ?S ?C)))',(D1,)),*N('(#$and (taking ?S ?C) (blocked ?S ?C))',(D1,)),*N('(#$and (needs ?C ?P) (indept ?C ?D) (indept ?P ?E) (#$different ?D ?E))',(D1,D2)),*N('(#$and (teaches ?T ?C) (advanced ?C))',(D1,D2,D3)),*N('(#$and (knows ?S ?T) (overloaded ?T))',(D1,D2)),*N('(#$and (intro ?C) (#$isa ?C core))',(D1,)),*N('(#$and (clash ?A ?B) (teaches ?T ?A) (teaches ?T ?B))',(D1,D2)),*N('(#$and (passed ?S ?C) (credits ?C ?N) (#$greaterThan ?N 3))',()),*N('(#$and (needs ?C c1) (#$isa ?C elective))',(D1,D2,D3)),*N('(#$and (peer ?S ?R) (fresh ?R))',(D1,D2,D3)),*N('(#$and (senior ?S) (taking ?S ?C) (needs ?C ?P) (#$unknownSentence (passed ?S ?P)))',(D2,D3)))
step('change',A('(passed sb c2)'),*N('(cantake sb ?C)',(D1,)),*N('(blocked sb ?C)',(D1,)),U('(prereq c2 c3)'),*N('(needs c4 ?X)',(D1,D2,D3,D4)),*N('(advanced ?C)'),*N('(intro ?C)',(D1,)),*N('(senior ?S)',(D2,D3,D4)),A('(prereq c2 c3)'),A('(prereq c5 c1)'),*N('(needs c1 ?X)',(D1,D2,D3,D4)),*N('(needs c1 c1)',(D1,D2,D3,D4)),*N('(intro ?C)',(D1,)),U('(prereq c5 c1)'),U('(teaches t1 c3)'),*N('(overloaded ?T)',(D1,)),*N('(mentor ?T ?S)',(D3,)),A('(teaches t2 c3)'),*N('(overloaded ?T)',(D1,)),*N('(peer sa ?R)',(D1,D2)),U('(#$backchainForbidden harder)',UV),*N('(harder ?A ?B)',(D1,)),U('(#$backchainRequired blocked)',UV),*N('(blocked ?S c2)',(D1,)))
step('killed','(cyc-kill *c2*)','(csetq *c2* (cyc-create-new-ephemeral "ClycCrC2"))',*N('(needs c4 ?X)',(D1,D2,D3)),*N('(intro ?C)',(D1,)),*N('(cantake sd ?C)',(D1,)),*N('(knows ?S ?T)',(D1,)),'(cyc-kill *sfn*)','(csetq *sfn* (cyc-create-new-ephemeral "ClycCrSfn"))',*N('(needs ?X c1)',(D1,D2)),*NS('(teaches t3 ?C)','(harder ?A ?B)'),'(cyc-kill *t1*)','(csetq *t1* (cyc-create-new-ephemeral "ClycCrT1"))',*N('(knows ?S ?T)',(D1,)),*N('(peer ?S ?R)',(D2,)),*N('(overloaded ?T)',(D1,)))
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

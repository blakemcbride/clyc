import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='unifwd'
terms=[(n,'ClycUf'+n.capitalize()) for n in 'm m2 student professor course basecourse dept advisorfn sectionfn chairfn st1 st2 st3 st4 pr1 pr2 pr3 c1 c2 c3 dp1 dp2'.split()]+[(n,'clycUf'+n.capitalize()) for n in 'enrolled teaches advises indept grade credits taughtby cozy idle busy honors reportsto advisorteaches hours knows hasprof'.split()]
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
D0='(:max-transformation-depth 0)'
D2='(:max-transformation-depth 2)'
def props(t,d=1): return '(quote (:return (:template %s) :max-transformation-depth %d))'%(t,d)
def R(q,t,d=1,mt='m'): return '(sort (mapcar (function prin1-to-string) (new-cyc-query %s %s %s)) (function string<))'%(S(q),emit(mt),props(t,d))
setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa m2 #$Microtheory)',UV),A('(#$genlMt m2 m)',UV)]
setup+=[A('(#$isa %s #$Collection)'%c,UV) for c in 'student professor course basecourse dept'.split()]
setup+=[A('(#$genls %s #$Individual)'%c,UV) for c in 'student professor course dept'.split()]+[A('(#$genls basecourse course)',UV)]
def bp(p,a,b): return [A('(#$isa %s #$BinaryPredicate)'%p,UV),A('(#$arg1Isa %s %s)'%(p,a),UV),A('(#$arg2Isa %s %s)'%(p,b),UV)]
def up(p,a): return [A('(#$isa %s #$UnaryPredicate)'%p,UV),A('(#$arg1Isa %s %s)'%(p,a),UV)]
def tp(p,a,b,c): return [A('(#$isa %s #$TernaryPredicate)'%p,UV),A('(#$arg1Isa %s %s)'%(p,a),UV),A('(#$arg2Isa %s %s)'%(p,b),UV),A('(#$arg3Isa %s %s)'%(p,c),UV)]
setup+=bp('enrolled','student','course')+bp('teaches','professor','course')+bp('advises','professor','student')+bp('indept','professor','dept')+bp('credits','course','#$Integer')
setup+=bp('taughtby','student','professor')+bp('reportsto','professor','professor')+bp('advisorteaches','student','course')+bp('knows','student','professor')
setup+=tp('grade','student','course','#$Integer')+tp('hours','student','course','#$Integer')
for p_ in 'cozy idle busy honors hasprof'.split(): setup+=up(p_,'student')
def fn(f,kind,res,*args):
    out=[A('(#$isa %s %s)'%(f,kind),UV),A('(#$isa %s #$ReifiableFunction)'%f,UV),A('(#$resultIsa %s %s)'%(f,res),UV)]
    return out+[A('(#$arg%dIsa %s %s)'%(k+1,f,a),UV) for k,a in enumerate(args)]
setup+=fn('advisorfn','#$UnaryFunction','professor','student')+fn('sectionfn','#$BinaryFunction','course','basecourse','#$Integer')+fn('chairfn','#$UnaryFunction','professor','dept')
step('setup',*setup)
facts=[A('(#$isa st%d student)'%k) for k in range(1,5)]+[A('(#$isa pr%d professor)'%k) for k in (1,2,3)]+[A('(#$isa c%d basecourse)'%k) for k in (1,2)]+[A('(#$isa c3 course)')]+[A('(#$isa dp%d dept)'%k) for k in (1,2)]
step('facts1',*facts)
RS=[('(#$implies (#$isa ?S student) (advises (advisorfn ?S) ?S))',''),
('(#$implies (#$and (enrolled ?S ?C) (teaches ?P ?C)) (taughtby ?S ?P))',''),
('(#$implies (#$and (advises ?A ?S) (teaches ?A ?C) (enrolled ?S ?C)) (cozy ?S))',''),
('(#$implies (#$and (#$isa ?S student) (#$unknownSentence (#$thereExists ?C (enrolled ?S ?C)))) (idle ?S))',''),
('(#$implies (#$and (#$isa ?S student) (#$trueSentence (#$thereExistAtLeast 2 ?C (enrolled ?S ?C)))) (busy ?S))',''),
('(#$implies (#$and (grade ?S ?C ?G) (#$greaterThan ?G 89)) (honors ?S))',''),
('(#$implies (#$and (#$isa ?D dept) (indept ?P ?D) (#$different ?P (chairfn ?D))) (reportsto ?P (chairfn ?D)))',''),
('(#$implies (#$and (advises ?A ?S) (#$knownSentence (teaches ?A ?C))) (advisorteaches ?S ?C))',''),
('(#$implies (#$and (enrolled ?S ?C) (credits ?C ?N) (#$evaluate ?M (#$TimesFn ?N 3))) (hours ?S ?C ?M))',''),
('(#$implies (#$and (#$isa ?C basecourse) (teaches ?P ?C)) (teaches ?P (sectionfn ?C 1)))',''),
('(#$implies (enrolled ?S ?C) (knows ?S (advisorfn ?S)))',FW),
('(#$implies (#$and (knows ?S ?P) (#$isa ?P professor)) (hasprof ?S))','')]
step('rules',*[A(r,'m',FW) for r,p_ in RS[:-1]])
facts=[A('(enrolled st%d %s)'%w) for w in [(1,'c1'),(1,'c2'),(2,'c1'),(3,'c3'),(1,'(sectionfn c1 2)')]]
facts+=[A('(teaches pr%d c%d)'%w) for w in [(1,1),(2,2),(3,3)]]+[A('(teaches (advisorfn st1) c1)'),A('(teaches (advisorfn st2) c3)')]
facts+=[A('(indept pr1 dp1)'),A('(indept pr2 dp1)'),A('(indept pr3 dp2)'),A('(indept (chairfn dp1) dp1)')]
facts+=[A('(credits c1 3)'),A('(credits c2 4)'),A('(credits c3 2)'),A('(credits (sectionfn c1 2) 5)'),A('(grade st1 c1 95)'),A('(grade st2 c1 70)'),A('(grade st3 c3 90)')]
step('facts2',*facts)
RULED=[('(advises ?A ?S)','(?A ?S)'),('(advises ?A st4)','?A'),('(#$and (advises ?A ?S) (#$isa ?A professor))','(?A ?S)'),('(taughtby ?S ?P)','(?S ?P)'),('(cozy ?S)','?S'),
('(idle ?S)','?S'),('(busy ?S)','?S'),('(honors ?S)','?S'),('(reportsto ?P ?Q)','(?P ?Q)'),('(#$and (reportsto ?P ?Q) (#$isa ?Q professor))','(?P ?Q)'),
('(advisorteaches ?S ?C)','(?S ?C)'),('(hours ?S ?C ?M)','(?S ?C ?M)'),('(teaches ?P (sectionfn c1 1))','?P'),('(teaches ?P ?C)','(?P ?C)'),('(teaches (advisorfn st1) ?C)','?C'),
('(knows ?S ?P)','(?S ?P)'),('(hasprof ?S)','?S'),('(#$isa (advisorfn st4) ?C)','?C'),('(#$isa ?X professor)','?X'),('(#$isa ?X course)','?X'),
('(#$termOfUnit ?N (advisorfn st1))','?N'),('(#$termOfUnit ?N (advisorfn st3))','?N'),('(#$natFunction ?N advisorfn)','?N'),('(#$natArgument ?N 1 st2)','?N'),('(#$natFunction ?N sectionfn)','?N'),
('(#$thereExists ?P (advises ?P st2))',':y'),('(#$and (taughtby ?S ?P) (advises ?P ?S))','(?S ?P)'),('(enrolled ?S (sectionfn ?C ?N))','(?S ?C ?N)'),('(credits (sectionfn c1 ?N) ?K)','(?N ?K)'),
('(#$equals (advisorfn st1) ?X)','?X'),('(#$and (#$isa ?S student) (#$unknownSentence (hasprof ?S)))','?S'),('(#$and (indept ?P ?D) (#$isa ?P professor) (#$unknownSentence (teaches ?P ?C)))','?P'),
('(#$and (advises ?A ?S) (indept ?A ?D))','(?A ?D)'),('(#$and (teaches ?P ?C) (credits ?C ?N) (#$greaterThan ?N 3))','(?P ?C)'),
('(#$and (#$isa ?S student) (#$trueSentence (#$thereExistExactly 1 ?P (taughtby ?S ?P))))','?S'),
('(#$and (#$isa ?S student) (#$knownSentence (teaches (advisorfn ?S) ?C)))','(?S ?C)')]
def ask(tag,mt='m'):
    fs=[R(q,t,d,mt) for q,t in RULED for d in (0,1)]
    for k in range(0,len(fs),2): step('%s%d'%(tag,k//2),*fs[k:k+2])
    step(tag+'n','(- (nart-count) *n0*)','(- (assertion-count) *a0*)')
step('n0','(progn (csetq *n0* (nart-count)) (csetq *a0* (assertion-count)) 0)')
ask('t')
step('c0',A(RS[-1][0],'m',FW))
ask('s')
step('c1',A('(enrolled st4 c2)'),U('(enrolled st3 c3)'),A('(grade st4 c2 99)'),A('(indept (advisorfn st4) dp2)'),U('(teaches pr1 c1)'))
ask('u')
step('c2',A('(#$equals (advisorfn st1) pr1)','m2'),A('(teaches pr2 (sectionfn c2 3))','m2'),A('(enrolled st3 (sectionfn c2 3))','m2'))
ask('v','m2')
step('c3','(cyc-kill *st1*)','(cyc-kill *pr2*)')
ask('x')
step('kill',*['(cyc-kill *%s*)'%v_ for v_,_ in terms])
creates=['(csetq *%s* (cyc-create-new-ephemeral "%s"))'%t for t in terms]
body=creates+steps
open(T+name+'-steps.txt','w').write('\n'.join(body)+'\n')
hdr=['(in-package :clyc)',';; The same steps as %s-server.subl, both made from %s-steps.txt. Compare the (:TAG ...) lines.'%(name,name),
'(setf *inference-debug?* nil *print-circle* nil *print-pretty* nil *read-default-float-format* (quote double-float))',
"(defmacro pr (form) `(handler-case (print ,form) (error (e) (print (list :error ',(second form) (remove #\\Newline (princ-to-string e)))))))",
' '.join('(defvar *%s* nil)'%v for v,_ in terms)+' (defvar *n0* 0) (defvar *a0* 0)']
open(T+name+'-clyc.lisp','w').write('\n'.join(hdr+body)+'\n')
open(T+name+'-server.subl','w').write('\n'.join(l.replace('(pr ','(print ',1) if l.startswith('(pr ') else l for l in body)+'\n(halt-cyc-image)\n')

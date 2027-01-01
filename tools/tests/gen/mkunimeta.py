import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='unimeta'
terms=[(n,'ClycUm'+n.capitalize()) for n in 'm m2 student professor course basecourse dept advisorfn sectionfn chairfn st1 st2 st3 st4 pr1 pr2 pr3 c1 c2 c3 dp1 dp2'.split()]+[(n,'clycUm'+n.capitalize()) for n in 'enrolled teaches advises indept grade credits taughtby cozy idle busy honors reportsto advisorteaches hours knows hasprof'.split()]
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
step('rules',*[A(r,'m',p_) for r,p_ in RS])
facts=[A('(enrolled st%d %s)'%w) for w in [(1,'c1'),(1,'c2'),(2,'c1'),(3,'c3'),(1,'(sectionfn c1 2)')]]
facts+=[A('(teaches pr%d c%d)'%w) for w in [(1,1),(2,2),(3,3)]]+[A('(teaches (advisorfn st1) c1)'),A('(teaches (advisorfn st2) c3)')]
facts+=[A('(indept pr1 dp1)'),A('(indept pr2 dp1)'),A('(indept pr3 dp2)'),A('(indept (chairfn dp1) dp1)')]
facts+=[A('(credits c1 3)'),A('(credits c2 4)'),A('(credits c3 2)'),A('(credits (sectionfn c1 2) 5)'),A('(grade st1 c1 95)'),A('(grade st2 c1 70)'),A('(grade st3 c3 90)')]
step('facts2',*facts)
RULED=[('(?PR st1 ?X)','(?PR ?X)'),('(?PR ?X c1)','(?PR ?X)'),('(?PR (advisorfn st1) ?X)','(?PR ?X)'),('(?PR ?X (advisorfn st1))','(?PR ?X)'),
('(#$and (#$arg1Isa ?PR student) (?PR st2 ?Y))','(?PR ?Y)'),('(#$and (#$isa ?PR #$UnaryPredicate) (#$arg1Isa ?PR student) (?PR st1))','?PR'),
('(#$and (#$resultIsa ?F professor) (#$natFunction ?N ?F))','(?F ?N)'),('(#$and (#$isa ?F #$ReifiableFunction) (#$arg1Isa ?F student) (#$termOfUnit ?N (?F st1)))','(?F ?N)'),
('(#$and (#$isa ?S student) (#$equals ?A (advisorfn ?S)) (teaches ?A ?C))','(?S ?C)'),('(#$and (#$isa ?S student) (teaches (advisorfn ?S) ?C))','(?S ?C)'),
('(#$and (#$isa ?S student) (#$isa (advisorfn ?S) professor))','?S'),('(#$and (advises ?A ?S) (#$natArgument ?A 1 ?S))','(?A ?S)'),
('(#$and (advises ?A ?S) (#$termOfUnit ?A ?F))','(?A ?F)'),('(#$and (enrolled ?S ?C) (#$natFunction ?C sectionfn))','(?S ?C)'),
('(#$and (enrolled ?S ?C) (#$natArgument ?C 2 ?N))','(?S ?N)'),('(#$and (teaches ?P ?C) (#$natFunction ?P ?F))','(?P ?F)'),
('(#$and (teaches ?P ?C) (#$unknownSentence (#$natFunction ?P advisorfn)))','(?P ?C)'),
('(#$and (#$isa ?C course) (#$thereExistExactly 1 ?P (teaches ?P ?C)))','?C'),('(#$and (#$isa ?S student) (#$thereExistAtLeast 2 ?C (enrolled ?S ?C)))','?S'),
('(#$and (#$isa ?D dept) (#$evaluate ?N (#$CardinalityFn (#$TheSetOf ?P (indept ?P ?D)))))','(?D ?N)'),
('(#$and (grade ?S ?C ?G) (#$evaluate ?H (#$PlusFn ?G 5)) (#$greaterThan ?H 96))','(?S ?H)'),('(#$and (credits ?C ?N) (#$evaluate ?T (#$TimesFn ?N ?N)))','(?C ?T)'),
('(#$different (advisorfn st1) (advisorfn st2))',':y'),('(#$equals (advisorfn st1) (advisorfn st1))',':y'),
('(#$and (#$isa ?S student) (#$different ?S st1) (advises (advisorfn st1) ?S))','?S'),
('(#$and (#$genls ?COL course) (#$isa ?X ?COL) (teaches ?P ?X))','(?COL ?X ?P)'),('(#$and (#$argIsa ?PR 2 course) (?PR ?X c3))','(?PR ?X)'),
('(#$and (#$isa ?PR #$TernaryPredicate) (?PR st1 ?A ?B))','(?PR ?A ?B)'),('(#$and (#$arg3Isa ?PR #$Integer) (?PR st1 c1 ?N))','(?PR ?N)')]
def R3(q,t,d,mt='m'): return '(sort (mapcar (function prin1-to-string) (new-cyc-query %s %s (quote (:return (:template %s) :max-time 15 :max-transformation-depth %d)))) (function string<))'%(S(q),emit(mt),t,d)
def ask(tag,mt='m'):
    fs=[R3(q,t,d,mt) for q,t in RULED for d in (0,1,2)]
    for k in range(0,len(fs),3): step('%s%d'%(tag,k//3),*fs[k:k+3])
    step(tag+'n','(- (nart-count) *n0*)','(- (assertion-count) *a0*)')
step('n0','(progn (csetq *n0* (nart-count)) (csetq *a0* (assertion-count)) 0)')
ask('t')
step('c1',A('(enrolled st4 c2)'),U('(enrolled st3 c3)'),A('(grade st4 c2 99)'),A('(indept (advisorfn st4) dp2)'),U('(teaches pr1 c1)'))
ask('u')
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

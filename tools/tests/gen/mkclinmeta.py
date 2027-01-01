import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='clinmeta'
terms=[(n,'ClycCm'+n.capitalize()) for n in 'm m2 person doctor nurse patient ward drug illness headfn d1 d2 d3 d4 n1 n2 p1 p2 p3 p4 p5 p6 w1 w2 g1 g2 g3 i1 i2 i3'.split()]+[(n,'clycCm'+n.capitalize()) for n in 'treats caresfor treatedby inward worksin colleague supervises hasillness cures prescribed allergic cantake age dose senior busy idle sameward recovering atrisk chief urgent staff alerted knowsward expertin'.split()]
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
setup+=[A('(#$isa %s #$Collection)'%c,UV) for c in 'person doctor nurse patient ward drug illness'.split()]
setup+=[A('(#$genls %s #$Individual)'%c,UV) for c in 'person ward drug illness'.split()]+[A('(#$genls %s person)'%c,UV) for c in 'doctor nurse patient'.split()]
def bp(p,a,b): return [A('(#$isa %s #$BinaryPredicate)'%p,UV),A('(#$arg1Isa %s %s)'%(p,a),UV),A('(#$arg2Isa %s %s)'%(p,b),UV)]
def up(p,a): return [A('(#$isa %s #$UnaryPredicate)'%p,UV),A('(#$arg1Isa %s %s)'%(p,a),UV)]
setup+=bp('treats','doctor','patient')+bp('caresfor','person','patient')+bp('treatedby','patient','doctor')+bp('inward','patient','ward')+bp('worksin','person','ward')
setup+=bp('colleague','person','person')+bp('supervises','person','person')+bp('hasillness','patient','illness')+bp('cures','drug','illness')+bp('prescribed','patient','drug')
setup+=bp('allergic','patient','drug')+bp('cantake','patient','drug')+bp('age','person','#$Integer')+bp('sameward','patient','patient')+bp('knowsward','person','ward')+bp('expertin','doctor','illness')
setup+=[A('(#$isa dose #$TernaryPredicate)',UV),A('(#$arg1Isa dose patient)',UV),A('(#$arg2Isa dose drug)',UV),A('(#$arg3Isa dose #$Integer)',UV)]
for p_,a_ in [('senior','person'),('busy','doctor'),('idle','doctor'),('recovering','patient'),('atrisk','patient'),('chief','person'),('urgent','patient'),('staff','person'),('alerted','person')]: setup+=up(p_,a_)
setup+=[A('(#$genlPreds treats caresfor)',UV),A('(#$genlInverse treats treatedby)',UV),A('(#$isa supervises #$TransitiveBinaryPredicate)',UV),A('(#$negationPreds allergic cantake)',UV)]
setup+=[A('(#$isa headfn #$UnaryFunction)',UV),A('(#$isa headfn #$ReifiableFunction)',UV),A('(#$arg1Isa headfn ward)',UV),A('(#$resultIsa headfn doctor)',UV)]
step('setup',*setup)
facts=[A('(#$isa d%d doctor)'%k) for k in range(1,5)]+[A('(#$isa n%d nurse)'%k) for k in (1,2)]+[A('(#$isa p%d patient)'%k) for k in range(1,7)]
facts+=[A('(#$isa w%d ward)'%k) for k in (1,2)]+[A('(#$isa g%d drug)'%k) for k in (1,2,3)]+[A('(#$isa i%d illness)'%k) for k in (1,2,3)]
step('facts1',*facts)
facts=[A('(treats d%d p%d)'%w) for w in [(1,1),(1,2),(2,3),(3,4),(1,5)]]
facts+=[A('(inward p%d w%d)'%w) for w in [(1,1),(2,1),(3,2),(4,2),(5,1),(6,2)]]
facts+=[A('(worksin %s w%d)'%w) for w in [('d1',1),('d2',2),('d3',2),('n1',1),('n2',2),('d4',1)]]
facts+=[A('(colleague d1 d2)'),A('(colleague n1 d3)'),A('(supervises d1 n1)'),A('(supervises d2 d3)'),A('(supervises d3 n2)')]
step('facts2',*facts)
facts=[A('(hasillness p%d i%d)'%w) for w in [(1,1),(2,2),(3,1),(4,3),(5,2),(6,3)]]+[A('(cures g%d i%d)'%w) for w in [(1,1),(2,2),(3,3),(1,2)]]
facts+=[A('(prescribed p%d g%d)'%w) for w in [(1,1),(2,3),(3,2),(4,3),(5,1)]]+[A('(allergic p1 g2)'),A('(allergic p6 g3)')]
facts+=[A('(age %s %d)'%w) for w in [('p1',70),('p2',80),('p3',30),('p4',66),('p5',12),('p6',90),('d1',50)]]
step('facts3',*facts)
RS=['(#$implies (#$and (#$isa ?N nurse) (worksin ?N ?W) (inward ?P ?W)) (caresfor ?N ?P))',
'(#$implies (#$and (inward ?A ?W) (inward ?B ?W) (#$different ?A ?B)) (sameward ?A ?B))',
'(#$implies (#$and (hasillness ?P ?I) (prescribed ?P ?D) (cures ?D ?I)) (recovering ?P))',
'(#$implies (#$and (hasillness ?P ?I) (#$unknownSentence (#$thereExists ?D (#$and (prescribed ?P ?D) (cures ?D ?I))))) (atrisk ?P))',
'(#$implies (#$and (#$isa ?D doctor) (#$thereExistAtLeast 2 ?P (treats ?D ?P))) (busy ?D))',
'(#$implies (#$and (#$isa ?D doctor) (#$unknownSentence (#$thereExists ?P (treats ?D ?P)))) (idle ?D))',
'(#$implies (#$and (age ?P ?N) (#$greaterThan ?N 65)) (senior ?P))',
'(#$implies (#$and (#$isa ?P patient) (#$isa ?D drug) (#$unknownSentence (allergic ?P ?D))) (cantake ?P ?D))',
'(#$implies (#$and (supervises ?D ?X) (#$unknownSentence (#$thereExists ?S (supervises ?S ?D)))) (chief ?D))',
'(#$implies (#$isa ?W ward) (worksin (headfn ?W) ?W))',
'(#$implies (#$and (worksin ?P ?W) (#$different ?P (headfn ?W))) (supervises (headfn ?W) ?P))',
'(#$implies (#$and (prescribed ?P ?D) (age ?P ?N) (#$evaluate ?Q (#$TimesFn ?N 2))) (dose ?P ?D ?Q))',
'(#$implies (#$and (senior ?P) (atrisk ?P)) (urgent ?P))',
'(#$implies (#$or (#$isa ?X doctor) (#$isa ?X nurse)) (staff ?X))',
'(#$implies (#$and (caresfor ?S ?P) (urgent ?P)) (alerted ?S))',
'(#$implies (#$and (colleague ?A ?B) (worksin ?A ?W)) (knowsward ?B ?W))',
'(#$implies (#$and (treats ?D ?P) (hasillness ?P ?I)) (expertin ?D ?I))']
step('rules',*[A(r) for r in RS])
RULED=[('(?PR d1 p1)','?PR'),('(?PR d1 ?X)','(?PR ?X)'),('(?PR ?X p6)','(?PR ?X)'),('(?PR n1 ?X)','(?PR ?X)'),('(?PR p1)','?PR'),('(?PR (headfn w1) ?X)','(?PR ?X)'),
('(#$and (#$arg1Isa ?PR doctor) (?PR ?X ?Y))','(?PR ?X ?Y)'),('(#$and (#$arg2Isa ?PR ward) (?PR d4 ?Y))','(?PR ?Y)'),
('(#$and (#$genlPreds ?PR caresfor) (?PR ?X p1))','(?PR ?X)'),('(#$and (#$isa ?PR #$TransitiveBinaryPredicate) (?PR d2 ?Y))','(?PR ?Y)'),('(#$and (#$isa ?PR #$UnaryPredicate) (#$arg1Isa ?PR doctor) (?PR ?X))','(?PR ?X)'),
('(#$and (#$negationPreds ?PR ?Q) (?PR p1 ?D))','(?PR ?Q ?D)'),('(#$and (#$genlInverse ?PR ?Q) (?Q p1 d1))','(?PR ?Q)'),
('(#$and (#$isa ?X ?COL) (#$genls ?COL person) (senior ?X))','(?X ?COL)'),('(#$and (#$isa ?X ?COL) (#$genls ?COL person) (staff ?X))','(?X ?COL)'),
('(#$and (#$isa ?COL #$Collection) (#$genls ?COL person) (#$unknownSentence (#$thereExists ?X (#$and (#$isa ?X ?COL) (senior ?X)))))','?COL'),
('(#$and (#$arg1Isa ?PR patient) (#$arg2Isa ?PR drug) (?PR p6 ?D))','(?PR ?D)'),
('(#$not (?PR p1 g2))','?PR'),
('(#$relationInstanceExists treats d1 ?C)','?C'),('(#$relationExistsInstance treats ?C p1)','?C'),('(#$relationAllExists caresfor nurse ?C)','?C'),
('(#$and (#$resultIsa ?F doctor) (#$termOfUnit ?N (?F w2)))','(?F ?N)'),('(#$and (#$isa ?W ward) (#$equals ?H (headfn ?W)))','(?W ?H)'),
('(#$and (#$isa ?W ward) (worksin (headfn ?W) ?W))','?W'),('(#$and (#$isa ?W ward) (#$isa (headfn ?W) doctor))','?W'),
('(#$and (#$isa ?W ward) (supervises (headfn ?W) ?X) (#$isa ?X nurse))','(?W ?X)'),
('(#$and (#$isa ?P patient) (#$thereExistExactly 1 ?D (cantake ?P ?D)))','?P'),('(#$and (#$isa ?P patient) (#$thereExistAtLeast 3 ?D (cantake ?P ?D)))','?P'),
('(#$and (#$isa ?D doctor) (#$thereExistAtMost 1 ?P (treats ?D ?P)))','?D'),
('(#$and (#$isa ?D drug) (#$unknownSentence (#$thereExists ?P (prescribed ?P ?D))))','?D'),
('(#$and (#$isa ?I illness) (#$evaluate ?N (#$CardinalityFn (#$TheSetOf ?P (hasillness ?P ?I)))))','(?I ?N)')]
def R3(q,t,d,mt='m'): return '(sort (mapcar (function prin1-to-string) (new-cyc-query %s %s (quote (:return (:template %s) :max-time 15 :max-transformation-depth %d)))) (function string<))'%(S(q),emit(mt),t,d)
def ask(tag,mt='m'):
    fs=[R3(q,t,d,mt) for q,t in RULED for d in (0,1,2)]
    for k in range(0,len(fs),3): step('%s%d'%(tag,k//3),*fs[k:k+3])
    step(tag+'n','(- (nart-count) *n0*)','(- (assertion-count) *a0*)')
step('n0','(progn (csetq *n0* (nart-count)) (csetq *a0* (assertion-count)) 0)')
ask('t')
step('c1',U('(prescribed p2 g3)'),A('(prescribed p2 g2)'),A('(treats d4 p6)'),U('(allergic p1 g2)'),A('(age p3 77)'))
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

import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='delscen'
terms=[(n,'ClycDl'+n.capitalize()) for n in 'm m2 parcel fragileparcel courier zone p1 p2 p3 p4 p5 p6 p9 c1 c2 c3 z1 z2 bike1'.split()]+[(n,'clycDl'+n.capitalize()) for n in 'deliverable damaged assigned responsible onleave dest covers candidate uses sole weight heavy needsvan late flagged vip warned'.split()]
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
setup+=[A('(#$isa %s #$Collection)'%c,UV) for c in 'parcel fragileparcel courier zone'.split()]+[A('(#$genls %s #$Individual)'%c,UV) for c in 'parcel courier zone'.split()]+[A('(#$genls fragileparcel parcel)',UV),A('(#$isa bike1 #$Individual)',UV)]
def bp(p,a,b): return [A('(#$isa %s #$BinaryPredicate)'%p,UV),A('(#$arg1Isa %s %s)'%(p,a),UV),A('(#$arg2Isa %s %s)'%(p,b),UV)]
def up(p,a): return [A('(#$isa %s #$UnaryPredicate)'%p,UV),A('(#$arg1Isa %s %s)'%(p,a),UV)]
setup+=bp('assigned','courier','parcel')+bp('responsible','courier','parcel')+bp('dest','parcel','zone')+bp('covers','courier','zone')+bp('candidate','courier','parcel')
setup+=bp('uses','courier','#$Individual')+bp('sole','courier','parcel')+bp('weight','parcel','#$Integer')
for p_,a_ in [('deliverable','parcel'),('damaged','parcel'),('onleave','courier'),('heavy','parcel'),('needsvan','parcel'),('late','parcel'),('flagged','parcel'),('vip','parcel'),('warned','courier')]: setup+=up(p_,a_)
step('setup',*setup)
facts=[A('(#$isa p%d parcel)'%k) for k in (1,2,3,9)]+[A('(#$isa p%d fragileparcel)'%k) for k in (4,5,6)]+[A('(#$isa c%d courier)'%k) for k in (1,2,3)]+[A('(#$isa z%d zone)'%k) for k in (1,2)]
step('facts1',*facts)
R1='(#$implies (#$isa ?P parcel) (deliverable ?P))'
R2='(#$implies (#$and (assigned ?C ?P) (#$isa ?C courier)) (responsible ?C ?P))'
R3='(#$implies (#$and (deliverable ?P) (dest ?P ?Z) (covers ?C ?Z)) (candidate ?C ?P))'
R4='(#$implies (#$and (candidate ?C ?P) (#$unknownSentence (#$thereExists ?D (#$and (candidate ?D ?P) (#$different ?C ?D))))) (sole ?C ?P))'
R5='(#$implies (#$and (weight ?P ?W) (#$greaterThan ?W 20)) (heavy ?P))'
R6='(#$implies (heavy ?P) (needsvan ?P))'
R7='(#$implies (late ?P) (flagged ?P))'
R8='(#$implies (#$and (responsible ?C ?P) (flagged ?P)) (warned ?C))'
step('rules',A(R1),A(R2),A(R3),A(R4),A(R5),A(R6),A(R7,'m',FW),A(R8))
step('exc',A('(#$exceptWhen (damaged ?P) %s)'%R1),A('(#$exceptFor p9 %s)'%R1),A('(#$exceptWhen (onleave ?C) %s)'%R2),
 A('(#$exceptWhen (#$and (#$isa ?P fragileparcel) (uses ?C bike1)) %s)'%R3),A('(#$exceptFor p3 %s)'%R5),A('(#$exceptWhen (#$isa ?P fragileparcel) %s)'%R6),A('(#$exceptWhen (vip ?P) %s)'%R7))
facts=[A('(damaged p1)'),A('(assigned c1 p1)'),A('(assigned c1 p2)'),A('(assigned c2 p4)'),A('(assigned c3 p5)'),A('(onleave c3)')]
facts+=[A('(dest p%d z%d)'%w) for w in [(1,1),(2,1),(3,2),(4,1),(5,2),(6,2),(9,1)]]+[A('(covers c1 z1)'),A('(covers c2 z1)'),A('(covers c2 z2)'),A('(covers c3 z2)'),A('(uses c2 bike1)')]
facts+=[A('(weight p%d %d)'%w) for w in [(1,30),(2,10),(3,50),(4,25),(5,5),(6,40)]]+[A('(vip p4)'),A('(late p2)'),A('(late p4)'),A('(late p6)')]
step('facts2',*facts)
RULED=[('(deliverable ?P)','?P'),('(deliverable p9)',':y'),('(deliverable p1)',':y'),('(responsible ?C ?P)','(?C ?P)'),('(candidate ?C ?P)','(?C ?P)'),('(candidate c2 ?P)','?P'),
('(sole ?C ?P)','(?C ?P)'),('(heavy ?P)','?P'),('(needsvan ?P)','?P'),('(flagged ?P)','?P'),('(warned ?C)','?C'),
('(#$and (deliverable ?P) (heavy ?P))','?P'),('(#$and (candidate ?C ?P) (responsible ?C ?P))','(?C ?P)'),
('(#$and (#$isa ?P parcel) (#$unknownSentence (deliverable ?P)))','?P'),('(#$and (#$isa ?P parcel) (#$unknownSentence (#$thereExists ?C (candidate ?C ?P))))','?P'),
('(#$and (#$isa ?C courier) (#$thereExistAtLeast 2 ?P (candidate ?C ?P)))','?C'),('(#$exceptWhen ?X ?R)',':y'),('(#$exceptFor ?X ?R)','?X'),
('(#$and (flagged ?P) (#$isa ?P fragileparcel))','?P'),('(#$and (needsvan ?P) (dest ?P ?Z))','(?P ?Z)'),('(#$or (heavy ?P) (flagged ?P))','?P'),
('(#$not (deliverable ?P))','?P'),('(#$not (heavy p3))',':y')]
def ask(tag,mt='m'):
    fs=[R(q,t,d,mt) for q,t in RULED for d in (0,1,2)]
    for k in range(0,len(fs),3): step('%s%d'%(tag,k//3),*fs[k:k+3])
    step(tag+'n','(- (nart-count) *n0*)','(- (assertion-count) *a0*)')
step('n0','(progn (csetq *n0* (nart-count)) (csetq *a0* (assertion-count)) 0)')
ask('t')
step('c1',A('(damaged p2)'),U('(damaged p1)'),A('(onleave c1)'),U('(onleave c3)'),A('(vip p2)'),A('(late p5)'),U('(uses c2 bike1)'),A('(uses c3 bike1)'))
ask('u')
step('c2',A('(damaged p4)','m2'),A('(#$exceptFor p6 %s)'%R5,'m2'),A('(vip p6)','m2'),A('(late p1)','m2'))
ask('v','m2')
step('c3',U('(#$exceptWhen (damaged ?P) %s)'%R1),U('(#$exceptFor p3 %s)'%R5),'(cyc-kill *c2*)')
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

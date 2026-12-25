import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='eqscen'
terms=[(n,'ClycEq'+n.capitalize()) for n in 'm m2 agent city ann bob cal dee alias1 alias2 spy rome oslo'.split()]+[('mentorFn','ClycEqMentorFn')]+[(n,'clycEq'+n[0].upper()+n[1:]) for n in 'likes livesIn sameAs age mentor neighbor rival'.split()]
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
def R(q,t='?X',d=1,mt='m'): return '(sort (mapcar (function prin1-to-string) (new-cyc-query %s %s %s)) (function string<))'%(S(q),emit(mt),props(t,d))
setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa m2 #$Microtheory)',UV),A('(#$genlMt m2 m)',UV)]
setup+=[A('(#$isa %s #$Collection)'%c,UV) for c in 'agent city'.split()]+[A('(#$genls %s #$Individual)'%c,UV) for c in 'agent city'.split()]
def bp(p,a,b): return [A('(#$isa %s #$BinaryPredicate)'%p,UV),A('(#$arg1Isa %s %s)'%(p,a),UV),A('(#$arg2Isa %s %s)'%(p,b),UV)]
setup+=bp('likes','agent','agent')+bp('livesIn','agent','city')+bp('sameAs','agent','agent')+bp('age','agent','#$Integer')+bp('mentor','agent','agent')+bp('neighbor','agent','agent')+bp('rival','agent','agent')
setup+=[A('(#$isa mentorFn #$UnaryFunction)',UV),A('(#$isa mentorFn #$ReifiableFunction)',UV),A('(#$arg1Isa mentorFn agent)',UV),A('(#$resultIsa mentorFn agent)',UV)]
step('setup',*setup)
facts=[A('(#$isa %s agent)'%x) for x in 'ann bob cal dee alias1 alias2 spy'.split()]+[A('(#$isa %s city)'%x) for x in 'rome oslo'.split()]
facts+=[A('(likes ann bob)'),A('(likes bob cal)'),A('(likes alias1 dee)'),A('(livesIn ann rome)'),A('(livesIn bob rome)'),A('(livesIn cal oslo)'),A('(livesIn alias2 oslo)'),A('(age ann 30)'),A('(age bob 30)'),A('(age cal 41)'),A('(mentor ann (mentorFn ann))'),A('(likes (mentorFn ann) cal)')]
step('facts',*facts)
RS=['(#$implies (#$and (livesIn ?X ?C) (livesIn ?Y ?C) (#$different ?X ?Y)) (neighbor ?X ?Y))',
'(#$implies (sameAs ?X ?Y) (#$equals ?X ?Y))',
'(#$implies (#$and (age ?X ?N) (age ?Y ?N) (#$not (#$equals ?X ?Y))) (rival ?X ?Y))',
'(#$implies (#$and (mentor ?X ?M) (mentor ?Y ?M) (likes ?X ?Y)) (#$equals ?X ?Y))']
step('rules',*[A(r) for r in RS])
QS=[('(#$equals ann ann)',':y'),('(#$equals ann bob)',':y'),('(#$equals ann alias1)',':y'),('(#$equals alias1 ann)',':y'),('(#$equals ?X ann)','?X'),('(#$equals ann ?X)','?X'),('(#$equals ?X ?Y)',':y'),
('(#$different ann bob)',':y'),('(#$different ann alias1)',':y'),('(#$different ann ann)',':y'),('(#$not (#$equals ann bob))',':y'),('(#$not (#$equals ann alias1))',':y'),('(#$not (#$different ann bob))',':y'),
('(likes ann ?X)','?X'),('(likes alias1 ?X)','?X'),('(likes ?X dee)','?X'),('(livesIn alias1 ?C)','?C'),('(livesIn ?X oslo)','?X'),('(#$isa alias1 agent)',':y'),
('(neighbor ?X ?Y)','(?X ?Y)'),('(neighbor ann ?Y)','?Y'),('(rival ?X ?Y)','(?X ?Y)'),
('(#$and (likes ?X ?Y) (#$equals ?Y bob))','?X'),('(#$and (#$equals ?Y bob) (likes ?X ?Y))','?X'),('(#$and (likes ann ?X) (#$different ?X bob))','?X'),
('(#$equals (mentorFn ann) ?X)','?X'),('(#$equals ?X (mentorFn ann))','?X'),('(#$equals (mentorFn ann) (mentorFn ann))',':y'),('(#$equals (mentorFn ann) (mentorFn bob))',':y'),
('(#$equals 3 3)',':y'),('(#$equals 3 4)',':y'),('(#$equals "a" "a")',':y'),('(#$equals (#$PlusFn 1 2) 3)',':y'),('(#$equals ?X (#$PlusFn 1 2))','?X'),('(#$different 3 4 5)',':y'),('(#$different 3 4 3)',':y'),('(#$different ann bob cal)',':y'),
('(#$thereExists ?Y (#$and (likes ann ?Y) (#$equals ?Y bob)))',':y'),('(#$unknownSentence (#$equals ann alias1))',':y'),('(sameAs ?X ?Y)','(?X ?Y)')]
def ask(tag,mt='m',ds=(0,1)):
    fs=[R(q,t,d,mt) for q,t in QS for d in ds]
    for k in range(0,len(fs),10): step('%s%d'%(tag,k//10),*fs[k:k+10])
ask('t')
step('c1',A('(#$equals ann alias1)'),A('(sameAs cal alias2)'),A('(#$different ann spy)'),A('(#$equals bob spy)'))
ask('u')
step('c2',A('(#$equals ann bob)'),A('(#$equals rome oslo)'),A('(#$equals ann rome)'),A('(#$not (#$equals ann cal))'),A('(#$equals 3 4)'),A('(#$equals 3 3)'),A('(#$different ann ann)'),A('(mentor bob (mentorFn ann))'),A('(#$equals alias1 alias2)','m2'))
ask('v','m2')
step('c3',U('(#$equals ann alias1)'),U('(sameAs cal alias2)'),'(cyc-kill *spy*)','(cyc-kill *alias2*)')
ask('x')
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

import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='hypscen'
terms=[(n,'ClycHy'+n.capitalize()) for n in 'm m2 staff manager project tool s1 s2 s3 s4 s5 s9 j1 j2 j3 t1 t2'.split()]+[(n,'clycHy'+n[0].upper()+n[1:]) for n in 'worksOn leads uses knows canHelp boss level busy senior idle risky'.split()]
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
def props(t,d=1,c=''): return '(quote (:return (:template %s) :max-transformation-depth %d%s))'%(t,d,c)
CS=' :conditional-sentence? t'
def R(q,t='?X',d=1,mt='m',c=''): return '(sort (mapcar (function prin1-to-string) (new-cyc-query %s %s %s)) (function string<))'%(S(q),emit(mt),props(t,d,c))
def C(d): return '(:conditional-sentence? t :max-transformation-depth %d)'%d
setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa m2 #$Microtheory)',UV),A('(#$genlMt m2 m)',UV)]
setup+=[A('(#$isa %s #$Collection)'%c,UV) for c in 'staff manager project tool'.split()]+[A('(#$genls %s #$Individual)'%c,UV) for c in 'staff project tool'.split()]+[A('(#$genls manager staff)',UV)]
def bp(p,a,b): return [A('(#$isa %s #$BinaryPredicate)'%p,UV),A('(#$arg1Isa %s %s)'%(p,a),UV),A('(#$arg2Isa %s %s)'%(p,b),UV)]
setup+=bp('worksOn','staff','project')+bp('leads','staff','project')+bp('uses','project','tool')+bp('knows','staff','tool')+bp('canHelp','staff','project')+bp('boss','staff','staff')+bp('level','staff','#$Integer')
for u_ in 'busy senior idle risky'.split(): setup+=[A('(#$isa %s #$UnaryPredicate)'%u_,UV)]
step('setup',*setup)
facts=[A('(#$isa s%d staff)'%k) for k in (1,2,3,4)]+[A('(#$isa s5 manager)')]+[A('(#$isa j%d project)'%k) for k in (1,2,3)]+[A('(#$isa t%d tool)'%k) for k in (1,2)]
facts+=[A('(worksOn s1 j1)'),A('(worksOn s2 j1)'),A('(worksOn s2 j2)'),A('(leads s5 j1)'),A('(uses j1 t1)'),A('(uses j2 t2)'),A('(uses j3 t1)'),A('(knows s3 t1)'),A('(knows s1 t2)'),A('(level s1 3)'),A('(level s2 7)'),A('(level s5 9)')]
step('facts',*facts)
RS=['(#$implies (#$and (worksOn ?S ?J) (worksOn ?S ?K) (#$different ?J ?K)) (busy ?S))',
'(#$implies (#$and (knows ?S ?T) (uses ?J ?T)) (canHelp ?S ?J))',
'(#$implies (leads ?S ?J) (worksOn ?S ?J))',
'(#$implies (#$and (leads ?B ?J) (worksOn ?S ?J) (#$different ?B ?S)) (boss ?B ?S))',
'(#$implies (#$and (level ?S ?N) (#$greaterThan ?N 5)) (senior ?S))',
'(#$implies (#$and (#$isa ?S staff) (#$unknownSentence (#$thereExists ?J (worksOn ?S ?J)))) (idle ?S))',
'(#$implies (#$and (#$isa ?J project) (#$unknownSentence (#$thereExists ?S (leads ?S ?J)))) (risky ?J))']
step('rules',*[A(r) for r in RS])
HY=[ # closed hypotheticals
'(#$implies (worksOn s1 j2) (busy s1))','(#$implies (worksOn s3 j2) (busy s3))','(#$implies (#$and (worksOn s3 j2) (worksOn s3 j3)) (busy s3))',
'(#$implies (knows s4 t1) (canHelp s4 j1))','(#$implies (knows s4 t1) (canHelp s4 j2))','(#$implies (uses j2 t1) (canHelp s3 j2))',
'(#$implies (leads s3 j2) (worksOn s3 j2))','(#$implies (leads s3 j2) (boss s3 s2))','(#$implies (leads s3 j2) (boss s3 s1))','(#$implies (leads s1 j2) (busy s1))',
'(#$implies (level s3 8) (senior s3))','(#$implies (level s3 2) (senior s3))','(#$implies (worksOn s3 j3) (idle s3))','(#$implies (leads s3 j2) (risky j2))','(#$implies (leads s3 j3) (risky j2))',
'(#$implies (#$isa s9 staff) (idle s9))','(#$implies (#$isa s9 manager) (#$isa s9 staff))','(#$implies (#$and (#$isa s9 staff) (worksOn s9 j1)) (boss s5 s9))',
'(#$implies (busy s1) (busy s1))','(#$implies (worksOn s1 j2) (worksOn s1 j1))','(#$implies (worksOn s1 j2) (worksOn s4 j1))','(#$implies (#$not (worksOn s1 j1)) (idle s1))',
'(#$implies (#$or (worksOn s1 j2) (worksOn s1 j3)) (busy s1))','(#$implies (worksOn s1 j2) (#$and (busy s1) (canHelp s1 j2)))','(#$implies (worksOn s1 j2) (#$or (busy s1) (idle s1)))',
'(#$implies (worksOn s1 j2) (#$implies (worksOn s1 j3) (busy s1)))','(#$implies (leads s4 j3) (#$thereExists ?X (boss s4 ?X)))','(#$implies (#$and (leads s4 j3) (worksOn s1 j3)) (#$thereExists ?X (boss s4 ?X)))']
OPEN=[('(#$implies (worksOn s1 j2) (busy ?X))','?X'),('(#$implies (knows s4 t1) (canHelp s4 ?J))','?J'),('(#$implies (leads s3 j2) (boss ?B ?S))','(?B ?S)'),('(#$implies (level s4 6) (senior ?S))','?S'),
('(#$implies (worksOn ?S j2) (busy ?S))','?S'),('(#$implies (#$isa ?S manager) (#$isa ?S staff))','?S'),('(#$forAll ?S (#$implies (#$isa ?S manager) (#$isa ?S staff)))',':y'),
('(#$forAll ?S (#$implies (leads ?S j1) (worksOn ?S j1)))',':y'),('(#$forAll ?S (#$implies (worksOn ?S j1) (leads ?S j1)))',':y'),('(#$forAll ?S (#$implies (#$isa ?S staff) (senior ?S)))',':y'),
('(#$and (#$isa ?S staff) (#$implies (worksOn ?S j3) (busy ?S)))','?S'),('(#$thereExists ?J (#$implies (worksOn s1 ?J) (busy s1)))',':y')]
def ask(tag,mt='m'):
    fs=[Q(q,mt,d) for q in HY for d in (D1,C(0),C(1),C(2))]
    for k in range(0,len(fs),28): step('%sh%d'%(tag,k//28),*fs[k:k+28])
    fs=[R(q,t,d,mt,c) for q,t in OPEN for d,c in ((1,''),(1,CS),(2,CS))]
    for k in range(0,len(fs),9): step('%so%d'%(tag,k//9),*fs[k:k+9])
    step(tag+'p',*[Q(q,mt,p) for q in ['(#$implies (worksOn s1 j2) (busy s1))','(#$implies (knows s4 t1) (canHelp s4 j1))'] for p in ['(:conditional-sentence? nil :max-transformation-depth 1)','(:max-transformation-depth 1 :conditional-sentence? t :allow-indeterminate-results? nil)','(:max-transformation-depth 1 :conditional-sentence? t :inference-mode :minimal)','(:conditional-sentence? t :max-transformation-depth 1 :max-number 1)','(:conditional-sentence? t :max-transformation-depth 1 :return :supports)']])
    step(tag+'k',*[Q(q,mt,D1) for q in ['(busy s1)','(worksOn s3 j2)','(canHelp s4 j1)','(#$isa s9 staff)','(boss ?X ?Y)','(idle ?X)','(risky ?X)']])
ask('t')
step('c1',A('(worksOn s1 j2)'),A('(leads s3 j2)'),U('(knows s3 t1)'),A('(level s4 6)'))
ask('u')
step('c2',A('(worksOn s4 j3)','m2'),A('(#$not (worksOn s3 j3))','m2'),A('(uses j2 t1)','m2'))
ask('v','m2')
step('c3','(cyc-kill *t2*)','(cyc-kill *s2*)')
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

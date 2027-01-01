import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='skprops'
terms=[(n,'ClycSp'+n.capitalize()) for n in 'm m2 person city house a1 a2 a3 a4 h1 h2 h3 t1 t2 t3'.split()]+[(n,'clycSp'+n.capitalize()) for n in 'livesin locatedin mayor hasmother governedby empty motherhomeless granny official cared sibling'.split()]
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
setup+=[A('(#$isa %s #$Collection)'%c,UV) for c in 'person city house'.split()]+[A('(#$genls %s #$Individual)'%c,UV) for c in 'person city house'.split()]
def bp(p,a,b): return [A('(#$isa %s #$BinaryPredicate)'%p,UV),A('(#$arg1Isa %s %s)'%(p,a),UV),A('(#$arg2Isa %s %s)'%(p,b),UV)]
def up(p,a): return [A('(#$isa %s #$UnaryPredicate)'%p,UV),A('(#$arg1Isa %s %s)'%(p,a),UV)]
setup+=bp('livesin','person','house')+bp('locatedin','house','city')+bp('mayor','city','person')+bp('hasmother','person','person')+bp('governedby','person','person')
setup+=bp('granny','person','person')+bp('sibling','person','person')+up('empty','city')+up('motherhomeless','person')+up('official','person')+up('cared','person')
step('setup',*setup)
RS=[('(#$implies (#$isa ?P person) (#$thereExists ?M (#$and (#$isa ?M person) (hasmother ?P ?M))))',''),
('(#$implies (#$isa ?C city) (#$thereExists ?P (mayor ?C ?P)))',FW),
('(#$implies (mayor ?C ?P) (official ?P))',FW),
('(#$implies (#$and (livesin ?P ?H) (locatedin ?H ?C) (mayor ?C ?M)) (governedby ?P ?M))',''),
('(#$implies (#$and (#$isa ?C city) (#$unknownSentence (#$thereExists ?H (locatedin ?H ?C)))) (empty ?C))',''),
('(#$implies (#$and (hasmother ?P ?M) (#$unknownSentence (#$thereExists ?H (livesin ?M ?H)))) (motherhomeless ?P))',''),
('(#$implies (#$and (hasmother ?P ?M) (hasmother ?M ?G)) (granny ?P ?G))',''),
('(#$implies (#$and (governedby ?P ?M) (official ?M)) (cared ?P))',''),
('(#$implies (#$and (hasmother ?A ?M) (hasmother ?B ?M) (#$different ?A ?B)) (sibling ?A ?B))','')]
step('rules',*[A(r,'m',p_) for r,p_ in RS])
facts=[A('(#$isa a%d person)'%k) for k in (1,2,3,4)]+[A('(#$isa h%d house)'%k) for k in (1,2,3)]+[A('(#$isa t%d city)'%k) for k in (1,2,3)]
facts+=[A('(livesin a1 h1)'),A('(livesin a2 h1)'),A('(livesin a3 h2)'),A('(locatedin h1 t1)'),A('(locatedin h2 t2)'),A('(locatedin h3 t2)'),A('(hasmother a1 a4)'),A('(hasmother a2 a4)'),A('(livesin a4 h3)')]
step('facts',*facts)
QS=['(hasmother ?P ?M)','(hasmother a1 ?M)','(hasmother a3 ?M)','(mayor ?C ?P)','(mayor t1 ?P)','(official ?P)','(governedby ?P ?M)','(governedby a1 ?M)','(empty ?C)',
'(motherhomeless ?P)','(motherhomeless a3)','(granny ?P ?G)','(granny a1 ?G)','(cared ?P)','(sibling ?A ?B)','(sibling a1 ?B)','(#$isa ?X person)',
'(#$and (mayor ?C ?P) (#$isa ?P person))','(#$and (hasmother ?P ?M) (livesin ?M ?H))','(#$and (#$isa ?P person) (#$unknownSentence (cared ?P)))',
'(#$thereExists ?M (hasmother a3 ?M))','(#$and (governedby ?P ?M) (mayor ?C ?M) (empty ?C))','(#$termOfUnit ?N ?F)']
PS=['(:max-time 6 :max-transformation-depth 2 :new-terms-allowed? nil)','(:max-time 6 :max-transformation-depth 2 :allow-indeterminate-results? nil)','(:max-time 6 :max-transformation-depth 2 :max-number 2)',
'(:max-time 6 :max-transformation-depth 2 :answer-language :hl)','(:max-time 6 :max-transformation-depth 2 :result-uniqueness :proof)','(:max-time 6 :max-transformation-depth 2 :max-proof-depth 2)',
'(:max-time 6 :max-transformation-depth 3)','(:max-time 6 :max-transformation-depth 2 :transitive-closure-mode :all)','(:max-time 6 :max-transformation-depth 2 :productivity-limit 100)',
'(:max-time 6 :max-transformation-depth 2 :max-problem-count 50)','(:max-time 6 :max-number 20 :max-transformation-depth 2 :allow-hl-predicate-transformation? t)','(:max-time 6 :max-transformation-depth 2 :negation-by-failure? t)',
'(:max-time 6 :max-transformation-depth 1 :transformation-allowed? nil)','(:max-time 6 :max-transformation-depth 2 :probably-approximately-done 0.5)','(:max-time 6 :max-transformation-depth 2 :removal-backtracking-productivity-limit 10)',
'(:max-time 6 :max-transformation-depth 2 :intermediate-step-validation-level :all)']
QP=['(hasmother ?P ?M)','(mayor ?C ?P)','(governedby ?P ?M)','(motherhomeless ?P)','(granny a1 ?G)','(cared ?P)','(sibling ?A ?B)',
'(#$isa ?X person)','(#$and (mayor ?C ?P) (#$isa ?P person))','(#$and (#$isa ?P person) (#$unknownSentence (cared ?P)))','(#$thereExists ?M (hasmother a3 ?M))']
def ask(tag,mt='m'):
    for k,q in enumerate(QP):
        step('%s%d'%(tag,k),*[Q(q,mt,p_) for p_ in PS])
    step(tag+'n','(- (nart-count) *n0*)','(- (length (new-cyc-query (list #$isa (quote ?X) *person*) *m2* (quote (:max-transformation-depth 0)))) 4)')
step('n0','(progn (csetq *n0* (nart-count)) 0)')
ask('t')
step('kill',*['(cyc-kill *%s*)'%v_ for v_,_ in terms])
creates=['(csetq *%s* (cyc-create-new-ephemeral "%s"))'%t for t in terms]
body=creates+steps
open(T+name+'-steps.txt','w').write('\n'.join(body)+'\n')
hdr=['(in-package :clyc)',';; The same steps as %s-server.subl, both made from %s-steps.txt. Compare the (:TAG ...) lines.'%(name,name),
'(setf *inference-debug?* nil *print-circle* nil *print-pretty* nil *read-default-float-format* (quote double-float))',
"(defmacro pr (form) `(handler-case (print ,form) (error (e) (print (list :error ',(second form) (remove #\\Newline (princ-to-string e)))))))",
' '.join('(defvar *%s* nil)'%v for v,_ in terms)+' (defvar *n0* 0)']
open(T+name+'-clyc.lisp','w').write('\n'.join(hdr+body)+'\n')
open(T+name+'-server.subl','w').write('\n'.join(l.replace('(pr ','(print ',1) if l.startswith('(pr ') else l for l in body)+'\n(halt-cyc-image)\n')

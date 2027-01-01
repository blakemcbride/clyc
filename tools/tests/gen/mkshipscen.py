import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='shipscen'
terms=[(n,'ClycSh'+n.capitalize()) for n in 'm m2 port smallport ship cargoship tanker hazship cargo hazcargo company region homeportfn fleetfn p1 p2 p3 p4 r1 r2 r3 s1 s2 s3 s4 s5 g1 g2 g3 g4 c1 c2 c3'.split()]+[(n,'clycSh'+n.capitalize()) for n in 'docked owns carries connected reachable inregion subregion operatesin capacity weight partner registered flag overloaded half unloading direct mayuse plans assigned maydock'.split()]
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
setup+=[A('(#$isa %s #$Collection)'%c,UV) for c in 'port smallport ship cargoship tanker hazship cargo hazcargo company region'.split()]
setup+=[A('(#$genls %s #$Individual)'%c,UV) for c in 'port ship cargo company region'.split()]
setup+=[A('(#$genls %s %s)'%w,UV) for w in [('smallport','port'),('cargoship','ship'),('tanker','ship'),('hazship','ship'),('hazcargo','cargo')]]+[A('(#$disjointWith cargoship tanker)',UV)]
def bp(p,a,b): return [A('(#$isa %s #$BinaryPredicate)'%p,UV),A('(#$arg1Isa %s %s)'%(p,a),UV),A('(#$arg2Isa %s %s)'%(p,b),UV)]
def up(p,a): return [A('(#$isa %s #$UnaryPredicate)'%p,UV),A('(#$arg1Isa %s %s)'%(p,a),UV)]
setup+=bp('docked','ship','port')+bp('owns','company','ship')+bp('carries','ship','cargo')+bp('connected','port','port')+bp('reachable','port','port')+bp('inregion','port','region')
setup+=bp('subregion','region','region')+bp('operatesin','company','region')+bp('capacity','ship','#$Integer')+bp('weight','cargo','#$Integer')+bp('partner','company','company')
setup+=bp('registered','ship','port')+bp('flag','ship','region')+bp('half','ship','#$ScalarInterval')+bp('unloading','ship','port')+bp('direct','port','port')+bp('mayuse','company','ship')
setup+=bp('plans','company','ship')+bp('assigned','ship','cargo')+bp('maydock','ship','port')+up('overloaded','ship')
step('setup1',*setup)
setup=[A('(#$genlPreds connected reachable)',UV),A('(#$isa connected #$SymmetricBinaryPredicate)',UV),A('(#$isa reachable #$TransitiveBinaryPredicate)',UV),A('(#$isa subregion #$TransitiveBinaryPredicate)',UV),
A('(#$isa partner #$SymmetricBinaryPredicate)',UV),A('(#$transitiveViaArg inregion subregion 2)',UV)]
setup+=[A('(#$isa homeportfn #$UnaryFunction)',UV),A('(#$isa homeportfn #$ReifiableFunction)',UV),A('(#$arg1Isa homeportfn ship)',UV),A('(#$resultIsa homeportfn port)',UV)]
setup+=[A('(#$isa fleetfn #$UnaryFunction)',UV),A('(#$isa fleetfn #$ReifiableFunction)',UV),A('(#$isa fleetfn #$CollectionDenotingFunction)',UV),A('(#$arg1Isa fleetfn company)',UV),A('(#$resultIsa fleetfn #$Collection)',UV),A('(#$resultGenl fleetfn ship)',UV)]
step('setup2',*setup)
facts=[A('(#$isa p%d port)'%k) for k in (1,2,3)]+[A('(#$isa p4 smallport)')]+[A('(#$isa r%d region)'%k) for k in (1,2,3)]
facts+=[A('(#$isa s1 cargoship)'),A('(#$isa s2 cargoship)'),A('(#$isa s3 tanker)'),A('(#$isa s4 tanker)'),A('(#$isa s5 ship)')]
facts+=[A('(#$isa g1 cargo)'),A('(#$isa g2 cargo)'),A('(#$isa g3 hazcargo)'),A('(#$isa g4 hazcargo)')]+[A('(#$isa c%d company)'%k) for k in (1,2,3)]
step('facts1',*facts)
facts=[A('(subregion r1 r3)'),A('(subregion r2 r3)')]+[A('(inregion p%d r%d)'%w) for w in [(1,1),(2,1),(3,2),(4,2)]]
facts+=[A('(owns c%d s%d)'%w) for w in [(1,1),(1,3),(2,2),(2,4),(3,5)]]+[A('(docked s%d p%d)'%w) for w in [(1,1),(2,3),(3,1),(4,4),(5,2)]]
facts+=[A('(carries s%d g%d)'%w) for w in [(1,1),(1,3),(2,2),(3,4),(4,1)]]
facts+=[A('(weight g%d %d)'%w) for w in [(1,100),(2,500),(3,50),(4,900)]]+[A('(capacity s%d %d)'%w) for w in [(1,80),(2,1000),(3,1000),(4,90),(5,10)]]
facts+=[A('(connected p1 p2)'),A('(connected p2 p3)'),A('(connected p3 p4)'),A('(partner c1 c2)'),A('(inregion (homeportfn s1) r1)'),A('(inregion (homeportfn s3) r2)')]
step('facts2',*facts)
RS=['(#$implies (owns ?C ?S) (#$isa ?S (fleetfn ?C)))',
'(#$implies (#$and (docked ?S ?P) (inregion ?P ?R) (owns ?C ?S)) (operatesin ?C ?R))',
'(#$implies (#$and (carries ?S ?G) (#$isa ?G hazcargo)) (#$isa ?S hazship))',
'(#$implies (#$and (#$isa ?S hazship) (#$isa ?P smallport)) (#$not (maydock ?S ?P)))',
'(#$implies (#$isa ?S ship) (registered ?S (homeportfn ?S)))',
'(#$implies (#$and (registered ?S ?P) (inregion ?P ?R)) (flag ?S ?R))',
'(#$implies (#$and (carries ?S ?G) (weight ?G ?W) (capacity ?S ?K) (#$greaterThan ?W ?K)) (overloaded ?S))',
'(#$implies (#$and (capacity ?S ?K) (#$evaluate ?H (#$QuotientFn ?K 2))) (half ?S ?H))',
'(#$exceptWhen (#$isa ?S tanker) (#$implies (#$and (#$isa ?S ship) (docked ?S ?P)) (unloading ?S ?P)))',
'(#$implies (#$and (reachable ?A ?B) (#$assertedSentence (connected ?A ?B))) (direct ?A ?B))',
'(#$implies (#$and (partner ?C ?D) (owns ?D ?S)) (mayuse ?C ?S))',
'(#$implies (#$and (#$isa ?C company) (#$ist m2 (owns ?C ?S)) (#$unknownSentence (owns ?C ?S))) (plans ?C ?S))',
'(#$implies (#$isa ?S cargoship) (#$thereExists ?G (#$and (#$isa ?G cargo) (assigned ?S ?G))))',
'(#$implies (#$and (#$isa ?S ship) (#$isa ?P port) (docked ?S ?Q) (reachable ?Q ?P) (#$unknownSentence (#$not (maydock ?S ?P)))) (maydock ?S ?P))']
step('rules',*[A(r) for r in RS])
RULED=[('(#$isa ?S (fleetfn c1))','?S'),('(#$isa s1 (fleetfn ?C))','?C'),('(#$isa ?S hazship)','?S'),('(#$not (maydock ?S ?P))','(?S ?P)'),('(operatesin ?C ?R)','(?C ?R)'),
('(registered ?S ?P)','(?S ?P)'),('(flag ?S ?R)','(?S ?R)'),('(overloaded ?S)','?S'),('(half ?S ?H)','(?S ?H)'),('(unloading ?S ?P)','(?S ?P)'),('(direct ?A ?B)','(?A ?B)'),
('(reachable p1 ?B)','?B'),('(reachable ?A p4)','?A'),('(mayuse ?C ?S)','(?C ?S)'),('(plans ?C ?S)','(?C ?S)'),('(inregion ?P r3)','?P'),('(inregion p1 ?R)','?R'),
('(#$not (#$isa s1 tanker))',':y'),('(#$not (#$isa ?S tanker))','?S'),('(#$isa (homeportfn s1) ?C)','?C'),('(#$genls (fleetfn c1) ?X)','?X'),
('(#$and (#$isa ?S (fleetfn ?C)) (operatesin ?C ?R) (flag ?S ?R))','(?S ?C ?R)'),
('(#$and (#$isa ?S hazship) (docked ?S ?P) (inregion ?P ?R))','(?S ?R)'),
('(#$or (overloaded ?S) (#$isa ?S hazship))','?S'),
('(#$thereExists ?S (#$and (owns c1 ?S) (#$isa ?S tanker)))',':y'),
('(#$and (owns ?C ?S) (#$unknownSentence (#$isa ?S hazship)))','(?C ?S)'),
('(#$knownSentence (docked s1 ?P))','?P'),
('(#$and (reachable ?A ?B) (inregion ?A ?R) (inregion ?B ?R))','(?A ?B ?R)'),
('(maydock s3 ?P)','?P'),('(maydock s5 ?P)','?P'),('(maydock ?S p4)','?S'),
('(#$and (mayuse ?C ?S) (#$isa ?S hazship))','(?C ?S)'),
('(#$and (#$isa ?X ship) (#$unknownSentence (#$thereExists ?G (carries ?X ?G))))','?X'),
('(#$isa ?X port)','?X'),('(#$isa ?X #$Collection)',':y')]
def ask(tag,mt='m'):
    fs=[R(q,t,d,mt) for q,t in RULED for d in (0,1,2)]
    for k in range(0,len(fs),3): step('%s%d'%(tag,k//3),*fs[k:k+3])
    step(tag+'a',*[Q('(assigned %s ?G)'%s_,mt,D1) for s_ in 's1 s3 ?S'.split()])
ask('t')
step('c1',U('(carries s1 g3)'),A('(carries s5 g3)'),A('(connected p4 p1)'),U('(partner c1 c2)'),A('(partner c1 c3)'),A('(capacity s1 800)'))
ask('u')
step('c2',A('(owns c3 s1)','m2'),A('(owns c2 s5)','m2'),A('(docked s5 p4)','m2'),A('(inregion (homeportfn s2) r2)','m2'))
ask('v','m2')
step('c3','(cyc-kill *c1*)','(cyc-kill *p2*)')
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

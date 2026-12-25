import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='macscen'
terms=[(n,'ClycMc'+n.capitalize()) for n in 'm m2 vehicle car sportscar truck engine wheel driver fueltype c1 c2 c3 c4 s1 s2 k1 k2 d1 d2 d3 petrol diesel e1'.split()]+[(n,'clycMc'+n.capitalize()) for n in 'haspart fuel likes owns fan roadworthy pollutes fast'.split()]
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
D0='(:max-transformation-depth 0)'
setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa m2 #$Microtheory)',UV),A('(#$genlMt m2 m)',UV)]
setup+=[A('(#$isa %s #$Collection)'%c,UV) for c in 'vehicle car sportscar truck engine wheel driver fueltype'.split()]+[A('(#$genls %s #$Individual)'%c,UV) for c in 'vehicle engine wheel driver fueltype'.split()]+[A('(#$genls car vehicle)',UV),A('(#$genls sportscar car)',UV),A('(#$genls truck vehicle)',UV),A('(#$disjointWith car truck)',UV)]
def bp(p,a,b): return [A('(#$isa %s #$BinaryPredicate)'%p,UV),A('(#$arg1Isa %s %s)'%(p,a),UV),A('(#$arg2Isa %s %s)'%(p,b),UV)]
setup+=bp('haspart','vehicle','#$Individual')+bp('fuel','vehicle','fueltype')+bp('likes','driver','vehicle')+bp('owns','driver','vehicle')+bp('fan','driver','vehicle')
for u_ in 'roadworthy pollutes fast'.split(): setup+=[A('(#$isa %s #$UnaryPredicate)'%u_,UV),A('(#$arg1Isa %s vehicle)'%u_,UV)]
step('setup',*setup)
facts=[A('(#$isa c1 car)'),A('(#$isa c2 car)'),A('(#$isa s1 sportscar)'),A('(#$isa k1 truck)'),A('(#$isa k2 truck)'),A('(#$isa d1 driver)'),A('(#$isa d2 driver)'),A('(#$isa petrol fueltype)'),A('(#$isa diesel fueltype)'),A('(#$isa e1 engine)'),A('(haspart k2 e1)'),A('(owns d2 k2)'),A('(likes d2 k1)')]
step('facts',*facts)
MS=['(#$relationAllExists haspart car engine)','(#$relationAllInstance fuel car petrol)','(#$relationInstanceAll likes d1 car)','(#$relationExistsAll owns driver car)','(#$relationAllExistsCount haspart car wheel 4)','(#$relationAll roadworthy car)','(#$relationInstanceExists haspart k1 engine)','(#$relationExistsInstance owns driver k1)','(#$relationAllExistsMin haspart truck wheel 6)','(#$relationAllInstance fuel truck diesel)','(#$relationAll fast sportscar)']
for i_,x_ in enumerate(MS): step('m%d'%i_,A(x_))
RS=['(#$implies (fuel ?X petrol) (pollutes ?X))','(#$implies (#$and (likes ?D ?X) (fast ?X)) (fan ?D ?X))']
step('rules',*[A(r_) for r_ in RS])
ALL=['(fuel ?X ?F)','(fuel c1 ?F)','(fuel ?X petrol)','(fuel s1 petrol)','(likes d1 ?X)','(likes ?D c1)','(likes ?D ?X)','(haspart c1 ?X)','(haspart ?V ?X)','(#$thereExists ?E (#$and (haspart c1 ?E) (#$isa ?E engine)))','(#$thereExists ?E (#$and (haspart k1 ?E) (#$isa ?E engine)))','(#$thereExists ?E (#$and (haspart k2 ?E) (#$isa ?E wheel)))','(#$thereExists ?E (haspart s1 ?E))','(roadworthy ?X)','(roadworthy s1)','(roadworthy k1)','(owns ?D c1)','(#$thereExists ?D (owns ?D c1))','(#$thereExists ?D (owns ?D k1))','(owns ?D ?V)','(fast ?X)','(pollutes ?X)','(fan ?D ?X)','(#$relationAllExists haspart car ?W)','(#$relationAllExists haspart ?C engine)','(#$relationAllExists haspart sportscar ?W)','(#$relationAllInstance fuel ?C ?F)','(#$relationAllInstance fuel sportscar ?F)','(#$relationInstanceAll likes ?D ?C)','(#$relationAllExistsCount haspart ?C ?W ?N)','(#$relationAllExistsCount haspart sportscar wheel ?N)','(#$relationAll ?P car)','(#$relationAll ?P sportscar)','(#$and (#$isa ?X car) (fuel ?X ?F))','(#$and (#$isa ?X vehicle) (#$unknownSentence (roadworthy ?X)))','(#$not (fuel c1 diesel))','(#$relationInstanceExists haspart ?V ?C)','(#$relationExistsInstance owns ?C ?V)','(#$relationExistsAll owns ?C ?V)']
def allq(mt='m',ds=(D0,D1,D2)):
    fs=[]
    for q in ALL: fs+=[Q(q,mt,d) for d in ds if not (('ExistsCount' in q or 'relationExistsAll owns ?C' in q) and d==D2)]
    return fs
h=len(ALL)//2
step('all1',*allq()[:h*3])
step('all2',*allq()[h*3:])
def aq(mt='m'): return allq(mt,(D1,))
step('grow',A('(#$isa c3 car)'),A('(#$isa s2 sportscar)'),A('(#$isa d3 driver)'),*aq())
step('shrink',U(MS[1]),U(MS[2]),U(MS[5]),*aq())
step('spec',A('(#$relationAllInstance fuel sportscar diesel)'),A('(#$relationInstanceAll likes d3 sportscar)'),A('(#$relationAllExists haspart sportscar wheel)'),*aq())
step('clash',A('(#$not (fuel s1 diesel))'),A('(fuel s1 petrol)'),A('(#$not (fast s2))'),A('(#$not (likes d3 s1))'),A('(fuel k1 petrol)'),*aq())
step('local',A('(#$relationAllInstance fuel car petrol)','m2'),A('(#$relationAll roadworthy vehicle)','m2'),A('(#$isa c4 car)','m2'),*aq('m2'))
step('bad',A('(#$relationAllInstance fuel car d1)'),A('(#$relationAllInstance fuel driver petrol)'),A('(#$relationAllExists haspart c1 engine)'),A('(#$relationAll likes car)'),A('(#$relationAllExistsCount haspart car wheel wheel)'),A('(#$relationInstanceAll likes car car)'),*aq()[:12])
step('killed','(cyc-kill *car*)','(csetq *car* (cyc-create-new-ephemeral "ClycMcCar"))',*aq(),'(cyc-kill *haspart*)','(csetq *haspart* (cyc-create-new-ephemeral "clycMcHaspart"))',*aq())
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

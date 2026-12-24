import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='calscen'

terms=[(n,'ClycCa'+n.capitalize()) for n in 'm m2 evt meet trip per p1 p2 p3'.split()+['e%d'%k for k in range(1,12)]]+[(n,'clycCa'+n.capitalize()) for n in 'happens attends follows within clash next busyin doublebooked early inyear1 long'.split()]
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
def N(q,ds=(D1,D2),mt='m'): return [Q(q,mt)]+[Q(q,mt,d) for d in ds]
def Y(y): return '(#$YearFn %d)'%y
def M(mo,y): return '(#$MonthFn #$%s (#$YearFn %d))'%(mo,y)
setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa m2 #$Microtheory)',UV),A('(#$genlMt m2 m)',UV)]
setup+=[A('(#$isa %s #$Collection)'%c,UV) for c in 'evt meet trip per'.split()]+[A('(#$genls meet evt)',UV),A('(#$genls trip evt)',UV),A('(#$disjointWith meet trip)',UV),A('(#$disjointWith evt per)',UV)]
def bp(p,a,b,extra=()):
    l=[A('(#$isa %s #$BinaryPredicate)'%p,UV),A('(#$arg1Isa %s %s)'%(p,a),UV),A('(#$arg2Isa %s %s)'%(p,b),UV)]
    return l+[A('(#$isa %s %s)'%(p,e),UV) for e in extra]
setup+=bp('happens','evt','#$TimeInterval')+bp('attends','per','evt')+bp('follows','evt','evt')+bp('within','evt','evt')+bp('clash','evt','evt',('#$SymmetricBinaryPredicate',))+bp('next','evt','evt')+bp('busyin','per','#$TimeInterval')+bp('doublebooked','per','evt')
for u_,c in (('early','evt'),('inyear1','evt'),('long','evt')): setup+=[A('(#$isa %s #$UnaryPredicate)'%u_,UV),A('(#$arg1Isa %s %s)'%(u_,c),UV)]
setup+=[A('(#$arg2Format happens #$SingleEntry)',UV)]
step('setup',*setup)
EV={1:('evt',Y(2001)),2:('meet',M('March',2001)),3:('meet',M('June',2001)),4:('trip',Y(2002)),5:('meet',M('January',2002)),6:('trip','(#$DecadeFn 200)'),7:('meet',M('March',2001)),8:('trip',M('April',2001)),9:('meet',M('January',2002))}
facts=[]
for k,(c,t) in EV.items(): facts+=[A('(#$isa e%d %s)'%(k,c)),A('(happens e%d %s)'%(k,t))]
facts+=[A('(#$isa p%d per)'%k) for k in (1,2,3)]
AT=((1,2),(1,7),(1,5),(2,3),(2,8),(2,4),(3,6),(3,9),(3,5),(1,9))
facts+=[A('(attends p%d e%d)'%t) for t in AT]
step('facts',*facts)
rules=[A('(#$implies (#$and (happens ?E ?T) (happens ?F ?U) (#$startsAfterEndingOf ?U ?T)) (follows ?F ?E))'),
 A('(#$implies (#$and (happens ?E ?T) (happens ?F ?U) (#$temporallySubsumes ?U ?T) (#$different ?E ?F)) (within ?E ?F))'),
 A('(#$implies (#$and (happens ?E ?T) (happens ?F ?U) (#$temporallyIntersects ?T ?U) (#$different ?E ?F)) (clash ?E ?F))'),
 A('(#$implies (#$and (happens ?E ?T) (happens ?F ?U) (#$contiguousAfter ?U ?T)) (next ?F ?E))'),
 A('(#$implies (#$and (happens ?E ?T) (#$startsAfterEndingOf (#$MonthFn #$May (#$YearFn 2001)) ?T)) (early ?E))'),
 A('(#$implies (#$and (happens ?E ?T) (#$temporallySubsumes (#$YearFn 2001) ?T)) (inyear1 ?E))'),
 A('(#$implies (#$and (happens ?E ?T) (#$temporallySubsumes ?T (#$YearFn 2001))) (long ?E))'),
 A('(#$implies (#$and (attends ?P ?E) (happens ?E ?T)) (busyin ?P ?T))'),
 A('(#$implies (#$and (attends ?P ?E) (attends ?P ?F) (clash ?E ?F)) (doublebooked ?P ?E))')]
step('rules',*rules)
step('single',*N('(happens ?E (#$MonthFn #$March (#$YearFn 2001)))',()),*N('(early ?E)',(D1,)),*N('(inyear1 ?E)',(D1,)),*N('(long ?E)',(D1,)),*N('(follows ?F e2)',(D1,)),*N('(follows e4 ?E)',(D1,)),*N('(follows e5 e3)',(D1,)),*N('(follows e3 e5)',(D1,)),*N('(#$not (follows e3 e5))',(D1,)),*N('(within ?E e1)',(D1,)),*N('(within e2 ?F)',(D1,)),*N('(within ?E ?F)',(D1,)),*N('(next ?F ?E)',(D1,)),*N('(clash e2 ?F)',(D1,)),*N('(clash ?E ?F)',(D1,)),*N('(follows ?E ?F)',(D1,)))
step('people',*N('(busyin p1 ?T)',(D1,)),*N('(busyin ?P (#$YearFn 2002))',(D1,)),*N('(doublebooked ?P ?E)'),*N('(doublebooked p1 ?E)'),*N('(doublebooked p2 ?E)'),*N('(#$and (attends ?P ?E) (early ?E))',(D1,)),*N('(#$and (attends ?P ?E) (#$isa ?E trip) (long ?E))',(D1,)),*N('(#$and (attends p1 ?E) (attends p3 ?E))',()),*N('(#$and (attends ?P ?E) (attends ?Q ?E) (#$different ?P ?Q))',()),*N('(#$and (#$isa ?P per) (#$unknownSentence (#$thereExists ?E (#$and (attends ?P ?E) (#$isa ?E trip)))))',()),*N('(#$and (busyin ?P ?T) (#$temporallySubsumes (#$YearFn 2001) ?T))',(D1,)),*N('(#$and (attends p2 ?E) (follows ?E e2))',(D1,)),*N('(#$and (attends ?P ?E) (within ?E e4))',(D1,)))
step('direct',*N('(#$and (happens ?E ?T) (#$temporallySubsumes (#$YearFn 2001) ?T))',()),*N('(#$and (happens ?E ?T) (#$startsAfterEndingOf ?T (#$YearFn 2001)))',()),*N('(#$and (happens ?E ?T) (happens ?F ?U) (#$contiguousAfter ?U ?T))',()),*N('(#$and (happens ?E ?T) (#$temporallySubsumes (#$DecadeFn 200) ?T))',()),*N('(#$and (happens ?E ?T) (#$not (#$temporallyIntersects ?T (#$YearFn 2001))))',()),*N('(#$and (happens ?E ?T) (#$temporallySubsumes ?T (#$MonthFn #$February (#$YearFn 2002))))',()),*N('(#$and (happens ?E ?T) (#$isa ?T #$CalendarMonth))',()),*N('(#$and (happens ?E ?T) (#$isa ?T #$CalendarYear))',()),*N('(#$and (happens e2 ?T) (happens ?F ?T) (#$different ?F e2))',()),*N('(#$temporallySubsumes ?X (#$MonthFn #$March (#$YearFn 2001)))',()))
step('bad',A('(happens e2 %s)'%M('May',2001)),A('(happens e2 5)'),A('(happens p1 %s)'%Y(2001)),A('(attends e1 e2)'),A('(#$isa e2 trip)'),A('(follows e2 e2)'),*N('(happens e2 ?T)',()))
step('change',U('(happens e7 %s)'%M('March',2001)),A('(happens e7 %s)'%M('July',2001)),*N('(clash e2 ?F)',(D1,)),*N('(doublebooked ?P ?E)'),*N('(follows e7 ?E)',(D1,)),*N('(early ?E)',(D1,)),U('(attends p3 e5)'),*N('(#$and (attends p1 ?E) (attends p3 ?E))',()),A('(attends p3 e4)'),*N('(doublebooked p3 ?E)'),*N('(busyin p3 ?T)',(D1,)),A('(#$isa e10 meet)'),A('(happens e10 %s)'%M('February',2002)),*N('(within e10 ?F)',(D1,)),*N('(next ?F ?E)',(D1,)),*N('(next e10 ?E)',(D1,)))
step('local',A('(happens e11 %s)'%Y(2003),'m2'),A('(#$isa e11 trip)','m2'),A('(attends p1 e11)','m2'),*N('(follows e11 ?E)',(D1,),'m2'),*N('(follows e11 ?E)',(D1,)),*N('(busyin p1 ?T)',(D1,),'m2'),*N('(long ?E)',(D1,),'m2'),*N('(follows ?E e4)',(D1,),'m2'))
step('killed','(cyc-kill *e1*)','(csetq *e1* (cyc-create-new-ephemeral "ClycCaE1"))',*N('(within ?E ?F)',(D1,)),*N('(inyear1 ?E)',(D1,)),'(cyc-kill *p1*)','(csetq *p1* (cyc-create-new-ephemeral "ClycCaP1"))',*N('(doublebooked ?P ?E)'),*N('(busyin ?P ?T)',(D1,)),*N('(attends ?P ?E)',()))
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

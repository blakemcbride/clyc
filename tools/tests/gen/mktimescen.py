import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='timescen'
terms=[(n,'ClycTm'+n.capitalize()) for n in 'm m2 agent firm reign ann bob cal acme bolt r1 r2 r3'.split()]+[(n,'clycTm'+n[0].upper()+n[1:]) for n in 'worksFor ceo ruler colleague veteran overlap before'.split()]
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
def props(t,d=0): return '(quote (:return (:template %s) :max-transformation-depth %d))'%(t,d)
def R(q,t='?X',d=0,mt='m'): return '(sort (mapcar (function prin1-to-string) (new-cyc-query %s %s %s)) (function string<))'%(S(q),(S(mt) if mt.startswith('(') else emit(mt)),props(t,d))
def Y(n): return '(#$YearFn %d)'%n
def MT(n,g=''): return '(#$MtSpace m (#$MtTimeDimFn %s))'%(n if n.startswith('(') else Y(int(n)))
def AM(s,mt): return '(cyc-assert %s %s)'%(S(s),S(mt))
setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa m2 #$Microtheory)',UV),A('(#$genlMt m2 m)',UV)]
setup+=[A('(#$isa %s #$Collection)'%c,UV) for c in 'agent firm reign'.split()]+[A('(#$genls agent #$Individual)',UV),A('(#$genls firm #$Individual)',UV),A('(#$genls reign #$Event)',UV)]
def bp(p,a,b): return [A('(#$isa %s #$BinaryPredicate)'%p,UV),A('(#$arg1Isa %s %s)'%(p,a),UV),A('(#$arg2Isa %s %s)'%(p,b),UV)]
setup+=bp('worksFor','agent','firm')+bp('ceo','firm','agent')+bp('ruler','reign','agent')+bp('colleague','agent','agent')+bp('veteran','agent','firm')+bp('overlap','reign','reign')+bp('before','reign','reign')
step('setup',*setup)
facts=[A('(#$isa %s agent)'%x) for x in 'ann bob cal'.split()]+[A('(#$isa %s firm)'%x) for x in 'acme bolt'.split()]+[A('(#$isa r%d reign)'%k) for k in (1,2,3)]
facts+=[AM('(worksFor ann acme)',MT('2001')),AM('(worksFor ann acme)',MT('2002')),AM('(worksFor ann bolt)',MT('2005')),AM('(worksFor bob acme)',MT('2002')),AM('(worksFor cal bolt)','(#$MtSpace m (#$MtTimeDimFn (#$TimeIntervalInclusiveFn (#$YearFn 2000) (#$YearFn 2010))))'),A('(worksFor cal acme)'),
 AM('(ceo acme bob)',MT('(#$DecadeFn 200)')),A('(#$holdsIn (#$YearFn 1999) (worksFor bob bolt))'),A('(#$holdsIn r1 (ceo bolt ann))'),A('(#$holdsSometimeDuring (#$YearFn 2003) (worksFor bob bolt))'),
 A('(#$startingDate r1 (#$YearFn 1990))'),A('(#$endingDate r1 (#$YearFn 1995))'),A('(#$startingDate r2 (#$YearFn 1994))'),A('(#$endingDate r2 (#$YearFn 2000))'),A('(#$startingDate r3 (#$YearFn 2001))'),A('(#$endingDate r3 (#$MonthFn #$March (#$YearFn 2003)))'),A('(ruler r1 ann)'),A('(ruler r2 bob)'),A('(ruler r3 ann)')]
step('facts',*facts)
RS=['(#$implies (#$and (worksFor ?X ?F) (worksFor ?Y ?F) (#$different ?X ?Y)) (colleague ?X ?Y))',
'(#$implies (#$and (#$startingDate ?A ?S) (#$endingDate ?B ?E) (#$startsAfterEndingOf ?S ?E)) (before ?B ?A))',
'(#$implies (#$and (#$startingDate ?A ?SA) (#$endingDate ?A ?EA) (#$startingDate ?B ?SB) (#$different ?A ?B) (#$temporallySubsumes (#$TimeIntervalInclusiveFn ?SA ?EA) ?SB)) (overlap ?A ?B))']
step('rules',*[A(r) for r in RS])
MTS=['m',MT('2001'),MT('2002'),MT('2005'),MT('2003'),MT('(#$MonthFn #$June (#$YearFn 2002))'),MT('(#$DecadeFn 200)'),'#$EverythingPSC','(#$MtSpace m (#$MtTimeDimFn #$Always-TimeInterval))','(#$MtSpace m2 (#$MtTimeDimFn (#$YearFn 2002)))']
QS=[('(worksFor ?X ?F)','(?X ?F)'),('(worksFor ann ?F)','?F'),('(ceo acme ?X)','?X'),('(colleague ?X ?Y)','(?X ?Y)')]
fs=[R(q,t,1,mt) for mt in MTS for q,t in QS]
for k in range(0,len(fs),8): step('w%d'%(k//8),*fs[k:k+8])
HQ=[('(#$holdsIn (#$YearFn 1999) (worksFor bob ?F))','?F'),('(#$holdsIn ?T (worksFor bob bolt))','?T'),('(#$holdsIn (#$YearFn 2001) (worksFor ann ?F))','?F'),('(#$holdsIn (#$MonthFn #$May (#$YearFn 1999)) (worksFor bob bolt))',':y'),('(#$holdsIn (#$DecadeFn 199) (worksFor bob bolt))',':y'),('(#$holdsIn r1 (ceo bolt ?X))','?X'),('(#$holdsIn ?T (ceo ?F ?X))','(?T ?F ?X)'),
('(#$holdsSometimeDuring (#$YearFn 2003) (worksFor bob ?F))','?F'),('(#$holdsSometimeDuring (#$DecadeFn 200) (worksFor bob bolt))',':y'),('(#$holdsSometimeDuring (#$YearFn 1999) (worksFor bob bolt))',':y'),('(#$holdsSometimeDuring (#$YearFn 2001) (worksFor ann acme))',':y'),
('(#$ist (#$MtSpace m (#$MtTimeDimFn (#$YearFn 2001))) (worksFor ann ?F))','?F'),('(#$ist ?MT (worksFor ann acme))','?MT'),('(#$ist-Asserted ?MT (worksFor ann ?F))','?F'),
('(#$startingDate ?R ?D)','(?R ?D)'),('(#$endingDate r3 ?D)','?D'),('(before ?A ?B)','(?A ?B)'),('(overlap ?A ?B)','(?A ?B)'),('(#$and (ruler ?R ann) (#$startingDate ?R ?D) (#$laterThan ?D (#$YearFn 1995)))','?R'),
('(#$temporallySubsumes (#$TimeIntervalInclusiveFn (#$YearFn 1990) (#$YearFn 1995)) (#$YearFn 1994))',':y'),('(#$temporallySubsumes (#$YearFn 2003) (#$MonthFn #$March (#$YearFn 2003)))',':y'),('(#$temporallyIntersects (#$TimeIntervalInclusiveFn (#$YearFn 1990) (#$YearFn 1995)) (#$TimeIntervalInclusiveFn (#$YearFn 1994) (#$YearFn 2000)))',':y'),
('(#$and (#$startingDate r1 ?S) (#$endingDate r1 ?E) (#$evaluate ?D (#$TimeElapsedFn ?S ?E)))','?D'),('(#$duration r1 ?D)','?D'),('(#$temporallySubsumes r2 r1)',':y'),('(#$temporallyIntersects r1 r2)',':y'),('(#$startsAfterEndingOf r3 r1)',':y'),('(#$startsAfterEndingOf r2 r1)',':y')]
def askh(tag,mt='m'):
    fs=[R(q,t,1,mt) for q,t in HQ]
    for k in range(0,len(fs),7): step('%s%d'%(tag,k//7),*fs[k:k+7])
askh('h')
step('c1','(cyc-unassert %s %s)'%(S('(worksFor ann acme)'),S(MT('2002'))),AM('(worksFor bob bolt)',MT('2002')),U('(#$endingDate r1 (#$YearFn 1995))'),A('(#$endingDate r1 (#$YearFn 1992))'),A('(#$holdsIn (#$YearFn 1999) (worksFor ann bolt))','m2'),AM('(#$not (worksFor cal acme))',MT('2002')),
  *[R(q,t,1,mt) for mt in (MT('2002'),MT('2001'),'m') for q,t in QS])
askh('i','m2')
step('c2','(cyc-kill *acme*)','(cyc-kill *r2*)',*[R(q,t,1,mt) for mt in (MT('2002'),'m') for q,t in QS])
askh('j')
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

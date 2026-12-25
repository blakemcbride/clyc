import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='datescen'
terms=[(n,'ClycDt'+n.capitalize()) for n in 'm task t1 t2 t3 t4 t5 t6 t7 t8'.split()]+[(n,'clycDt'+n.capitalize()) for n in 'starts ends due review warn span dur weekday startyear startmonth label precedes sameday late weekend longtask inmarch latemonth in2010'.split()]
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
D3='(:max-transformation-depth 3)'
def NS(*qs,mt='m'): return [Q(q,mt) for q in qs]
def D(d,mo,y): return '(#$DayFn %d (#$MonthFn #$%s (#$YearFn %d)))'%(d,mo,y)
def H(h,d,mo,y): return '(#$HourFn %d %s)'%(h,D(d,mo,y))
def Mo(mo,y): return '(#$MonthFn #$%s (#$YearFn %d))'%(mo,y)
setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa task #$Collection)',UV)]
def bp(p,a,b): return [A('(#$isa %s #$BinaryPredicate)'%p,UV),A('(#$arg1Isa %s %s)'%(p,a),UV),A('(#$arg2Isa %s %s)'%(p,b),UV)]
for p_ in 'starts ends due review warn span'.split(): setup+=bp(p_,'task','#$TimeInterval')
setup+=bp('dur','task','#$Thing')+bp('weekday','task','#$DayOfWeekType')+bp('startyear','task','#$Integer')+bp('startmonth','task','#$Thing')+bp('label','task','#$CharacterString')+bp('precedes','task','task')+bp('sameday','task','task')
for u_ in 'late weekend longtask inmarch latemonth in2010'.split(): setup+=[A('(#$isa %s #$UnaryPredicate)'%u_,UV),A('(#$arg1Isa %s task)'%u_,UV)]
step('setup',*setup)
Yr=lambda y:'(#$YearFn %d)'%y
ST={1:Mo('March',2010),2:Mo('March',2010),3:Mo('June',2010),4:Mo('March',2010),5:Mo('December',2010),6:Yr(2010),7:Mo('April',2010),8:Mo('February',2012)}
EN={1:Mo('April',2010),2:Mo('September',2010),3:Mo('June',2010),4:Mo('March',2010),5:Mo('January',2011),6:Yr(2011),7:Mo('June',2010),8:Mo('March',2012)}
DU={1:Mo('May',2010),2:Mo('July',2010),3:Mo('June',2010),5:Mo('December',2010),6:Yr(2010),8:Mo('February',2012)}
facts=[]
for k in ST: facts+=[A('(#$isa t%d task)'%k),A('(starts t%d %s)'%(k,ST[k])),A('(ends t%d %s)'%(k,EN[k]))]
for k in DU: facts+=[A('(due t%d %s)'%(k,DU[k]))]
step('facts',*facts)
RS=['(#$implies (#$and (starts ?T ?S) (ends ?T ?E) (#$evaluate ?D (#$TimeElapsedFn ?S ?E))) (dur ?T ?D))',
'(#$implies (#$and (ends ?T ?E) (due ?T ?D) (#$laterThan ?E ?D)) (late ?T))',
'(#$implies (#$and (starts ?T ?S) (#$evaluate ?W (#$DayOfWeekTypeForDateFn ?S))) (weekday ?T ?W))',
'(#$implies (weekday ?T #$Saturday) (weekend ?T))',
'(#$implies (weekday ?T #$Sunday) (weekend ?T))',
'(#$implies (#$and (starts ?T ?S) (#$evaluate ?Y (#$YearNumberInDateFn ?S))) (startyear ?T ?Y))',
'(#$implies (#$and (starts ?T ?S) (#$evaluate ?M (#$MonthTypeNamedInDateFn ?S))) (startmonth ?T ?M))',
'(#$implies (#$and (starts ?T ?S) (#$evaluate ?D (#$DateAfterFn ?S (#$DaysDuration 30)))) (review ?T ?D))',
'(#$implies (#$and (ends ?A ?E) (starts ?B ?S) (#$laterThan ?S ?E)) (precedes ?A ?B))',
'(#$implies (#$and (dur ?T ?D) (#$greaterThan ?D (#$DaysDuration 40))) (longtask ?T))',
'(#$implies (#$and (starts ?A ?S) (starts ?B ?S) (#$different ?A ?B)) (sameday ?A ?B))',
'(#$implies (#$and (starts ?T ?S) (#$dateSubsumes (#$YearFn 2010) ?S)) (inmarch ?T))',
'(#$implies (#$and (starts ?T ?S) (ends ?T ?E) (#$evaluate ?I (#$MinimalTimeIntervalCoveringDatesFn ?S ?E))) (span ?T ?I))',
'(#$implies (#$and (starts ?T ?S) (#$evaluate ?N (#$DayNumberInDateFn ?S)) (#$greaterThan ?N 15)) (latemonth ?T))',
'(#$implies (#$and (due ?T ?D) (#$evaluate ?B (#$DateBeforeFn ?D (#$WeeksDuration 1)))) (warn ?T ?B))',
'(#$implies (#$and (starts ?T ?S) (#$temporallySubsumes (#$YearFn 2010) ?S)) (in2010 ?T))',
'(#$implies (#$and (starts ?T ?S) (#$evaluate ?X (#$DateEncodeStringFn "YYYY-MM-DD" ?S))) (label ?T ?X))']
for i_,r_ in enumerate(RS): step('r%d'%i_,A(r_))
ALL=['(dur ?T ?D)','(late ?T)','(weekday ?T ?W)','(weekend ?T)','(startyear ?T ?Y)','(startmonth ?T ?M)','(review ?T ?D)','(precedes ?A ?B)','(longtask ?T)','(sameday ?A ?B)','(inmarch ?T)','(span ?T ?I)','(latemonth ?T)','(warn ?T ?B)','(in2010 ?T)','(label ?T ?X)']
def allq(mt='m',ds=(D1,D2)):
    fs=[]
    for q in ALL: fs+=[Q(q,mt,d) for d in ds]
    return fs
h=len(ALL)//2
step('all1',*allq()[:h*2])
step('all2',*allq()[h*2:])
CL=[]
for k in range(1,9): CL+=['(dur t%d ?D)'%k,'(weekday t%d ?W)'%k,'(review t%d ?D)'%k,'(warn t%d ?B)'%k,'(label t%d ?X)'%k,'(startmonth t%d ?M)'%k,'(span t%d ?I)'%k]
CL+=['(startyear t5 2010)','(startmonth t5 #$December)','(precedes t1 t2)','(precedes t4 t1)','(precedes t1 t3)','(precedes t3 t7)','(precedes t7 t5)','(precedes t6 t8)','(late t2)','(late t3)','(late t8)','(late t6)','(late t1)','(label t1 "2010-03")','(inmarch t6)','(inmarch t8)','(in2010 t7)','(in2010 t6)','(longtask t2)','(longtask t4)']
step('closed',*[Q(q,'m',D2) for q in CL])
EV=['(#$evaluate ?X (#$TimeElapsedFn %s %s))'%(D(1,'March',2010),D(5,'March',2010)),'(#$evaluate ?X (#$TimeElapsedFn %s %s))'%(D(5,'March',2010),D(1,'March',2010)),'(#$evaluate ?X (#$DateAfterFn %s (#$DaysDuration 1)))'%D(28,'February',2012),'(#$evaluate ?X (#$DateAfterFn %s (#$DaysDuration 1)))'%D(28,'February',2011),'(#$evaluate ?X (#$DateAfterFn %s (#$MonthsDuration 1)))'%D(31,'January',2010),'(#$evaluate ?X (#$DateAfterFn %s (#$YearsDuration 1)))'%D(29,'February',2012),'(#$evaluate ?X (#$DateBeforeFn %s (#$DaysDuration 1)))'%D(1,'January',2010),'(#$evaluate ?X (#$DateAfterFn %s (#$HoursDuration 30)))'%H(20,31,'December',2010),'(#$evaluate ?X (#$DayOfWeekTypeForDateFn %s))'%D(25,'December',2000),'(#$evaluate ?X (#$YearNumberInDateFn %s))'%H(3,1,'May',1999),'(#$evaluate ?X (#$DayNumberInDateFn %s))'%D(17,'May',1999),'(#$evaluate ?X (#$MonthTypeNamedInDateFn %s))'%D(17,'May',1999),'(#$evaluate ?X (#$DayOfDateFn %s))'%H(3,1,'May',1999),
 '(#$laterThan %s %s)'%(D(2,'March',2010),D(1,'March',2010)),'(#$laterThan %s %s)'%(D(1,'March',2010),D(1,'March',2010)),'(#$laterThan %s %s)'%(Mo('April',2010),D(1,'March',2010)),'(#$laterThan %s %s)'%(D(15,'March',2010),Mo('March',2010)),'(#$laterThan (#$YearFn 2011) %s)'%D(31,'December',2010),'(#$not (#$laterThan %s %s))'%(D(1,'March',2010),D(2,'March',2010)),'(#$dateSubsumes (#$YearFn 2010) %s)'%D(1,'March',2010),'(#$dateSubsumes %s (#$YearFn 2010))'%D(1,'March',2010),'(#$dateSubsumes %s %s)'%(D(7,'March',2010),H(14,7,'March',2010)),'(#$temporallySubsumes %s %s)'%(Mo('March',2010),H(14,7,'March',2010)),'(#$startsAfterEndingOf %s %s)'%(D(8,'March',2010),H(14,7,'March',2010)),'(#$contiguousAfter %s %s)'%(D(1,'March',2012),D(29,'February',2012)),'(#$contiguousAfter %s %s)'%(D(1,'March',2011),D(28,'February',2011)),'(#$isa %s #$CalendarDay)'%D(1,'March',2010),'(#$isa %s #$Saturday)'%D(6,'March',2010),'(#$isa %s #$Date)'%D(30,'February',2010),
 '(#$evaluate ?X (#$DateEncodeStringFn "MM/DD/YYYY" %s))'%D(4,'July',1976),'(#$evaluate ?X (#$DateDecodeStringFn "YYYY-MM-DD" "2010-03-01"))','(#$evaluate ?X (#$PlusFn (#$DaysDuration 3) (#$WeeksDuration 1)))','(#$greaterThan (#$WeeksDuration 1) (#$DaysDuration 6))','(#$greaterThan (#$HoursDuration 25) (#$DaysDuration 1))']
h2=len(EV)//2
step('eval1',*NS(*EV[:h2]))
step('eval2',*NS(*EV[h2:]))
step('edit',U('(ends t2 %s)'%EN[2]),A('(ends t2 %s)'%Mo('May',2010)),U('(starts t4 %s)'%ST[4]),A('(starts t4 %s)'%Mo('August',2010)),A('(due t7 %s)'%Mo('May',2010)),A('(due t4 %s)'%Mo('March',2010)),*allq(ds=(D2,)))
step('bad',A('(starts t1 5)'),A('(starts t1 "2010-03-01")'),A('(starts t1 (#$MonthFn #$March 2010))'),A('(starts t1 (#$MonthFn 3 (#$YearFn 2010)))'),A('(due t1 (#$DaysDuration 3))'),A('(starts t1 (#$YearFn 2010.5))'),Q('(starts t1 ?S)','m',D1))
step('killed','(cyc-kill *ends*)','(csetq *ends* (cyc-create-new-ephemeral "clycDtEnds"))',*allq(ds=(D2,)),'(cyc-kill *t1*)','(csetq *t1* (cyc-create-new-ephemeral "ClycDtT1"))',*allq(ds=(D2,)))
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

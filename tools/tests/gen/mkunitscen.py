import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='unitscen'
terms=[(n,'ClycUn'+n.capitalize()) for n in 'm m2 trail hiker t1 t2 t3 t4 t5 t6 h1 h2 h3'.split()]+[(n,'clycUn'+n[0].upper()+n[1:]) for n in 'len climb takes pack budget fee canDo longer pace total walked longTrail steep dayHike heavy'.split()]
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
def R(q,t='?X',d=0,mt='m'): return '(sort (mapcar (function prin1-to-string) (new-cyc-query %s %s %s)) (function string<))'%(S(q),emit(mt),props(t,d))
setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa m2 #$Microtheory)',UV),A('(#$genlMt m2 m)',UV)]
setup+=[A('(#$isa %s #$Collection)'%c,UV) for c in 'trail hiker'.split()]+[A('(#$genls %s #$Individual)'%c,UV) for c in 'trail hiker'.split()]
def bp(p,a,b): return [A('(#$isa %s #$BinaryPredicate)'%p,UV),A('(#$arg1Isa %s %s)'%(p,a),UV),A('(#$arg2Isa %s %s)'%(p,b),UV)]
setup+=bp('len','trail','#$Distance')+bp('climb','trail','#$Distance')+bp('takes','trail','#$Time-Quantity')+bp('pack','hiker','#$Mass')+bp('budget','hiker','#$Time-Quantity')+bp('fee','trail','#$ScalarInterval')+bp('canDo','hiker','trail')+bp('longer','trail','trail')+bp('pace','trail','#$ScalarInterval')+bp('total','hiker','#$Distance')+bp('walked','hiker','trail')
for u_ in 'longTrail steep dayHike heavy'.split(): setup+=[A('(#$isa %s #$UnaryPredicate)'%u_,UV)]
step('setup',*setup)
facts=[A('(#$isa t%d trail)'%k) for k in range(1,7)]+[A('(#$isa h%d hiker)'%k) for k in (1,2,3)]
LEN={1:'(#$Kilometer 12)',2:'(#$Meter 800)',3:'(#$Mile 5)',4:'(#$Kilometer 3 4)',5:'(#$Foot-UnitOfMeasure 5280)',6:'(#$Kilometer 12.0)'}
facts+=[A('(len t%d %s)'%kv) for kv in LEN.items()]
facts+=[A('(climb t1 (#$Meter 900))'),A('(climb t2 (#$Meter 20))'),A('(climb t3 (#$Foot-UnitOfMeasure 1000))'),A('(takes t1 (#$HoursDuration 5))'),A('(takes t2 (#$MinutesDuration 15))'),A('(takes t3 (#$HoursDuration 2 3))'),A('(takes t4 (#$SecondsDuration 36))'),A('(takes t5 (#$DaysDuration 2))'),
 A('(pack h1 (#$Kilogram 12))'),A('(pack h2 (#$Gram 900))'),A('(pack h3 (#$Kilogram 25))'),A('(budget h1 (#$HoursDuration 3))'),A('(budget h2 (#$DaysDuration 1))'),A('(budget h3 (#$MinutesDuration 30))'),A('(fee t1 (#$Dollar-UnitedStates 10))'),A('(fee t3 (#$Dollar-UnitedStates 2.5))'),A('(fee t5 (#$Percent 5))'),
 A('(walked h1 t1)'),A('(walked h1 t2)'),A('(walked h2 t2)'),A('(walked h2 t5)')]
step('facts',*facts)
step('bad',A('(len t1 (#$Kilogram 5))'),A('(len t1 12)'),A('(len t1 (#$HoursDuration 2))'),A('(pack h1 (#$Meter 3))'),A('(takes t6 (#$Kilometer 1))'),A('(len t6 (#$Meter -5))'),A('(len t6 (#$Meter 5 3))'),A('(fee t6 7)'),A('(fee t6 (#$Meter 7))'),A('(takes t6 (#$YearsDuration 1))'),Q('(len t1 ?X)','m',D0),Q('(len t6 ?X)','m',D0),Q('(fee t6 ?X)','m',D0),Q('(takes t6 ?X)','m',D0))
RS=['(#$implies (#$and (len ?T ?L) (#$greaterThan ?L (#$Kilometer 5))) (longTrail ?T))',
'(#$implies (#$and (climb ?T ?C) (len ?T ?L) (#$evaluate ?R (#$QuotientFn ?C ?L)) (#$greaterThan ?R 0.05)) (steep ?T))',
'(#$implies (#$and (takes ?T ?D) (#$lessThan ?D (#$HoursDuration 8))) (dayHike ?T))',
'(#$implies (#$and (pack ?H ?M) (#$greaterThanOrEqualTo ?M (#$Kilogram 12))) (heavy ?H))',
'(#$implies (#$and (budget ?H ?B) (takes ?T ?D) (#$greaterThanOrEqualTo ?B ?D)) (canDo ?H ?T))',
'(#$implies (#$and (len ?A ?X) (len ?B ?Y) (#$greaterThan ?X ?Y)) (longer ?A ?B))',
'(#$implies (#$and (len ?T ?L) (takes ?T ?D) (#$evaluate ?P (#$QuotientFn ?L ?D))) (pace ?T ?P))',
'(#$implies (#$and (#$isa ?H hiker) (#$evaluate ?S (#$PlusAll (#$TheSetOf ?L (#$thereExists ?T (#$and (walked ?H ?T) (len ?T ?L)))) #$IdentityFn))) (total ?H ?S))']
step('rules',*[A(r) for r in RS])
EV=['(#$PlusFn (#$Meter 5) (#$Meter 7))','(#$PlusFn (#$Kilometer 1) (#$Meter 500))','(#$PlusFn (#$Meter 5) (#$Kilogram 7))','(#$PlusFn (#$Meter 5) 7)','(#$DifferenceFn (#$HoursDuration 2) (#$MinutesDuration 30))','(#$TimesFn (#$Meter 5) 3)','(#$TimesFn (#$Meter 5) (#$Meter 3))','(#$QuotientFn (#$Kilometer 12) (#$HoursDuration 5))','(#$QuotientFn (#$Meter 10) (#$Meter 4))','(#$QuotientFn (#$Meter 10) 4)',
'(#$PlusFn (#$Meter 3 5) (#$Meter 1))','(#$PlusFn (#$Meter 3 5) (#$Meter 1 2))','(#$TimesFn (#$Kilometer 3 4) 2)','(#$MaxRangeFn (#$Meter 3 5))','(#$MinRangeFn (#$Meter 3 5))','(#$AbsoluteValueFn (#$Meter -4))','(#$QuantityConversionFn #$Meter (#$Kilometer 2))','(#$QuantityConversionFn #$MinutesDuration (#$HoursDuration 2))','(#$QuantityConversionFn #$Mile (#$Kilometer 10))','(#$QuantityConversionFn #$Kilogram (#$Meter 10))',
'(#$Maximum (#$TheSet (#$Meter 5) (#$Kilometer 1) (#$Meter 900)) #$IdentityFn)','(#$Minimum (#$TheSet (#$HoursDuration 1) (#$MinutesDuration 59)) #$IdentityFn)','(#$PlusAll (#$TheSet (#$Meter 5) (#$Meter 6)) #$IdentityFn)','(#$PlusAll (#$TheSet (#$Meter 5) (#$Kilometer 1)) #$IdentityFn)','(#$Average (#$TheSet (#$Kilogram 2) (#$Kilogram 4)) #$IdentityFn)','(#$RoundClosestFn (#$Meter 5.6))','(#$PlusFn (#$Dollar-UnitedStates 10) (#$Dollar-UnitedStates 2.5))','(#$TimesFn (#$Percent 50) 10)','(#$SquareRootFn (#$Meter 16))','(#$DifferenceFn (#$Meter 5) (#$Meter 7))']
CMP=['(#$greaterThan (#$Kilometer 1) (#$Meter 999))','(#$greaterThan (#$Meter 999) (#$Kilometer 1))','(#$greaterThan (#$Mile 1) (#$Kilometer 1))','(#$greaterThan (#$Meter 5) (#$Kilogram 1))','(#$greaterThan (#$Meter 5) 3)','(#$lessThan (#$MinutesDuration 59) (#$HoursDuration 1))','(#$greaterThanOrEqualTo (#$HoursDuration 1) (#$MinutesDuration 60))','(#$numericallyEquals (#$HoursDuration 1) (#$MinutesDuration 60))','(#$equals (#$HoursDuration 1) (#$MinutesDuration 60))','(#$numericallyEquals (#$Kilometer 12) (#$Kilometer 12.0))',
'(#$greaterThan (#$Meter 3 5) (#$Meter 2))','(#$greaterThan (#$Meter 3 5) (#$Meter 4))','(#$greaterThan (#$Meter 6) (#$Meter 3 5))','(#$lessThan (#$Meter 3 5) (#$Meter 5 9))','(#$quantitySubsumes (#$Meter 3 5) (#$Meter 4))','(#$quantitySubsumes (#$Meter 3 5) (#$Meter 6))','(#$quantitySubsumes (#$Kilometer 1 2) (#$Meter 1500))','(#$isa (#$Meter 5) #$Distance)','(#$isa (#$Meter 5) #$Mass)','(#$isa (#$HoursDuration 2 3) #$Time-Quantity)','(#$different (#$Meter 5) (#$Meter 6))','(#$different (#$Meter 1000) (#$Kilometer 1))','(#$not (#$greaterThan (#$Meter 5) (#$Meter 6)))','(#$not (#$greaterThan (#$Meter 3 5) (#$Meter 4)))']
fs=[R('(#$evaluate ?X %s)'%e,'?X') for e in EV]
for k in range(0,len(fs),10): step('e%d'%(k//10),*fs[k:k+10])
step('cmp',*[Q(c,'m',D0) for c in CMP])
QS=[('(longTrail ?T)','?T'),('(steep ?T)','?T'),('(dayHike ?T)','?T'),('(heavy ?H)','?H'),('(canDo ?H ?T)','(?H ?T)'),('(longer ?A ?B)','(?A ?B)'),('(pace ?T ?P)','(?T ?P)'),('(total ?H ?S)','(?H ?S)'),
('(#$and (len ?T ?L) (#$greaterThan ?L (#$Mile 4)))','?T'),('(#$and (len ?T ?L) (#$quantitySubsumes (#$Kilometer 1 20) ?L))','?T'),('(#$and (len ?T ?L) (#$evaluate ?M (#$QuantityConversionFn #$Meter ?L)))','(?T ?M)'),('(#$and (takes ?T ?D) (#$evaluate ?M (#$QuantityConversionFn #$MinutesDuration ?D)))','(?T ?M)'),
('(len ?T (#$Kilometer 12))','?T'),('(len ?T (#$Meter 12000))','?T'),('(len ?T (#$Kilometer 12.0))','?T'),('(len t4 ?L)','?L'),('(#$and (len t1 ?A) (len t6 ?B) (#$equals ?A ?B))',':y'),('(#$and (len t1 ?A) (len t6 ?B) (#$numericallyEquals ?A ?B))',':y')]
def ask(tag,mt='m'):
    fs=[R(q,t,d,mt) for q,t in QS for d in (0,1)]
    for k in range(0,len(fs),12): step('%s%d'%(tag,k//12),*fs[k:k+12])
ask('t')
step('c1',U('(len t1 (#$Kilometer 12))'),A('(len t1 (#$Meter 4500))'),A('(takes t6 (#$HoursDuration 9))'),A('(budget h3 (#$DaysDuration 3))','m2'),A('(len t2 (#$Kilometer 30))','m2'),A('(walked h3 t3)'),A('(walked h3 t4)'))
ask('u','m2')
step('c2','(cyc-kill *t3*)','(cyc-kill *h2*)')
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

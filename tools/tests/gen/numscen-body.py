D2='(:max-transformation-depth 2)'
def N(q,ds=(D1,D2),mt='m'): return [Q(q,mt)]+[Q(q,mt,d) for d in ds]
def NS(*qs,mt='m'): return [Q(q,mt) for q in qs]
setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV)]
setup+=[A('(#$isa %s #$Collection)'%c,UV) for c in 'parcel truck depot'.split()]+[A('(#$disjointWith parcel truck)',UV)]
def bp(p,a,b,extra=()):
    l=[A('(#$isa %s #$BinaryPredicate)'%p,UV),A('(#$arg1Isa %s %s)'%(p,a),UV),A('(#$arg2Isa %s %s)'%(p,b),UV)]
    return l+[A('(#$isa %s %s)'%(p,e),UV) for e in extra]
setup+=bp('mass','parcel','#$Mass')+bp('len','parcel','#$Distance')+bp('cap','truck','#$Mass')+bp('loaded','parcel','truck')+bp('price','parcel','#$MonetaryValue')+bp('count','truck','#$Integer')+bp('grams','parcel','#$RealNumber')+bp('ratio','parcel','#$RealNumber')+bp('fits','parcel','truck')+bp('heavier','parcel','parcel')+bp('due','parcel','#$TimeInterval')+bp('wait','parcel','#$Time-Quantity')+bp('volume','parcel','#$ScalarInterval')+bp('fee','parcel','#$MonetaryValue')+bp('twice','parcel','#$Mass')+bp('rank','parcel','#$Integer')
for u_,c in (('bulky','parcel'),('light','parcel'),('costly','parcel'),('late','parcel'),('odd','parcel'),('over','truck')): setup+=[A('(#$isa %s #$UnaryPredicate)'%u_,UV),A('(#$arg1Isa %s %s)'%(u_,c),UV)]
for p in 'mass len cap price count grams wait fee'.split(): setup+=[A('(#$arg2Format %s #$SingleEntry)'%p,UV)]
step('setup',*setup)
facts=[A('(#$isa %s parcel)'%p) for p in 'p1 p2 p3 p4 p5'.split()]+[A('(#$isa t1 truck)'),A('(#$isa t2 truck)')]
facts+=[A('(mass p1 (#$Kilogram 2))'),A('(mass p2 (#$Kilogram 20))'),A('(mass p3 (#$Gram 500))'),A('(mass p4 (#$Kilogram 2.5))'),A('(mass p5 (#$Pound-UnitOfMass 10))'),
 A('(len p1 (#$Meter 1))'),A('(len p2 ((#$Centi #$Meter) 250))'),A('(len p3 (#$Meter 0.2))'),A('(len p4 (#$Foot-UnitOfMeasure 3))'),A('(len p5 (#$Meter 1 2))'),
 A('(cap t1 (#$Kilogram 21))'),A('(cap t2 (#$Kilogram 3))'),A('(loaded p1 t1)'),A('(loaded p2 t1)'),A('(loaded p3 t2)'),A('(loaded p4 t2)'),
 A('(price p1 (#$Dollar-UnitedStates 5))'),A('(price p2 (#$Dollar-UnitedStates 50))'),A('(price p3 (#$Cent-UnitedStates 250))'),A('(price p4 (#$Dollar-UnitedStates 2.5))'),
 A('(wait p1 (#$HoursDuration 2))'),A('(wait p2 (#$MinutesDuration 90))'),A('(wait p3 (#$DaysDuration 1))'),A('(wait p4 (#$SecondsDuration 30))'),
 A('(rank p1 1)'),A('(rank p2 2)'),A('(rank p3 3)'),A('(rank p4 4)'),A('(rank p5 5)')]
step('facts',*facts)
R=['(#$implies (#$and (mass ?P ?M) (#$greaterThan ?M (#$Kilogram 5))) (bulky ?P))',
 '(#$implies (#$and (mass ?P ?M) (#$lessThan ?M (#$Kilogram 1))) (light ?P))',
 '(#$implies (#$and (price ?P ?C) (#$greaterThanOrEqualTo ?C (#$Dollar-UnitedStates 5))) (costly ?P))',
 '(#$implies (#$and (mass ?P ?M) (mass ?Q ?N) (#$greaterThan ?M ?N)) (heavier ?P ?Q))',
 '(#$implies (#$and (loaded ?P ?T) (mass ?P ?M) (cap ?T ?C) (#$lessThanOrEqualTo ?M ?C)) (fits ?P ?T))',
 '(#$implies (#$and (mass ?P ?M) (#$evaluate ?D (#$TimesFn ?M 2))) (twice ?P ?D))',
 '(#$implies (#$and (price ?P ?C) (#$evaluate ?F (#$PlusFn ?C (#$Dollar-UnitedStates 1)))) (fee ?P ?F))',
 '(#$implies (#$and (wait ?P ?W) (#$greaterThan ?W (#$HoursDuration 1))) (late ?P))',
 '(#$implies (#$and (rank ?P ?N) (#$evaluate 1 (#$ModuloFn ?N 2))) (odd ?P))',
 '(#$implies (#$and (rank ?P ?N) (#$evaluate ?R (#$QuotientFn ?N 4))) (ratio ?P ?R))',
 '(#$implies (#$and (loaded ?P ?T) (loaded ?Q ?T) (mass ?P ?M) (mass ?Q ?N) (cap ?T ?C) (#$different ?P ?Q) (#$evaluate ?S (#$PlusFn ?M ?N)) (#$greaterThan ?S ?C)) (over ?T))']
for i,r in enumerate(R): step('r%d'%(i+1),A(r))
QS=['(bulky ?P)','(light ?P)','(costly ?P)','(heavier ?P ?Q)','(heavier ?P p1)','(fits ?P ?T)','(twice ?P ?D)','(twice p3 ?D)','(fee ?P ?F)','(fee p3 ?F)','(late ?P)','(odd ?P)','(ratio ?P ?R)','(ratio p2 ?R)','(over ?T)','(heavier p5 ?Q)']
for i in range(0,len(QS),4):
    fs=[]
    for q in QS[i:i+4]: fs+=N(q,(D1,))
    step('q%d'%(i//4+1),*fs)
E=['(#$greaterThan (#$Kilogram 2) (#$Gram 500))','(#$greaterThan (#$Meter 1) ((#$Centi #$Meter) 250))','(#$lessThan (#$Foot-UnitOfMeasure 3) (#$Meter 1))','(#$greaterThan (#$Kilogram 1) (#$Meter 1))','(#$numericallyEquals (#$Kilogram 1) (#$Gram 1000))','(#$equals (#$Kilogram 1) (#$Gram 1000))','(#$greaterThan (#$Meter 1 2) (#$Meter 0.5))','(#$greaterThan (#$Meter 1 2) (#$Meter 1.5))',
 '(#$evaluate ?X (#$PlusFn (#$Kilogram 2) (#$Gram 500)))','(#$evaluate ?X (#$TimesFn (#$Meter 2) 3))','(#$evaluate ?X (#$TimesFn (#$Meter 2) (#$Meter 3)))','(#$evaluate ?X (#$QuotientFn (#$Meter 6) (#$SecondsDuration 2)))','(#$evaluate ?X (#$DifferenceFn (#$Dollar-UnitedStates 5) (#$Cent-UnitedStates 50)))','(#$evaluate ?X (#$QuotientFn 7 2))','(#$evaluate ?X (#$ModuloFn 7 2))','(#$evaluate ?X (#$AbsoluteValueFn -3))',
 '(#$evaluate ?X (#$Maximum (#$TheSet 3 9)))','(#$evaluate ?X (#$Minimum (#$TheSet 3 9)))','(#$evaluate ?X (#$SquareRootFn 16))','(#$evaluate ?X (#$ExponentFn 2 10))','(#$evaluate ?X (#$RoundUpFn 2.1))','(#$evaluate ?X (#$PlusFn 1 2.5))','(#$evaluate ?X (#$TimesFn 1/2 4))','(#$evaluate ?X (#$PlusFn (#$Meter 1) (#$Kilogram 1)))',
 '(#$and (mass ?P ?M) (#$greaterThan ?M (#$Pound-UnitOfMass 4)))','(#$and (len ?P ?L) (#$lessThan ?L (#$Meter 1)))','(#$and (len ?P ?L) (#$greaterThan ?L (#$Meter 0.5)))','(#$and (wait ?P ?W) (#$lessThan ?W (#$MinutesDuration 100)))','(#$and (price ?P ?C) (price ?Q ?C) (#$different ?P ?Q))','(#$and (price ?P ?C) (price ?Q ?D) (#$numericallyEquals ?C ?D) (#$different ?P ?Q))','(#$and (mass ?P ?M) (#$evaluate ?K (#$QuotientFn ?M (#$Kilogram 1))))','(#$and (rank ?P ?N) (#$evaluate ?S (#$TimesFn ?N ?N)) (#$greaterThan ?S 8))']
for i in range(0,len(E),8): step('e%d'%(i//8+1),*NS(*E[i:i+8]))
step('bad',A('(mass p1 (#$Meter 2))'),A('(mass p1 (#$Kilogram 3))'),A('(mass p1 5)'),A('(len p1 (#$Kilogram 1))'),A('(price p5 (#$Kilogram 1))'),A('(wait p5 (#$Meter 1))'),A('(rank p5 2.5)'),A('(rank p5 (#$Meter 1))'),A('(mass p1 (#$Gram 2000))'),*NS('(mass p1 ?M)','(rank p5 ?N)','(price p5 ?C)'))
step('change',U('(mass p2 (#$Kilogram 20))'),A('(mass p2 (#$Kilogram 4))'),*N('(bulky ?P)',(D1,)),*N('(over ?T)',(D1,)),*N('(heavier ?P ?Q)',(D1,)),U('(cap t2 (#$Kilogram 3))'),A('(cap t2 (#$Gram 2900))'),*N('(fits ?P ?T)',(D1,)),*N('(over ?T)',(D1,)),U('(wait p2 (#$MinutesDuration 90))'),A('(wait p2 (#$MinutesDuration 30))'),*N('(late ?P)',(D1,)))

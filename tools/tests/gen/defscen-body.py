setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa m2 #$Microtheory)',UV),A('(#$genlMt m2 m)',UV)]
setup+=[A('(#$isa %s #$Collection)'%c,UV) for c in 'ani brd pen fsh veh'.split()]+[A('(#$genls brd ani)',UV),A('(#$genls pen brd)',UV),A('(#$genls fsh ani)',UV),A('(#$disjointWith brd fsh)',UV),A('(#$disjointWith ani veh)',UV)]
for u_ in 'flies swims walks'.split(): setup+=[A('(#$isa %s #$UnaryPredicate)'%u_,UV),A('(#$arg1Isa %s #$Thing)'%u_,UV)]
for b_ in 'haspart heavier'.split(): setup+=[A('(#$isa %s #$BinaryPredicate)'%b_,UV),A('(#$arg1Isa %s #$Thing)'%b_,UV),A('(#$arg2Isa %s #$Thing)'%b_,UV)]
setup+=[A('(#$isa weight #$BinaryPredicate)',UV),A('(#$arg1Isa weight #$Thing)',UV),A('(#$arg2Isa weight #$Mass)',UV),A('(#$isa haspart #$TransitiveBinaryPredicate)',UV)]
setup+=[A('(#$isa wingof #$UnaryFunction)',UV),A('(#$isa wingof #$ReifiableFunction)',UV),A('(#$arg1Isa wingof ani)',UV),A('(#$resultIsa wingof #$Individual)',UV)]
step('setup',*setup)
facts=[A('(#$isa twe brd)'),A('(#$isa opu pen)'),A('(#$isa nem fsh)'),A('(#$isa rex ani)'),A('(#$isa car veh)'),
 A('(weight twe (#$Kilogram 0.1))'),A('(weight opu (#$Kilogram 30))'),A('(weight nem (#$Kilogram 0.2))'),A('(weight rex (#$Kilogram 5000))'),A('(weight car (#$Kilogram 1200))'),
 A('(haspart twe (wingof twe))'),A('(haspart opu (wingof opu))'),A('(weight (wingof opu) (#$Kilogram 2))'),A('(haspart (wingof opu) fea)'),A('(#$isa fea #$Individual)',UV)]
step('facts',*facts)
R1='(#$implies (#$isa ?X brd) (flies ?X))'
rules=[A(R1),A('(#$exceptWhen (#$isa ?X pen) %s)'%R1),A('(#$implies (#$isa ?X fsh) (swims ?X))'),A('(#$implies (#$isa ?X pen) (swims ?X))'),
 A('(#$implies (#$and (#$isa ?X ani) (#$unknownSentence (flies ?X)) (#$unknownSentence (swims ?X))) (walks ?X))'),
 A('(#$implies (#$and (weight ?X ?A) (weight ?Y ?B) (#$greaterThan ?A ?B)) (heavier ?X ?Y))'),
 A('(#$implies (#$isa ?X fsh) (#$not (flies ?X)))')]
step('rules',*rules)
D2='(:max-transformation-depth 2)'
def N(q,ds=(D1,D2),mt='m'): return [Q(q,mt)]+[Q(q,mt,d) for d in ds]
step('defaults',*N('(flies ?X)'),*N('(flies twe)'),*N('(flies opu)'),*N('(#$not (flies opu))'),*N('(#$not (flies nem))'),*N('(swims ?X)'),*N('(walks ?X)'),*N('(walks rex)'),*N('(walks opu)'),*N('(#$and (#$isa ?X brd) (#$unknownSentence (flies ?X)))',()),*N('(#$and (#$isa ?X ani) (swims ?X) (#$isa ?X brd))'))
step('override',A('(flies opu)','m2'),*N('(flies ?X)',(D1,),'m2'),*N('(flies ?X)',(D1,)),A('(#$not (flies twe))','m2'),*N('(flies twe)',(D1,),'m2'),*N('(#$not (flies twe))',(D1,),'m2'),*N('(flies ?X)',(D1,),'m2'),A('(#$isa twe pen)','m2'),*N('(swims ?X)',(D1,),'m2'),A('(#$isa nem brd)','m2'),A('(#$isa car ani)','m2'),A('(#$isa car brd)','m2'))
step('weights',*N('(heavier ?X car)',(D1,)),*N('(heavier car ?X)',(D1,)),*N('(#$and (#$isa ?X ani) (heavier ?X opu))',(D1,)),*N('(#$and (weight ?X ?W) (#$greaterThan ?W (#$Kilogram 1)) (#$lessThan ?W (#$Kilogram 2000)))',()),*N('(#$and (weight opu ?A) (weight (wingof opu) ?B) (#$evaluate ?C (#$DifferenceFn ?A ?B)))',()),*N('(#$and (weight ?X ?W) (#$evaluate ?G (#$QuantityConversionFn #$Gram ?W)) (#$lessThan ?G (#$Gram 500)))',()),*N('(#$and (weight ?X ?W) (#$unknownSentence (#$thereExists ?Y (heavier ?Y ?X))))',(D1,)))
step('parts',*N('(haspart opu ?X)',()),*N('(haspart ?X fea)',()),*N('(haspart twe ?X)',()),*N('(#$isa (wingof twe) ?X)',()),*N('(#$termOfUnit ?T (wingof ?X))',()),*N('(#$and (haspart ?A ?P) (weight ?P ?W))',()),*N('(#$and (#$isa ?X brd) (haspart ?X ?P) (#$natFunction ?P wingof))',()),A('(haspart car (wingof car))'),*N('(haspart car ?X)',()),'(cyc-kill *opu*)','(csetq *opu* (cyc-create-new-ephemeral "ClycDsOpu"))',*N('(haspart ?X fea)',()),*N('(#$termOfUnit ?T (wingof ?X))',()),*N('(swims ?X)',(D1,)))

import random
random.seed(7)
NN=60
nodes=['n%d'%k for k in range(NN)]
setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV)]+[A('(#$isa %s #$Collection)'%c,UV) for c in 'nod red blu'.split()]+[A('(#$genls red nod)',UV),A('(#$genls blu nod)',UV),A('(#$disjointWith red blu)',UV)]
for b_ in 'edge reach twohop'.split(): setup+=[A('(#$isa %s #$BinaryPredicate)'%b_,UV),A('(#$arg1Isa %s nod)'%b_,UV),A('(#$arg2Isa %s nod)'%b_,UV)]
setup+=[A('(#$isa val #$BinaryPredicate)',UV),A('(#$arg1Isa val nod)',UV),A('(#$arg2Isa val #$Integer)',UV)]
step('setup',*setup)
facts=[]
for k,n in enumerate(nodes): facts.append(A('(#$isa %s %s)'%(n,'red' if k%3==0 else 'blu')))
step('nodes',*facts)
edges=set()
for k in range(NN-1):
    if k%10!=9: edges.add((k,k+1))
while len(edges)<110:
    a=random.randrange(NN); b=random.randrange(NN)
    if a<b: edges.add((a,b))
step('edges',*[A('(edge n%d n%d)'%e) for e in sorted(edges)])
step('vals',*[A('(val n%d %d)'%(k,(k*37)%23)) for k in range(NN)])
rules=[A('(#$implies (edge ?X ?Y) (reach ?X ?Y))'),A('(#$implies (#$and (edge ?X ?Y) (reach ?Y ?Z)) (reach ?X ?Z))'),A('(#$implies (#$and (edge ?X ?Y) (edge ?Y ?Z)) (twohop ?X ?Z))')]
step('rules',*rules)
D2='(:max-transformation-depth 2)'
def N(q,ds=(D1,),mt='m'): return [Q(q,mt)]+[Q(q,mt,d) for d in ds]
step('joins',*N('(edge ?X ?Y)',()),*N('(#$and (edge ?X ?Y) (edge ?Y ?Z))',()),*N('(#$and (edge ?X ?Y) (edge ?Y ?Z) (edge ?X ?Z))',()),*N('(#$and (edge ?X ?Y) (edge ?Y ?Z) (edge ?Z ?W))',()),*N('(#$and (edge n0 ?Y) (edge ?Y ?Z) (edge ?Z ?W))',()),*N('(#$and (edge ?X ?Y) (#$isa ?X red) (#$isa ?Y red))',()),*N('(#$and (edge ?X ?Y) (val ?X ?A) (val ?Y ?B) (#$greaterThan ?A ?B))',()),*N('(#$and (edge ?X ?Y) (val ?X ?A) (val ?Y ?A))',()),*N('(#$and (#$isa ?X red) (#$unknownSentence (#$thereExists ?Y (edge ?X ?Y))))',()),*N('(#$and (edge ?X ?Y) (edge ?X ?Z) (#$different ?Y ?Z) (edge ?Y ?Z))',()))
step('rulesq',*N('(twohop n0 ?X)'),*N('(twohop ?X n59)'),*N('(twohop ?X ?Y)'),*N('(reach n0 ?X)',(D1,D2)),*N('(reach ?X n59)',(D1,D2)),*N('(reach n50 ?X)',(D1,)),*N('(reach n0 n59)',(D1,)),*N('(reach n59 n0)',(D1,)),*N('(#$and (reach ?X n59) (#$isa ?X red))',(D1,)),*N('(#$and (reach n50 ?X) (val ?X ?V) (#$greaterThan ?V 15))',(D1,)),*N('(#$and (twohop ?X ?Y) (#$isa ?X red) (#$isa ?Y red))'))
step('limits',Q('(edge ?X ?Y)','m','(:max-number 5)'),Q('(reach ?X n59)','m','(:max-transformation-depth 1 :max-number 3)'),Q('(#$and (edge ?X ?Y) (edge ?Y ?Z))','m','(:productivity-limit 100)'),Q('(#$and (edge ?X ?Y) (edge ?Y ?Z))','m','(:max-problem-count 20)'),Q('(reach ?X ?Y)','m','(:max-transformation-depth 1 :max-time 60)'),Q('(#$and (#$isa ?X nod) (val ?X ?V) (#$lessThan ?V 3))','m'),Q('(#$isa ?X nod)','m'),Q('(#$and (#$isa ?X red) (#$isa ?X blu))','m'))

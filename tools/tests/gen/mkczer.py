# mkczer.py [NAME]: forms test NAME (default czerfam): CANONICALIZE-CYCL on
# hand-written shapes of sentence filled with stored vocabulary, to compare
# the two canonicalizers clause for clause. No shape puts an existential
# where it would be skolemized (the name of a skolem function is random).
import sys,itertools
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name=sys.argv[1] if len(sys.argv)>1 else 'czerfam'
P=['#$likesAsFriend','#$knows','#$loves']            # plain binary
S=['#$bordersOn','#$spouse','#$siblings']            # symmetric
C=['#$Dog','#$Person','#$Animal','#$Cat']
I=['#$BillClinton','#$HillaryClinton','#$GeorgeWBush']   # people: the plain predicates take agents
out=[]
def f(s,mt='#$BaseKB'): out.append('(canonicalize-cycl (quote %s) %s)'%(s,mt))
p,q,r=P; s1,s2,s3=S; c1,c2,c3,c4=C; i1,i2,i3=I
shapes=[
 # plain rules, variable numbering
 '(#$implies (%(p)s ?X ?Y) (%(q)s ?Y ?X))','(#$implies (%(p)s ?B ?A) (%(q)s ?A ?B))',
 '(#$implies (#$and (%(p)s ?X ?Y) (%(q)s ?Y ?Z)) (%(r)s ?X ?Z))','(#$implies (#$and (%(q)s ?Y ?Z) (%(p)s ?X ?Y)) (%(r)s ?X ?Z))',
 '(#$implies (#$and (#$isa ?X %(c1)s) (%(p)s ?X ?Y)) (#$isa ?Y %(c2)s))','(#$implies (#$and (%(p)s ?X ?Y) (#$isa ?X %(c1)s)) (#$isa ?Y %(c2)s))',
 '(#$implies (#$and (#$isa ?X %(c1)s) (#$isa ?Y %(c1)s) (#$isa ?Z %(c2)s) (%(p)s ?Z ?Y) (%(p)s ?Y ?X)) (%(q)s ?X ?Z))',
 # connectives
 '(#$implies (#$or (%(p)s ?X ?Y) (%(q)s ?X ?Y)) (%(r)s ?X ?Y))','(#$implies (%(p)s ?X ?Y) (#$or (%(q)s ?X ?Y) (%(r)s ?X ?Y)))',
 '(#$implies (%(p)s ?X ?Y) (#$and (%(q)s ?X ?Y) (%(r)s ?Y ?X)))','(#$implies (#$not (%(p)s ?X ?Y)) (%(q)s ?X ?Y))',
 '(#$implies (%(p)s ?X ?Y) (#$not (%(q)s ?X ?Y)))','(#$implies (#$and (%(p)s ?X ?Y) (#$not (%(q)s ?X ?Y))) (%(r)s ?X ?Y))',
 '(#$equiv (%(p)s ?X ?Y) (%(q)s ?Y ?X))','(#$xor (%(p)s ?X ?Y) (%(q)s ?X ?Y))','(#$not (#$and (%(p)s ?X ?Y) (%(q)s ?X ?Y)))',
 '(#$or (%(p)s ?X ?Y) (%(q)s ?X ?Y))','(#$and (%(p)s %(i1)s %(i2)s) (%(q)s %(i2)s %(i1)s))','(#$not (#$not (%(p)s %(i1)s %(i2)s)))',
 '(#$not (%(p)s %(i1)s %(i2)s))','(#$implies (#$implies (%(p)s ?X ?Y) (%(q)s ?X ?Y)) (%(r)s ?X ?Y))',
 '(#$implies (%(p)s ?X ?Y) (#$implies (%(q)s ?Y ?Z) (%(r)s ?X ?Z)))','(#$implies (#$and (%(p)s ?X ?Y) (#$or (%(q)s ?X ?Z) (%(r)s ?X ?Z))) (%(p)s ?Y ?Z))',
 '(#$implies (#$not (#$or (%(p)s ?X ?Y) (%(q)s ?X ?Y))) (%(r)s ?X ?Y))','(#$implies (#$not (#$and (%(p)s ?X ?Y) (%(q)s ?X ?Y))) (%(r)s ?X ?Y))',
 # quantifiers that are not skolemized
 '(#$forAll ?X (#$implies (#$isa ?X %(c1)s) (#$isa ?X %(c3)s)))','(#$forAll ?X (#$forAll ?Y (#$implies (%(p)s ?X ?Y) (%(q)s ?Y ?X))))',
 '(#$implies (#$thereExists ?Y (%(p)s ?X ?Y)) (#$isa ?X %(c2)s))','(#$implies (#$and (#$isa ?X %(c2)s) (#$thereExists ?Y (#$and (%(p)s ?X ?Y) (%(q)s ?Y ?X)))) (%(r)s ?X ?X))',
 '(#$implies (#$forAll ?Y (%(p)s ?X ?Y)) (#$isa ?X %(c2)s))','(#$not (#$thereExists ?X (#$and (#$isa ?X %(c1)s) (#$isa ?X %(c4)s))))',
 '(#$implies (#$thereExists ?X (%(p)s ?X ?Y)) (#$thereExists ?X (%(q)s ?X ?Y)))' if False else '(#$implies (#$thereExists ?X (%(p)s ?X ?Y)) (%(q)s ?Y ?Y))',
 # quantifiers the server wraps in #$trueSentence (recorded: Clyc drops or skolemizes them)
 '(#$implies (%(p)s ?X ?Y) (#$forAll ?Z (%(q)s ?X ?Z)))','(#$implies (#$and (%(p)s ?X ?Y) (#$forAll ?Z (%(q)s ?Y ?Z))) (%(r)s ?X ?Y))',
 '(#$implies (#$not (#$forAll ?Z (%(q)s ?X ?Z))) (%(r)s ?X ?X))','(#$or (#$forAll ?Z (%(q)s ?X ?Z)) (%(r)s ?X ?X))',
 '(#$implies (%(p)s ?X ?Y) (#$not (#$thereExists ?Z (%(q)s ?X ?Z))))','(#$forAll ?X (#$implies (#$forAll ?Y (%(p)s ?X ?Y)) (%(q)s ?X ?X)))',
 '(#$implies (#$thereExists ?Y (#$forAll ?Z (%(p)s ?Y ?Z))) (%(q)s ?X ?X))','(#$implies (#$knownSentence (#$thereExists ?Y (%(p)s ?X ?Y))) (%(q)s ?X ?X))',
 '(#$forAll ?Z (%(q)s %(i1)s ?Z))','(#$not (#$thereExists ?Z (%(q)s %(i1)s ?Z)))','(#$and (%(p)s ?X ?Y) (#$forAll ?Z (%(q)s ?X ?Z)))',
 '(#$implies (#$thereExistAtLeast 2 ?Y (%(p)s ?X ?Y)) (%(q)s ?X ?X))','(#$implies (#$thereExistAtMost 2 ?Y (%(p)s ?X ?Y)) (%(q)s ?X ?X))',
 '(#$implies (#$forAll ?Y (#$implies (%(p)s ?X ?Y) (%(q)s ?X ?Y))) (%(r)s ?X ?X))','(#$implies (%(p)s ?X ?Y) (#$forAll ?Z (#$implies (%(q)s ?X ?Z) (%(r)s ?Z ?X))))',
 # symmetric predicates and argument order
 '(%(s1)s %(i2)s %(i1)s)','(%(s1)s %(i1)s %(i2)s)','(#$implies (%(s1)s ?X ?Y) (%(p)s ?X ?Y))','(#$implies (%(s1)s ?Y ?X) (%(p)s ?X ?Y))',
 '(#$implies (%(p)s ?X ?Y) (%(s1)s ?Y ?X))','(#$implies (%(p)s ?X ?Y) (%(s1)s ?X ?Y))','(#$implies (#$isa ?X %(c2)s) (%(s2)s ?X %(i1)s))','(#$implies (#$isa ?X %(c2)s) (%(s2)s %(i1)s ?X))',
 '(#$implies (%(s1)s ?X %(i1)s) (%(s1)s ?X %(i2)s))','(#$implies (%(s1)s %(i3)s ?X) (%(s1)s %(i2)s ?X))','(#$implies (%(s1)s ?X ?Y) (%(s1)s ?Y ?X))',
 '(#$implies (#$and (%(s1)s ?X ?Y) (%(s1)s ?Y ?Z)) (%(s1)s ?Z ?X))','(#$different ?X ?Y)','(#$implies (%(p)s ?X ?Y) (#$different ?Y ?X))',
 '(#$implies (#$and (%(p)s ?X ?Y) (#$different ?Y ?X)) (%(q)s ?X ?Y))','(#$implies (#$and (#$different ?Y ?X) (%(p)s ?X ?Y)) (%(q)s ?X ?Y))',
 '(#$implies (#$and (%(p)s ?X ?Y) (#$different ?X ?Y ?Z) (%(p)s ?Y ?Z)) (%(q)s ?X ?Z))','(#$implies (#$and (%(p)s ?X ?Y) (#$equals ?X ?Y)) (%(q)s ?X ?Y))',
 '(#$implies (#$and (%(p)s ?X ?Y) (#$equals ?Y %(i1)s)) (%(q)s ?X ?Y))','(#$implies (%(p)s ?X ?Y) (#$equals ?X ?Y))',
 # function terms
 '(#$implies (#$isa ?X (#$JuvenileFn %(c1)s)) (#$isa ?X %(c1)s))','(#$implies (#$isa ?X (#$JuvenileFn ?C)) (#$isa ?X ?C))','(#$implies (#$isa ?X ?C) (#$genls (#$JuvenileFn ?C) ?C))',
 '(#$implies (#$genls ?C %(c3)s) (#$genls (#$GroupFn (#$JuvenileFn ?C)) (#$GroupFn ?C)))','(#$genls (#$JuvenileFn ?C) (#$GroupFn ?C))',
 '(#$implies (#$and (#$isa ?X %(c1)s) (#$termOfUnit ?T (#$JuvenileFn ?C))) (#$isa ?X ?T))','(#$implies (#$isa ?X (#$GroupFn (#$GroupFn ?C))) (#$isa ?X (#$GroupFn ?C)))',
 '(#$implies (%(p)s ?X ?Y) (%(q)s (#$BorderBetweenFn ?X ?Y) ?X))','(#$implies (%(p)s ?X ?Y) (%(q)s (#$BorderBetweenFn ?Y ?X) ?X))','(%(p)s (#$BorderBetweenFn %(i2)s %(i1)s) %(i3)s)',
 # arithmetic
 '(#$implies (#$and (#$greaterThan ?X ?Y) (#$greaterThan ?Y ?Z)) (#$greaterThan ?X ?Z))','(#$implies (#$evaluate ?Z (#$PlusFn ?X ?Y)) (#$greaterThanOrEqualTo ?Z ?X))',
 '(#$implies (#$greaterThan ?X (#$PlusFn ?Y 1)) (#$greaterThan ?X ?Y))','(#$implies (#$greaterThan (#$PlusFn ?Y 1) ?X) (#$greaterThanOrEqualTo ?Y ?X))',
 '(#$implies (#$equals ?Z (#$PlusFn ?X ?Y)) (#$greaterThanOrEqualTo ?Z ?X))','(#$implies (#$numericallyEquals ?Z (#$TimesFn ?X 2)) (#$greaterThanOrEqualTo ?Z ?X))',
 '(#$implies (#$evaluate ?Z (#$PlusFn ?Y ?X)) (#$evaluate ?Z (#$PlusFn ?X ?Y)))','(#$implies (#$evaluate ?Z (#$TimesFn (#$PlusFn ?X 1) ?Y)) (#$greaterThanOrEqualTo ?Z ?Y))',
 '(#$greaterThan (#$PlusFn 1 2) 2)','(#$implies (#$greaterThan ?X 3) (#$greaterThan (#$TimesFn ?X 2) 6))','(#$implies (#$evaluate ?Z (#$PlusFn 2 ?X 1)) (#$greaterThan ?Z ?X))',
 # sentences as arguments
 '(#$implies (#$knownSentence (%(p)s ?X ?Y)) (%(q)s ?X ?Y))','(#$implies (#$and (%(p)s ?X ?Y) (#$unknownSentence (%(q)s ?X ?Y))) (%(r)s ?X ?Y))',
 '(#$implies (#$and (%(p)s ?X ?Y) (#$unknownSentence (#$thereExists ?Z (%(q)s ?X ?Z)))) (%(r)s ?X ?Y))','(#$implies (#$ist ?M (%(p)s ?X ?Y)) (%(q)s ?X ?Y))',
 '(#$implies (#$ist #$BaseKB (%(p)s ?X ?Y)) (%(q)s ?X ?Y))','(#$implies (%(p)s ?X ?Y) (#$ist #$UniversalVocabularyMt (%(q)s ?X ?Y)))','(#$ist #$UniversalVocabularyMt (%(p)s %(i1)s %(i2)s))',
 '(#$implies (#$ist ?M (#$and (%(p)s ?X ?Y) (%(q)s ?Y ?X))) (#$ist ?M (%(r)s ?X ?Y)))','(#$implies (#$ist ?M (#$or (%(p)s ?X ?Y) (%(q)s ?Y ?X))) (#$ist ?M (%(r)s ?X ?Y)))',
 '(#$implies (#$ist ?M (#$not (%(p)s ?X ?Y))) (#$ist ?M (%(r)s ?X ?Y)))','(#$implies (#$ist ?M (#$implies (%(p)s ?X ?Y) (%(q)s ?X ?Y))) (#$ist ?M (%(r)s ?X ?Y)))',
 '(#$implies (#$trueSentence (%(p)s ?X ?Y)) (%(q)s ?X ?Y))','(#$implies (%(p)s ?X ?Y) (#$trueSentence (#$and (%(q)s ?X ?Y) (%(r)s ?X ?Y))))','(#$trueSentence (%(p)s %(i1)s %(i2)s))',
 '(#$trueSentence (#$implies (%(p)s ?X ?Y) (%(q)s ?X ?Y)))','(#$implies (#$assertedSentence (%(p)s ?X ?Y)) (%(q)s ?X ?Y))','(#$implies (#$admittedSentence (%(p)s ?X ?Y)) (%(q)s ?X ?Y))',
 # exceptions
 '(#$exceptWhen (#$isa ?X %(c4)s) (#$implies (%(p)s ?X ?Y) (%(q)s ?X ?Y)))','(#$exceptFor %(i1)s (#$implies (#$isa ?X %(c2)s) (%(q)s ?X ?X)))',
 # terms that bind variables
 '(#$implies (#$elementOf ?X (#$TheSetOf ?Y (%(p)s ?Y %(i1)s))) (%(q)s ?X %(i1)s))','(#$implies (#$isa ?X (#$TheCollectionOf ?Y (%(p)s ?Y %(i1)s))) (%(q)s ?X %(i1)s))',
 '(#$implies (#$and (#$elementOf ?X (#$TheSetOf ?Y (%(p)s ?Y ?Z))) (%(q)s ?Z ?Z)) (%(q)s ?X ?Z))','(#$genlPreds %(p)s (#$Kappa (?A ?B) (%(q)s ?B ?A)))',
 '(#$implies (#$elementOf ?X (#$TheSet %(i2)s %(i1)s)) (%(q)s ?X %(i3)s))','(#$implies (#$elementOf ?X (#$TheSet ?B ?A)) (#$elementOf ?X (#$TheSet ?A ?B)))',
 '(#$implies (#$memberOfList ?X (#$TheList %(i2)s %(i1)s)) (%(q)s ?X %(i3)s))',
 # variables in odd places
 '(#$implies (#$and (#$isa ?P #$BinaryPredicate) (?P ?X ?Y)) (%(q)s ?X ?Y))','(#$implies (#$and (?P ?X ?Y) (#$genlPreds ?P %(p)s)) (%(p)s ?X ?Y))',
 '(#$implies (#$and (#$isa ?F #$UnaryFunction) (#$isa ?X %(c1)s)) (#$isa (?F ?X) #$Thing))','(#$implies (%(p)s ?X ?X) (%(q)s ?X ?X))','(#$implies (%(p)s ?X ?Y) (%(p)s ?X ?Y))',
 '(#$implies (#$and (%(p)s ?X ?Y) (%(p)s ?X ?Y)) (%(q)s ?X ?Y))','(#$implies (%(p)s ?X ?Y) (#$or (%(q)s ?X ?Y) (%(q)s ?X ?Y)))','(#$implies (#$and (%(p)s ?X ?Y) #$True) (%(q)s ?X ?Y))',
 '(#$implies #$False (%(q)s ?X ?Y))','(#$implies (%(p)s ?X ?Y) #$True)','(#$implies (%(p)s ?X ?Y) #$False)','(#$or (%(p)s %(i1)s %(i2)s) #$True)','(#$and (%(p)s %(i1)s %(i2)s) #$False)',
 '(#$implies (%(p)s ?X ??Y) (%(q)s ?X ?X))','(#$implies (%(p)s ?X . ?REST) (%(q)s ?X ?X))','(#$implies (#$and (%(p)s ?X ?Y) (#$isa ?Y %(c1)s)) (%(q)s ?X "a string"))',
 '(#$implies (#$and (%(p)s ?X ?Y) (#$isa ?Y %(c1)s)) (%(q)s ?X 3.5))','(%(p)s ?X %(i1)s)','(#$isa ?X #$Thing)','(#$implies (#$isa ?X %(c1)s) (#$isa ?X ?X))',
]
vocab=[dict(p=p,q=q,r=r,s1=s1,s2=s2,c1=c1,c2=c2,c3=c3,c4=c4,i1=i1,i2=i2,i3=i3),
       dict(p=r,q=p,r=q,s1=s3,s2=s1,c1=c4,c2=c2,c3=c3,c4=c1,i1=i3,i2=i1,i3=i2)]
for v in vocab:
    for s in shapes: f(s%v)
for s in shapes[:25]: f(s%vocab[0],'#$HumanSocialLifeMt')
open(T+name+'-forms.txt','w').write('\n'.join(out)+'\n')
print(len(out),'forms')

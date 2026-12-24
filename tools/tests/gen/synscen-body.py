D2='(:max-transformation-depth 2)'
def N(q,ds=(D1,D2),mt='m'): return [Q(q,mt)]+[Q(q,mt,d) for d in ds]
setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV)]
setup+=[A('(#$isa %s #$Collection)'%c,UV) for c in 'thing box ball red blue'.split()]+[A('(#$genls box thing)',UV),A('(#$genls ball thing)',UV),A('(#$genls red thing)',UV),A('(#$genls blue thing)',UV),A('(#$disjointWith box ball)',UV),A('(#$disjointWith red blue)',UV)]
def bp(p,a='thing',b='thing',extra=()):
    l=[A('(#$isa %s #$BinaryPredicate)'%p,UV),A('(#$arg1Isa %s %s)'%(p,a),UV),A('(#$arg2Isa %s %s)'%(p,b),UV)]
    return l+[A('(#$isa %s %s)'%(p,e),UV) for e in extra]
for p in 'inside on touches bigger holds near same lid':
    pass
for p in 'inside on touches bigger holds near same lid twin'.split(): setup+=bp(p)
setup+=bp('size','thing','#$Integer')
for u_ in 'full empty stacked top bottom loose odd paired heavy plain marked safe'.split(): setup+=[A('(#$isa %s #$UnaryPredicate)'%u_,UV),A('(#$arg1Isa %s thing)'%u_,UV)]
step('setup',*setup)
facts=[A('(#$isa %s box)'%b) for b in 'b1 b2 b3 b4'.split()]+[A('(#$isa %s ball)'%b) for b in 'o1 o2 o3'.split()]+[A('(#$isa b1 red)'),A('(#$isa b2 blue)'),A('(#$isa o1 red)'),A('(#$isa o2 red)'),A('(#$isa o3 blue)'),
 A('(inside o1 b1)'),A('(inside o2 b1)'),A('(inside o3 b2)'),A('(on b1 b2)'),A('(on b2 b3)'),A('(touches b3 b4)'),A('(size b1 3)'),A('(size b2 5)'),A('(size b3 7)'),A('(size b4 7)'),A('(size o1 1)'),A('(size o2 1)'),A('(size o3 2)'),A('(marked b4)'),A('(marked o1)')]
step('facts',*facts)
R=[
 '(#$implies (#$thereExists ?X (inside ?X ?B)) (full ?B))',
 '(#$implies (#$and (#$isa ?B box) (#$not (#$thereExists ?X (inside ?X ?B)))) (empty ?B))',
 '(#$implies (#$and (#$isa ?B box) (#$unknownSentence (#$thereExists ?X (inside ?X ?B)))) (loose ?B))',
 '(#$implies (#$or (on ?A ?B) (on ?B ?A)) (stacked ?A))',
 '(#$implies (on ?A ?B) (#$and (touches ?A ?B) (bigger ?B ?A)))',
 '(#$implies (#$isa ?B box) (#$thereExists ?L (lid ?B ?L)))',
 '(#$implies (#$and (stacked ?A) (#$forAll ?B (#$not (on ?B ?A)))) (top ?A))',
 '(#$implies (#$and (stacked ?A) (#$unknownSentence (#$thereExists ?B (on ?B ?A)))) (top ?A))',
 '(#$equiv (near ?A ?B) (touches ?A ?B))',
 '(#$implies (#$and (size ?A ?N) (size ?B ?N) (#$different ?A ?B)) (same ?A ?B))',
 '(#$implies (#$and (inside ?X ?B) (#$thereExists ?Y (#$and (inside ?Y ?B) (#$different ?X ?Y)))) (paired ?X))',
 '(#$implies (#$and (#$isa ?X ball) (#$unknownSentence (paired ?X))) (odd ?X))',
 '(#$implies (#$and (#$isa ?B box) (#$unknownSentence (#$thereExists ?X (#$and (inside ?X ?B) (#$unknownSentence (marked ?X)))))) (safe ?B))',
 '(#$implies (#$not (marked ?X)) (plain ?X))',
 '(#$implies (#$and (#$isa ?X thing) (#$unknownSentence (marked ?X))) (plain ?X))',
 '(#$implies (#$and (inside ?X ?B) (size ?X ?N) (#$greaterThan ?N 1)) (#$or (heavy ?B) (marked ?B)))',
 '(#$implies (#$implies (inside ?X ?B) (marked ?X)) (holds ?B ?X))',
 '(#$implies (#$and (inside ?X ?B) (inside ?Y ?B) (#$isa ?X red) (#$isa ?Y red) (#$different ?X ?Y)) (twin ?X ?Y))',
 '(#$not (#$and (inside ?X ?B) (inside ?B ?X)))',
 '(#$forAll ?X (#$implies (#$isa ?X ball) (#$thereExists ?B (near ?X ?B))))',
 '(#$implies (#$thereExistAtLeast 2 ?X (inside ?X ?B)) (heavy ?B))',
 '(#$implies (#$thereExistExactly 1 ?X (inside ?X ?B)) (bottom ?B))',
 '(#$or (#$not (size ?A ?N)) (#$not (#$greaterThan ?N 6)) (heavy ?A))',
 '(#$implies (holds ?B ?X) (#$implies (marked ?B) (safe ?X)))',
 '(#$implies (#$isa ?B ball) (#$thereExistExactly 1 ?X (holds ?X ?B)))',
 '(#$implies (#$isa ?B box) (#$thereExistAtLeast 2 ?X (twin ?B ?X)))',
 '(#$implies (#$isa ?B ball) (#$thereExistAtMost 2 ?X (bigger ?B ?X)))',
 '(#$thereExistExactly 3 ?X (same b1 ?X))',
]
for i,r in enumerate(R): step('r%d'%(i+1),A(r))
QS=['(full ?B)','(empty ?B)','(loose ?B)','(stacked ?A)','(touches ?A ?B)','(bigger ?A ?B)','(lid ?B ?L)','(lid b1 ?L)','(top ?A)','(near ?A ?B)','(near b4 ?X)','(same ?A ?B)','(paired ?X)','(odd ?X)','(safe ?B)','(plain ?X)','(heavy ?B)','(holds ?B ?X)','(twin ?X ?Y)','(bottom ?B)','(#$not (inside b1 o1))','(#$not (inside ?B o1))','(#$thereExists ?B (near o1 ?B))','(#$thereExists ?L (lid b3 ?L))','(#$not (heavy b1))','(#$not (marked ?B))','(holds ?X o1)','(twin b1 ?X)','(same b1 ?X)','(#$thereExistExactly 2 ?X (inside ?X b1))','(#$thereExistAtLeast 3 ?X (inside ?X b1))','(#$thereExistAtMost 1 ?X (inside ?X ?B))']
for i in range(0,len(QS),4):
    fs=[]
    for q in QS[i:i+4]: fs+=N(q)
    step('q%d'%(i//4+1),*fs)
step('change',A('(inside o3 b3)'),*N('(full ?B)',(D1,)),*N('(loose ?B)',(D1,)),*N('(safe ?B)',(D1,)),U('(inside o2 b1)'),*N('(paired ?X)',(D1,)),*N('(odd ?X)',(D1,D2)),*N('(twin ?X ?Y)',(D1,)),U('(on b1 b2)'),*N('(top ?A)',(D1,D2)),*N('(stacked ?A)',(D1,)),*N('(touches ?A ?B)',(D1,)),A('(marked o3)'),*N('(safe ?B)',(D1,)),*N('(plain ?X)',(D1,)))
step('killed','(cyc-kill *inside*)','(csetq *inside* (cyc-create-new-ephemeral "clycSyInside"))',*N('(full ?B)',(D1,)),*N('(stacked ?A)',(D1,)),*N('(same ?A ?B)',(D1,)),*N('(plain ?X)',(D1,)),*N('(lid ?B ?L)',(D1,)))

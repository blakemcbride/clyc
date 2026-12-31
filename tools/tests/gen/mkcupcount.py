import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'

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

name='cupcount'
terms=[(n,'ClycCc'+n.capitalize()) for n in 'm m2 team match'.split()+['t%d'%k for k in range(1,7)]+['g%d'%k for k in range(1,9)]]+[(n,'clycCc'+n.capitalize()) for n in 'home away hs as rnd played won lost drew beat above margin highscoring unbeaten points earlier rival rematch winless shutout topped'.split()]
D3='(:max-transformation-depth 3)'
setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa m2 #$Microtheory)',UV),A('(#$genlMt m2 m)',UV)]
setup+=[A('(#$isa %s #$Collection)'%c,UV) for c in 'team match'.split()]+[A('(#$disjointWith team match)',UV)]
def bp(p,a,b,extra=()):
    l=[A('(#$isa %s #$BinaryPredicate)'%p,UV),A('(#$arg1Isa %s %s)'%(p,a),UV),A('(#$arg2Isa %s %s)'%(p,b),UV)]
    return l+[A('(#$isa %s %s)'%(p,e),UV) for e in extra]
setup+=bp('home','match','team')+bp('away','match','team')+bp('hs','match','#$Integer')+bp('as','match','#$Integer')+bp('rnd','match','#$Integer')+bp('played','team','match')+bp('won','team','match')+bp('lost','team','match')+bp('drew','team','match')+bp('beat','team','team')+bp('above','team','team')+bp('margin','match','#$Integer')+bp('earlier','match','match')+bp('rival','team','team',('#$SymmetricBinaryPredicate',))+bp('rematch','match','match')+bp('topped','team','team',('#$AsymmetricBinaryPredicate',))
setup+=[A('(#$isa points #$TernaryPredicate)',UV),A('(#$arg1Isa points team)',UV),A('(#$arg2Isa points match)',UV),A('(#$arg3Isa points #$Integer)',UV)]
for u_,c in (('highscoring','match'),('unbeaten','team'),('winless','team'),('shutout','match')): setup+=[A('(#$isa %s #$UnaryPredicate)'%u_,UV),A('(#$arg1Isa %s %s)'%(u_,c),UV)]
setup+=[A('(#$arg2Format %s #$SingleEntry)'%p,UV) for p in 'home away hs as rnd'.split()]
step('setup',*setup)
G={1:(1,2,3,1,1),2:(3,4,0,0,1),3:(5,6,2,4,1),4:(2,3,1,0,2),5:(4,5,2,2,2),6:(6,1,1,2,2),7:(2,1,5,0,3),8:(3,6,0,1,3)}
facts=[A('(#$isa t%d team)'%k) for k in range(1,7)]+[A('(#$isa g%d match)'%k) for k in range(1,9)]
for g,(h,a,x,y,r) in G.items(): facts+=[A('(home g%d t%d)'%(g,h)),A('(away g%d t%d)'%(g,a)),A('(hs g%d %d)'%(g,x)),A('(as g%d %d)'%(g,y)),A('(rnd g%d %d)'%(g,r))]
step('facts',*facts,A('(topped t1 t2)'),A('(rival t4 t6)'))
rules=[A('(#$implies (home ?M ?T) (played ?T ?M))'),A('(#$implies (away ?M ?T) (played ?T ?M))'),
 A('(#$implies (#$and (home ?M ?T) (hs ?M ?H) (as ?M ?A) (#$greaterThan ?H ?A)) (won ?T ?M))'),
 A('(#$implies (#$and (away ?M ?T) (hs ?M ?H) (as ?M ?A) (#$lessThan ?H ?A)) (won ?T ?M))'),
 A('(#$implies (#$and (home ?M ?T) (hs ?M ?H) (as ?M ?A) (#$lessThan ?H ?A)) (lost ?T ?M))'),
 A('(#$implies (#$and (away ?M ?T) (hs ?M ?H) (as ?M ?A) (#$greaterThan ?H ?A)) (lost ?T ?M))'),
 A('(#$implies (#$and (played ?T ?M) (hs ?M ?H) (as ?M ?H)) (drew ?T ?M))'),
 A('(#$implies (#$and (won ?T ?M) (lost ?U ?M)) (beat ?T ?U))'),
 A('(#$implies (beat ?X ?Y) (above ?X ?Y))'),
 A('(#$implies (#$and (beat ?X ?Y) (above ?Y ?Z)) (above ?X ?Z))'),
 A('(#$implies (#$and (hs ?M ?H) (as ?M ?A) (#$evaluate ?D (#$AbsoluteValueFn (#$DifferenceFn ?H ?A)))) (margin ?M ?D))'),
 A('(#$implies (#$and (hs ?M ?H) (as ?M ?A) (#$evaluate ?S (#$PlusFn ?H ?A)) (#$greaterThan ?S 4)) (highscoring ?M))'),
 A('(#$implies (#$and (#$isa ?T team) (#$unknownSentence (#$thereExists ?M (lost ?T ?M)))) (unbeaten ?T))'),
 A('(#$implies (#$and (#$isa ?T team) (#$unknownSentence (#$thereExists ?M (won ?T ?M)))) (winless ?T))'),
 A('(#$implies (won ?T ?M) (points ?T ?M 3))'),A('(#$implies (drew ?T ?M) (points ?T ?M 1))'),A('(#$implies (lost ?T ?M) (points ?T ?M 0))'),
 A('(#$implies (#$and (rnd ?M ?R) (rnd ?N ?Q) (#$lessThan ?R ?Q)) (earlier ?M ?N))'),
 A('(#$implies (#$and (home ?M ?T) (away ?M ?U)) (rival ?T ?U))'),
 A('(#$implies (#$and (home ?M ?T) (away ?M ?U) (home ?N ?U) (away ?N ?T)) (rematch ?M ?N))'),
 A('(#$implies (#$or (hs ?M 0) (as ?M 0)) (shutout ?M))')]
step('rules',*rules)
D12=(D1,D2); D23=(D2,D3)
step('c1',*N('(#$extentCardinality (#$TheSetOf ?M (won t1 ?M)) ?N)',D12))
step('c2',*N('(#$and (#$isa ?T team) (#$extentCardinality (#$TheSetOf ?M (won ?T ?M)) ?N))',D12))
step('c3',*N('(#$extentCardinality (#$TheSetOf ?Y (beat t1 ?Y)) ?N)',D23))
step('c4',*N('(#$and (#$isa ?T team) (#$extentCardinality (#$TheSetOf ?U (beat ?T ?U)) ?N) (#$greaterThan ?N 1))',D23))
step('c5',*N('(#$thereExistAtLeast 2 ?M (won t1 ?M))',D12))
step('c6',*N('(#$thereExistExactly 2 ?M (won t2 ?M))',D12))
step('c7',*N('(#$thereExistAtMost 1 ?M (won t1 ?M))',D12))
step('c8',*N('(#$and (#$isa ?T team) (#$thereExistAtLeast 2 ?M (won ?T ?M)))',D12))
step('c9',*N('(#$and (#$isa ?T team) (#$unknownSentence (#$thereExists ?U (beat ?U ?T))))',D23))
step('c10',*N('(#$forAll ?M (#$implies (played t1 ?M) (highscoring ?M)))',D12))
step('c11',*N('(#$forAll ?M (#$implies (home ?M t2) (won t2 ?M)))',D12))
step('c12',*N('(#$evaluate ?N (#$CardinalityFn (#$TheSetOf ?M (won t1 ?M))))',D12))
step('c13',*N('(#$elementOf ?T (#$TheSetOf ?X (unbeaten ?X)))',D23))
step('c14',*N('(#$elementOf t1 (#$TheSetOf ?X (#$thereExists ?M (won ?X ?M))))',D12))
step('c15',*N('(#$subsetOf (#$TheSetOf ?M (won t1 ?M)) (#$TheSetOf ?M (played t1 ?M)))',D12))
step('c16',*N('(#$and (won ?T ?M) (#$unknownSentence (#$thereExists ?N (#$and (won ?T ?N) (#$different ?M ?N)))))',D12))
step('c17',*N('(#$and (#$isa ?T team) (#$unknownSentence (#$thereExists ?M (#$and (played ?T ?M) (#$unknownSentence (won ?T ?M))))))',D12))
step('c18',*N('(#$knownSentence (won t1 g1))',D12))
step('c19',*N('(#$and (#$isa ?T team) (#$knownSentence (#$thereExists ?M (drew ?T ?M))))',D23))
step('c20',*N('(#$and (#$isa ?T team) (#$not (#$thereExists ?M (won ?T ?M))))',D12))
step('c21',*N('(#$and (#$isa ?M match) (#$thereExistExactly 1 ?T (won ?T ?M)))',D12))
step('c22',*N('(#$and (#$isa ?M match) (#$extentCardinality (#$TheSetOf ?T (drew ?T ?M)) 2))',D23))
step('c23',*N('(#$and (points ?T ?M ?P) (#$evaluate ?Q (#$TimesFn ?P 2)) (#$greaterThan ?Q 5))',D23))
step('c24',*N('(#$and (margin ?M ?D) (margin ?N ?E) (#$evaluate ?S (#$PlusFn ?D ?E)) (#$equals ?S 7))',D12))
step('c25',*N('(#$and (#$isa ?T team) (#$trueSentence (#$thereExists ?M (won ?T ?M))))',D12))
step('c26',*N('(#$and (beat ?X ?Y) (#$extentCardinality (#$TheSetOf ?M (won ?Y ?M)) ?N))',D23))
step('c27',*N('(#$sentenceImplies (won t1 g1) (played t1 g1))',D12))
step('c28',*N('(#$and (won ?T ?M) (#$assertedSentence (home ?M ?T)))',D12))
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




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

name='cupscen'
terms=[(n,'ClycCu'+n.capitalize()) for n in 'm m2 team match'.split()+['t%d'%k for k in range(1,7)]+['g%d'%k for k in range(1,9)]]+[(n,'clycCu'+n.capitalize()) for n in 'home away hs as rnd played won lost drew beat above margin highscoring unbeaten points earlier rival rematch winless shutout topped'.split()]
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
DS=(D1,D2,D3)
step('d1',*N('(played t1 ?M)'),*N('(played ?T g1)'),*N('(played ?T ?M)',(D1,)),*N('(margin ?M ?D)',(D1,)),*N('(margin ?M 0)',(D1,)),*N('(margin g7 ?D)',(D1,)),*N('(highscoring ?M)',(D1,)),*N('(earlier g1 ?N)',(D1,)),*N('(earlier ?M g8)',(D1,)),*N('(earlier ?M ?N)',(D1,)),*N('(rival t1 ?U)',(D1,)),*N('(rival ?T t1)',(D1,)),*N('(rival t6 ?U)',(D1,)),*N('(rival ?T ?U)',(D1,)),*N('(rematch ?M ?N)',(D1,)),*N('(rematch g1 ?N)',(D1,)),*N('(shutout ?M)',(D1,)),*N('(shutout g2)',(D1,)),*N('(topped t2 t1)',()),*N('(#$not (topped t2 t1))',()),*N('(#$not (topped t1 t2))',()),*N('(#$not (topped t3 t1))',()))
step('wins',*N('(won ?T ?M)',(D1,)),*N('(won t1 ?M)',(D1,)),*N('(won ?T g1)',(D1,)),*N('(lost ?T ?M)',(D1,)),*N('(lost t1 ?M)',(D1,)),*N('(drew ?T ?M)',DS),*N('(drew t3 ?M)',DS),*N('(drew ?T g5)',DS),*N('(points t1 ?M ?P)',DS),*N('(points ?T g1 ?P)',DS),*N('(points ?T ?M 3)',DS),*N('(points ?T ?M 1)',DS),*N('(points ?T ?M ?P)',DS))
step('beat',*N('(beat ?X ?Y)',DS),*N('(beat t1 ?Y)',DS),*N('(beat ?X t1)',DS),*N('(beat t2 t1)',DS),*N('(beat t1 t2)',DS),*N('(beat t1 t3)',DS),*N('(#$and (beat ?X ?Y) (beat ?Y ?X))',DS))
D4='(:max-transformation-depth 4)';D5='(:max-transformation-depth 5)'
step('above',*N('(above t1 ?Z)',(D2,D3)),*N('(above ?X t3)',(D2,D3)),*N('(above t6 ?Z)',(D2,D3)),*N('(above t6 t3)',(D2,D3)),*N('(above t1 t1)',(D2,D3)),*N('(above ?X ?Z)',(D2,D3)))
step('neg',*N('(unbeaten ?T)',DS),*N('(unbeaten t6)',DS),*N('(unbeaten t1)',DS),*N('(winless ?T)',DS),*N('(winless t5)',DS),*N('(#$and (unbeaten ?T) (winless ?T))',DS),*N('(#$and (#$isa ?T team) (#$unknownSentence (unbeaten ?T)))',DS),*N('(#$and (#$isa ?M match) (#$unknownSentence (#$thereExists ?T (won ?T ?M))))',(D1,)),*N('(#$and (#$isa ?M match) (#$unknownSentence (shutout ?M)))',(D1,)),*N('(#$not (won t1 g7))',(D1,)),*N('(#$not (played t1 g2))',(D1,)))
step('joins',*N('(#$and (won ?T ?M) (highscoring ?M))',(D1,D2)),*N('(#$and (won ?T ?M) (rnd ?M 1))',(D1,)),*N('(#$and (won ?T ?M) (earlier ?M ?N) (lost ?T ?N))',(D1,D2,D3)),*N('(#$and (played ?T ?M) (played ?T ?N) (earlier ?M ?N))',(D1,D2)),*N('(#$and (home ?M ?T) (won ?T ?M))',(D1,)),*N('(#$and (away ?M ?T) (won ?T ?M) (margin ?M ?D) (#$greaterThan ?D 1))',(D1,D2)),*N('(#$and (points ?T ?M ?P) (#$greaterThan ?P 0) (rnd ?M 2))',(D2,)),*N('(#$and (beat ?X ?Y) (rival ?X ?Y))',(D2,D3)),*N('(#$and (rematch ?M ?N) (won ?T ?M) (won ?T ?N))',(D1,D2)),*N('(#$and (rematch ?M ?N) (won ?T ?M) (lost ?T ?N))',(D1,D2)),*N('(#$extentCardinality (#$TheSetOf ?M (played t1 ?M)) ?N)',(D1,)),*N('(#$extentCardinality (#$TheSetOf ?M (won t1 ?M)) ?N)',(D1,)),*N('(#$extentCardinality (#$TheSetOf ?T (played ?T g1)) ?N)',(D1,)),*N('(#$and (#$isa ?T team) (#$extentCardinality (#$TheSetOf ?M (won ?T ?M)) ?N) (#$greaterThan ?N 1))',(D1,)),*N('(#$thereExists ?M (#$and (won t2 ?M) (lost t1 ?M)))',(D1,)),*N('(#$thereExists ?M (#$and (won t3 ?M) (lost t1 ?M)))',(D1,)),*N('(#$or (won t1 ?M) (drew t1 ?M))',(D1,D2)),*N('(#$and (hs ?M ?H) (as ?M ?A) (#$evaluate ?S (#$PlusFn ?H ?A)) (#$evaluate ?S (#$TimesFn 2 ?H)))',()),*N('(#$and (hs ?M ?H) (as ?N ?H) (#$different ?M ?N))',()),*N('(#$and (margin ?M ?D) (margin ?N ?D) (#$different ?M ?N))',(D1,)))
step('bad',A('(hs g1 4)'),A('(home g1 t3)'),A('(home t1 g1)'),A('(hs g1 "three")'),A('(topped t2 t1)'),A('(topped t1 t1)'),A('(rival t1 g1)'),A('(#$isa t1 match)'),A('(points t1 g1)'),A('(rnd g1 1.5)'),*N('(hs g1 ?H)',()),*N('(home g1 ?T)',()),*N('(topped ?X ?Y)',()))
step('change',U('(hs g7 5)'),A('(hs g7 0)'),*N('(won ?T g7)',(D1,)),*N('(drew ?T g7)',DS),*N('(beat t2 t1)',DS),*N('(above ?X t3)',(D2,D3)),*N('(unbeaten ?T)',DS),*N('(shutout ?M)',(D1,)),*N('(margin g7 ?D)',(D1,)),U('(as g3 4)'),A('(as g3 1)'),*N('(won ?T g3)',(D1,)),*N('(winless ?T)',DS),*N('(above t6 ?Z)',(D2,D3)),U('(rnd g8 3)'),A('(rnd g8 1)'),*N('(earlier ?M g8)',(D1,)),*N('(earlier g8 ?N)',(D1,)),U('(away g1 t2)'),*N('(played ?T g1)'),*N('(rival t1 ?U)',(D1,)),*N('(rematch ?M ?N)',(D1,)),*N('(lost ?T g1)',(D1,)),A('(away g1 t2)'),*N('(rematch ?M ?N)',(D1,)))
step('local',A('(hs g2 3)','m2') if False else A('(#$isa g2 match)','m2'),A('(topped t3 t4)','m2'),A('(rival t1 t4)','m2'),*N('(rival t4 ?U)',(D1,),'m2'),*N('(rival t4 ?U)',(D1,)),*N('(topped ?X ?Y)',(),'m2'),*N('(#$not (topped t4 t3))',(),'m2'),*N('(#$not (topped t4 t3))',()),*N('(won ?T ?M)',(D1,),'m2'),*N('(unbeaten ?T)',DS,'m2'))
step('killed','(cyc-kill *t1*)','(csetq *t1* (cyc-create-new-ephemeral "ClycCuT1"))',*N('(home ?M ?T)',()),*N('(played ?T ?M)',(D1,)),*N('(won ?T ?M)',(D1,)),*N('(beat ?X ?Y)',DS),*N('(rematch ?M ?N)',(D1,)),'(cyc-kill *g3*)','(csetq *g3* (cyc-create-new-ephemeral "ClycCuG3"))',*N('(hs ?M ?H)',()),*N('(won ?T ?M)',(D1,)),*N('(winless ?T)',DS),'(cyc-kill *hs*)','(csetq *hs* (cyc-create-new-ephemeral "clycCuHs"))',*N('(won ?T ?M)',(D1,)),*N('(margin ?M ?D)',(D1,)),*N('(shutout ?M)',(D1,)))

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



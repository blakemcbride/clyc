# tmsN: truth maintenance on a random network. Eight unary and two binary
# predicates on five individuals, ten forward rules drawn from five shapes
# (so that conclusions support each other in circles and facts have several
# supports), then about fifty random changes: a fact or a rule asserted,
# taken away, put back. After each change the number of answers of every
# predicate, of the asserted ones, and the change in the count of assertions.
# With a fifth argument x (tmx tests): three collections in a chain as well,
# rules from and to #$isa, negative conclusions and negated facts, and the
# #$genls links and #$isa facts among the changes.
# With b or xb the rules are backward and every predicate is asked at depths
# 1 and 2 after each change (tmb tests).
#   python3 mktms.py SEED NAME [RULES] [CHANGES] [x|-|b|xb] [UNARY-PREDICATES]
import random,sys,os
D1,D2=[int(x) for x in os.environ.get('TMS_DEPTHS','1,2').split(',')]   # the two depths of a b or xb test
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
seed=int(sys.argv[1]); name=sys.argv[2]
# a test that has the server's answers already is not written over (TMS_FORCE=y to do it): tmc2 was, 2026-12-28
if os.path.exists(os.path.join(os.path.dirname(os.path.abspath(__file__)),'..',name+'-server.out')) and os.environ.get('TMS_FORCE')!='y': sys.exit('mktms.py: %s exists already'%name)
NR=int(sys.argv[3]) if len(sys.argv)>3 else 10
NC=int(sys.argv[4]) if len(sys.argv)>4 else 50
X=len(sys.argv)>5 and sys.argv[5] in ('x','xb')
Y=os.environ.get('TMS_SHAPES')=='y'
B=len(sys.argv)>5 and sys.argv[5] in ('b','xb')   # backward rules, asked at depths 1 and 2
NU=int(sys.argv[6]) if len(sys.argv)>6 else 8   # fewer predicates make a denser network
R=random.Random(seed)
tag='ClycT'+name.capitalize()
inds=['a','b','c','d','g']
un=['p%d'%i for i in range(NU)]
bi=['r0','r1']
cols=['c0','c1','c2'] if X else []
MTS=os.environ.get('TMS_MTS')=='y'   # three mts in a chain (mb sees ma sees m); each fact and rule in one of them, every question in each
mts=['m','ma','mb'] if MTS else ['m']
GM=os.environ.get('TMS_GM')=='y'   # with TMS_MTS: the #$genlMt links between the three mts come and go too
TM=os.environ.get('TMS_TM') in ('y','g','d','e')   # (with e: times with the granularity in mixed sizes, a quarter, and intervals open at one end; questions also at #$Now and #$Always-TimeInterval)
TME=os.environ.get('TMS_TM')=='e'
#   # (with d: times of mixed size, the year 2000, March 2000, the decade, a span from March 2000 to May 2001, a span from the year 1999 to June 2000)
TMD=os.environ.get('TMS_TM')=='d'
#   # (with g: the times of the facts and rules are given with the granularity #$TimePoint, as the KB's own are, which makes a fact hold at the times inside its own; the questions are asked at times with and without it)
TMG=os.environ.get('TMS_TM')=='g'
#   # time: each fact and rule in m itself or in m at a time (the year 2000, the year 2001, the years 2000 to 2003); every question asked in m, at each of those times and in March 2000
def _tmt(t): return '(list #$MtSpace *m* (list #$MtTimeDimFn %s))'%t
TMX=['*m*',_tmt('(list #$YearFn 2000)'),_tmt('(list #$YearFn 2001)'),_tmt('(list #$TimeIntervalInclusiveFn (list #$YearFn 2000) (list #$YearFn 2003))')]
TMASK=TMX+[_tmt('(list #$MonthFn #$March (list #$YearFn 2000))')]
if TMG:
    def _tmg(t): return '(list #$MtSpace *m* (list #$MtTimeWithGranularityDimFn %s #$TimePoint))'%t
    TMX=['*m*',_tmg('(list #$YearFn 2000)'),_tmg('(list #$YearFn 2001)'),_tmg('(list #$TimeIntervalInclusiveFn (list #$YearFn 2000) (list #$YearFn 2003))')]
    TMASK=['*m*',_tmt('(list #$YearFn 2000)'),_tmt('(list #$YearFn 2001)'),_tmg('(list #$YearFn 2001)'),_tmt('(list #$MonthFn #$March (list #$YearFn 2000))'),_tmg('(list #$TimeIntervalInclusiveFn (list #$YearFn 2000) (list #$YearFn 2003))')]
if TMD:
    _y='(list #$YearFn 2000)'; _mar='(list #$MonthFn #$March (list #$YearFn 2000))'; _day='(list #$DayFn 5 (list #$MonthFn #$March (list #$YearFn 2000)))'
    _dec='(list #$DecadeFn 200)'; _s1='(list #$TimeIntervalInclusiveFn (list #$MonthFn #$March (list #$YearFn 2000)) (list #$MonthFn #$May (list #$YearFn 2001)))'
    _s2='(list #$TimeIntervalInclusiveFn (list #$YearFn 1999) (list #$MonthFn #$June (list #$YearFn 2000)))'
    # no fact at a day: the server refuses to assert in a microtheory whose time is a #$DayFn or #$HourFn term (asked 2026-12-29; it asks there without complaint)
    TMX=['*m*',_tmt(_y),_tmt(_mar),_tmt(_dec),_tmt(_s1),_tmt(_s2)]
    TMASK=['*m*',_tmt(_y),_tmt(_mar),_tmt(_day),_tmt('(list #$YearFn 2001)'),_tmt(_dec),_tmt('(list #$MonthFn #$April (list #$YearFn 2000))'),_tmt(_s1)]
if TME:
    def _tmg2(t): return '(list #$MtSpace *m* (list #$MtTimeWithGranularityDimFn %s #$TimePoint))'%t
    _y='(list #$YearFn 2000)'; _mar='(list #$MonthFn #$March (list #$YearFn 2000))'; _dec='(list #$DecadeFn 200)'
    _q='(list #$QuarterFn 1 (list #$YearFn 2000))'; _from='(list #$IntervalStartedByFn (list #$YearFn 2001))'; _to='(list #$IntervalEndedByFn (list #$YearFn 2000))'
    # no fact at a quarter: the server refuses to assert at a #$QuarterFn time (asked 2026-12-29)
    TMX=['*m*',_tmg2(_y),_tmg2(_mar),_tmg2(_dec),_tmt(_dec),_tmt(_from),_tmg2(_to)]
    TMASK=['*m*',_tmt(_y),_tmt(_mar),_tmg2(_mar),_tmt('(list #$YearFn 2005)'),_tmt('#$Now'),_tmt('#$Always-TimeInterval'),_tmg2(_q)]
if TM and MTS:
    # with TMS_MTS as well: the three microtheories of the chain, each plain and at times
    def _tm3(mt,t,g=False): return ('(list #$MtSpace *%s* (list #$MtTimeWithGranularityDimFn %s #$TimePoint))' if g else '(list #$MtSpace *%s* (list #$MtTimeDimFn %s))')%(mt,t)
    _y0='(list #$YearFn 2000)'; _sp='(list #$TimeIntervalInclusiveFn (list #$YearFn 2000) (list #$YearFn 2003))'
    TMX=['*m*','*ma*','*mb*',_tm3('m',_y0,TMG),_tm3('ma',_y0,TMG),_tm3('m',_sp,TMG),_tm3('ma',_sp,TMG),_tm3('mb',_sp,TMG)]
    TMASK=['*m*','*mb*',_tm3('m',_y0),_tm3('ma',_y0),_tm3('mb',_y0),_tm3('mb',_sp),_tm3('mb',_y0,True)]
def mt_of(s):
    if s.startswith('(#$genlMt'): return '#$UniversalVocabularyMt'
    if TM: return TMX[sum(map(ord,s))%len(TMX)]
    return '*%s*'%mts[sum(map(ord,s))%len(mts)]
NUM=os.environ.get('TMS_NUM')=='y'   # numbers as second arguments, rules with #$greaterThan, #$lessThan, #$evaluate and #$different
CZ=os.environ.get('TMS_CZ') in ('y','s')   # rule shapes for the canonicalizer: #$or in the antecedent, #$and in the conclusion, #$equiv, a bare disjunction, #$forAll, nested #$implies, #$thereExists in the antecedent; with s also #$thereExists in the conclusion (skolems)
SK=os.environ.get('TMS_CZ')=='s'
EX=os.environ.get('TMS_EX') in ('y','p')   # rules with #$exceptWhen and #$exceptFor; with p also #$pragmaticRequirement, and conditions that are negated, unknown or a conjunction
EXP=os.environ.get('TMS_EX')=='p'
T3=os.environ.get('TMS_T3')=='y'   # a ternary predicate t0: facts, rules from and to it (a repeated variable, a constant in the middle, a join of two t0 literals), and it is asked open and with its second place given
tri=['t0'] if T3 else []
RV=os.environ.get('TMS_RV')=='y'   # repeated variables: rules from and to (r ?X ?X), a conclusion that repeats a variable, a condition that joins a predicate with itself turned round; (r ?X ?X) and (r ?X a) are asked as well
PV=os.environ.get('TMS_PV')=='y'   # a variable in the predicate place: rules over the predicates that are instances of a collection k or that a binary predicate lk links; (#$isa r k) and (lk r r') among the changes; (?P a ?X) asked too
F2=os.environ.get('TMS_F2') in ('y','u')   # a two-place function h (reifiable with y, unreifiable with u): facts about (h a b), rules with (h ?X ?Y) in the condition, a repeated variable in it, and with forward rules in the conclusion too
F2U=os.environ.get('TMS_F2')=='u'
CM=os.environ.get('TMS_CM')=='y'   # with x or xb: what the conjunction modules take: a collection type ct ((#$isa c1 ct) among the facts), rules and questions with (#$genls ?C c0) (#$genls c2 ?C), with (#$isa ?X ?C) (#$isa ?C ct), and with (#$isa ?Y c) (r a ?Y)
FU=os.environ.get('TMS_FU')=='y'   # functional predicates: r0 strictly functional in argument 2 (#$strictlyFunctionalInArgs), r1 functional in argument 1 (#$functionalInArgs, which the simplification module does not take); rules and questions with two literals of one of them (the simplification module), second values for a functional argument among the facts
ST=os.environ.get('TMS_ST')=='y'   # strings as second arguments ("red", "Red", "blue", "red "): rules with a string in the condition and in the conclusion, a join on a string variable, #$different and #$equals with a string; (r0 ?X "red") asked too
STR=['"red"','"Red"','"blue"','"redx"']
SE=os.environ.get('TMS_SE')=='y'   # sets in rule antecedents: membership in a set given by a condition, the size of such a set (#$extentCardinality) with a comparison and as 0, one such set within another, membership in a written-out set
SN=os.environ.get('TMS_SN')=='y'   # sentence predicates negated, nested and over compound sentences in rule antecedents
QN=os.environ.get('TMS_QN')=='y'   # quantifiers in rules: counted existentials, an existential over a conjunction, a universal, a negated existential in the antecedent (after a literal that binds the variable, and alone), and a conclusion that says something exists
ME=os.environ.get('TMS_ME')=='y'   # sentence predicates in rule antecedents: #$unknownSentence, #$knownSentence, #$assertedSentence, #$trueSentence, #$ist, #$elementOf with #$TheSet
FN=os.environ.get('TMS_FN') in ('y','c')   # a reifiable unary function f: facts about (f a), rules with (f ?X) in the antecedent; with c and b or xb in the conclusion too (slow: both systems take the 20 seconds on many questions)
FNC=os.environ.get('TMS_FN')=='c'
terms=[(x,tag+x.upper()) for x in mts]+[('t',tag+'T')]+([('f',tag+'FFn')] if FN else [])+[(x,tag+x.upper()) for x in inds]+[(p,tag[0].lower()+tag[1:]+p.upper()) for p in un+bi+tri]+[(c,tag+c.upper()) for c in cols]+([('k',tag+'K'),('lk',tag[0].lower()+tag[1:]+'LK')] if PV else [])+([('h',tag+'HFn')] if F2 else [])
if os.environ.get('TMS_CM')=='y': terms+=[('ct',tag+'CT')]
def E(s):
    out=s
    import re
    def rep(mo):
        w=mo.group(0)
        return '*%s*'%w if w in dict(terms) else w
    toks=re.split(r'(\(|\)|\s+)',s)
    res=[]
    for t in toks:
        if t in dict(terms): res.append('*%s*'%t)
        elif t.startswith('?'): res.append("(quote %s)"%t)
        elif t=='(' : res.append('(list ')
        else: res.append(t)
    return ''.join(res)
UV='#$UniversalVocabularyMt'
def C(f,*args): return "(callf (quote %s) (list %s))"%(f,' '.join(args))
body=['(csetq *%s* (cyc-create-new-ephemeral "%s"))'%(v,n) for v,n in terms]
def step(tg,*forms): body.append('(pr (list :%s %s))'%(tg,' '.join(forms)))
SG=os.environ.get('TMS_SG')=='y'   # strengths and negations: about a third of the facts and rules asserted :monotonic (the rest default), negated facts among the changes, (#$not (p ?X)) among the questions
def _mono(s): return SG and sum(map(ord,s))%3==0
def A(s,mt=None):
    if mt is None and _mono(s): return C('cyc-assert',E(s),mt_of(s),"(quote (:strength :monotonic))")
    return C('cyc-assert',E(s),mt or mt_of(s))
MIX=os.environ.get('TMS_MIX')=='y'   # with b or xb: about half the rules forward, the rest backward
def AF(s):
    back=B and not (MIX and sum(map(ord,s))%2==0)
    def one(x):
        props=([] if back else [':direction :forward'])+([':strength :monotonic'] if _mono(x) else [])
        return C('cyc-assert',E(x),mt_of(s),"(quote (%s))"%' '.join(props)) if props else C('cyc-assert',E(x),mt_of(s))
    if s.startswith('(#$except') or s.startswith('(#$pragmaticRequirement'):
        # an exception is accepted only when its rule is there: the rule first, in the same mt and direction
        return one(s[s.index('(#$implies'):-1])+' '+one(s)
    return one(s)
def U(s): return C('cyc-unassert',E(s),mt_of(s))
setup=[A('(#$isa %s #$Microtheory)'%x,UV) for x in mts]+[A('(#$genlMt m #$BaseKB)',UV)]+([A('(#$genlMt ma m)',UV),A('(#$genlMt mb ma)',UV)] if MTS else [])+[A('(#$isa t #$Collection)',UV)]
setup+=[A('(#$isa %s #$UnaryPredicate)'%p,UV) for p in un]+[A('(#$isa %s #$BinaryPredicate)'%p,UV) for p in bi]
setup+=[A('(#$isa %s #$TernaryPredicate)'%p,UV) for p in tri]
if F2: setup+=[A('(#$isa h #$BinaryFunction)',UV)]+([] if F2U else [A('(#$isa h #$ReifiableFunction)',UV)])+[A('(#$arg1Isa h #$Thing)',UV),A('(#$arg2Isa h #$Thing)',UV),A('(#$resultIsa h t)',UV)]
if CM: setup+=[A('(#$isa ct #$Collection)',UV)]
if FU: setup+=[A('(#$strictlyFunctionalInArgs r0 2)',UV),A('(#$functionalInArgs r1 1)',UV)]
if PV: setup+=[A('(#$isa k #$Collection)',UV),A('(#$isa lk #$BinaryPredicate)',UV)]
if FN: setup+=[A('(#$isa f #$UnaryFunction)',UV),A('(#$isa f #$ReifiableFunction)',UV),A('(#$arg1Isa f #$Thing)',UV),A('(#$resultIsa f t)',UV)]
setup+=[A('(#$isa %s t)'%x,UV) for x in inds]+[A('(#$isa %s #$Collection)'%c,UV) for c in cols]
step('setup',*setup)
def rule():
    p=lambda: R.choice(un); r=lambda: R.choice(bi)
    if NUM and R.random()<0.45:
        k=R.randrange(6)
        if k==0: return '(#$implies (#$and (r0 ?X ?N) (#$greaterThan ?N %d)) (%s ?X))'%(R.randrange(2,8),p())
        if k==1: return '(#$implies (#$and (r0 ?X ?N) (#$evaluate ?M (#$PlusFn ?N %d))) (r1 ?X ?M))'%R.randrange(1,4)
        if k==2: return '(#$implies (#$and (r0 ?X ?N) (r1 ?X ?M) (#$different ?N ?M)) (%s ?X))'%p()
        if k==3: return '(#$implies (#$and (%s ?X) (r0 ?X ?N) (#$lessThan ?N %d)) (%s ?X))'%(p(),R.randrange(3,9),p())
        if k==4: return '(#$implies (#$and (r0 ?X ?N) (r0 ?Y ?M) (#$greaterThan ?N ?M)) (r1 ?X ?Y))'
        return '(#$implies (#$and (r1 ?X ?N) (#$evaluate ?M (#$TimesFn ?N 2)) (#$lessThan ?M 12)) (%s ?X))'%p()
    if EXP and R.random()<0.4:
        cond=R.choice(['(%s ?X)'%p(),'(#$not (%s ?X))'%p(),'(#$unknownSentence (%s ?X))'%p(),'(#$and (%s ?X) (%s ?X))'%(p(),p()),'(#$and (%s ?X) (#$not (%s ?X)))'%(p(),p()),'(%s ?X ?Z)'%r(),'(#$different ?X %s)'%R.choice(inds)])
        return '(%s %s (#$implies (%s ?X) (%s ?X)))'%(R.choice(['#$pragmaticRequirement','#$pragmaticRequirement','#$exceptWhen']),cond,p(),p())
    if EX and R.random()<0.4:
        k=R.randrange(3)
        if k==0: return '(#$exceptWhen (%s ?X) (#$implies (%s ?X) (%s ?X)))'%(p(),p(),p())
        if k==1: return '(#$exceptFor %s (#$implies (%s ?X) (%s ?X)))'%(R.choice(inds),p(),p())
        return '(#$exceptWhen (%s ?X ?Y) (#$implies (#$and (%s ?X) (%s ?X ?Y)) (%s ?Y)))'%(r(),p(),r(),p())
    if T3 and R.random()<0.5:
        k=R.randrange(8)
        if k==0: return '(#$implies (t0 ?X ?Y ?Z) (%s ?X ?Z))'%r()
        if k==1: return '(#$implies (#$and (%s ?X ?Y) (%s ?Y ?Z)) (t0 ?X ?Y ?Z))'%(r(),r())
        if k==2: return '(#$implies (#$and (t0 ?X ?Y ?Z) (%s ?Y)) (%s ?Z))'%(p(),p())
        if k==3: return '(#$implies (t0 ?X ?X ?Y) (%s ?X))'%p()
        if k==4: return '(#$implies (t0 ?X %s ?Y) (%s ?Y ?X))'%(R.choice(inds),r())
        if k==5: return '(#$implies (#$and (%s ?X) (%s ?X ?Y)) (t0 ?X ?Y ?X))'%(p(),r())
        if k==6: return '(#$implies (#$and (t0 ?X ?Y ?Z) (t0 ?Z ?Y ?W)) (%s ?X ?W))'%r()
        return '(#$implies (t0 ?X ?Y ?Z) (t0 ?Z ?Y ?X))'
    if RV and R.random()<0.55:
        k=R.randrange(8)
        if k==0: return '(#$implies (%s ?X ?X) (%s ?X))'%(r(),p())
        if k==1: return '(#$implies (%s ?X) (%s ?X ?X))'%(p(),r())
        if k==2: return '(#$implies (#$and (%s ?X ?Y) (%s ?Y ?X)) (%s ?X ?Y))'%(r(),r(),r())
        if k==3: return '(#$implies (#$and (%s ?X) (%s ?Y)) (%s ?X ?Y))'%(p(),p(),r())
        if k==4: return '(#$implies (#$and (%s ?X ?Y) (%s ?X ?X)) (%s ?Y))'%(r(),r(),p())
        if k==5: return '(#$implies (%s ?X %s) (%s ?X ?X))'%(r(),R.choice(inds),r())
        if k==6: return '(#$implies (#$and (%s ?X ?Y) (%s ?Y ?Z)) (%s ?X ?Z))'%(r(),r(),r())
        return '(#$implies (#$and (%s ?X ?Y) (#$equals ?X ?Y)) (%s ?X))'%(r(),p())
    if PV and R.random()<0.5:
        k=R.randrange(6)
        if k==0: return '(#$implies (#$and (#$isa ?P k) (?P ?X ?Y)) (%s ?Y ?X))'%r()
        if k==1: return '(#$implies (#$and (#$isa ?P k) (?P ?X ?Y)) (%s ?X))'%p()
        if k==2: return '(#$implies (#$and (lk ?P ?Q) (?P ?X ?Y)) (?Q ?X ?Y))'
        if k==3: return '(#$implies (#$and (lk ?P ?Q) (?P ?X ?Y)) (?Q ?Y ?X))'
        if k==4: return '(#$implies (#$and (#$isa ?P k) (%s ?X)) (?P ?X ?X))'%p()
        return '(#$implies (#$and (lk ?P ?Q) (?P ?X ?Y) (%s ?X)) (?Q ?X ?Y))'%p()
    if F2 and R.random()<0.5:
        k=R.randrange(5 if B else 7)
        if k==0: return '(#$implies (%s (h ?X ?Y)) (%s ?X ?Y))'%(p(),r())
        if k==1: return '(#$implies (%s (h ?X ?X)) (%s ?X))'%(p(),p())
        if k==2: return '(#$implies (#$and (%s ?X) (%s ?X (h ?X ?Y))) (%s ?Y))'%(p(),r(),p())
        if k==3: return '(#$implies (%s (h ?X ?Y) ?Z) (%s ?Z ?X))'%(r(),r())
        if k==4: return '(#$implies (#$and (%s (h ?X %s)) (%s ?X)) (%s ?X))'%(p(),R.choice(inds),p(),p())
        if k==5: return '(#$implies (%s ?X ?Y) (%s (h ?X ?Y)))'%(r(),p())
        return '(#$implies (#$and (%s ?X) (%s ?Y)) (%s ?X (h ?Y ?X)))'%(p(),p(),r())
    if CM and X and R.random()<0.5:
        k=R.randrange(7)
        if k==0: return '(#$implies (#$and (#$genls ?C c0) (#$genls c2 ?C) (#$isa ?X ?C)) (%s ?X))'%p()
        if k==1: return '(#$implies (#$and (#$isa ?X ?C) (#$isa ?C ct)) (%s ?X))'%p()
        if k==2: return '(#$implies (#$and (%s ?X) (#$isa ?X ?C) (#$isa ?C ct)) (%s ?X))'%(p(),p())
        if k==3: return '(#$implies (#$and (%s ?X) (#$isa ?Y %s) (%s ?X ?Y)) (%s ?Y))'%(p(),R.choice(cols),r(),p())
        if k==4: return '(#$implies (#$and (#$isa ?Y %s) (%s %s ?Y)) (%s ?Y))'%(R.choice(cols),r(),R.choice(inds),p())
        if k==5: return '(#$implies (#$and (%s ?X) (#$isa ?X %s)) (#$isa ?X %s))'%(p(),R.choice(cols),R.choice(cols))
        return '(#$implies (#$and (#$isa ?X ?C) (#$genls ?C %s) (%s ?X)) (%s ?X))'%(R.choice(cols),p(),p())
    if FU and R.random()<0.5:
        k=R.randrange(7)
        if k==0: return '(#$implies (#$and (r0 ?X ?A) (r0 ?X ?B) (%s ?A)) (%s ?B))'%(p(),p())
        if k==1: return '(#$implies (#$and (r1 ?A ?X) (r1 ?B ?X) (%s ?A)) (%s ?B))'%(p(),p())
        if k==2: return '(#$implies (#$and (r0 ?X ?A) (r0 ?X ?B)) (r1 ?A ?B))'
        if k==3: return '(#$implies (#$and (r0 ?X ?A) (r0 ?X %s) (%s ?X)) (%s ?A))'%(R.choice(inds),p(),p())
        if k==4: return '(#$implies (#$and (r0 ?X ?A) (r0 ?Y ?A) (%s ?X)) (%s ?Y))'%(p(),p())
        if k==5: return '(#$implies (#$and (r0 ?X ?A) (r0 ?X ?B) (r1 ?A ?C) (r1 ?B ?C)) (%s ?C))'%p()
        return '(#$implies (#$and (%s ?X) (r0 ?X ?A)) (r0 ?A ?X))'%p()
    if ST and R.random()<0.5:
        k=R.randrange(7)
        if k==0: return '(#$implies (%s ?X %s) (%s ?X))'%(r(),R.choice(STR),p())
        if k==1: return '(#$implies (%s ?X) (%s ?X %s))'%(p(),r(),R.choice(STR))
        if k==2: return '(#$implies (#$and (r0 ?X ?S) (r1 ?Y ?S) (#$different ?X ?Y)) (%s ?X))'%p()
        if k==3: return '(#$implies (#$and (%s ?X ?S) (#$different ?S %s)) (%s ?X))'%(r(),R.choice(STR),p())
        if k==4: return '(#$implies (#$and (r0 ?X ?S) (r0 ?Y ?S)) (r1 ?X ?Y))'
        if k==5: return '(#$implies (#$and (%s ?X ?S) (#$equals ?S %s)) (%s ?X))'%(r(),R.choice(STR),p())
        return '(#$implies (#$and (%s ?X) (r0 ?X ?S)) (r1 ?X ?S))'%p()
    if SE and R.random()<0.5:
        k=R.randrange(7)
        if k==0: return '(#$implies (#$elementOf ?X (#$TheSetOf ?Y (%s ?Y))) (%s ?X))'%(p(),p())
        if k==1: return '(#$implies (#$and (%s ?X) (#$elementOf ?X (#$TheSetOf ?Y (%s ?Y ?X)))) (%s ?X))'%(p(),r(),p())
        if k==2: return '(#$implies (#$and (%s ?X) (#$extentCardinality (#$TheSetOf ?Y (%s ?X ?Y)) ?N) (#$greaterThan ?N 0)) (%s ?X))'%(p(),r(),p())
        if k==3: return '(#$implies (#$and (%s ?X) (#$extentCardinality (#$TheSetOf ?Y (%s ?X ?Y)) 0)) (%s ?X))'%(p(),r(),p())
        if k==4: return '(#$implies (#$and (%s ?X) (#$subsetOf (#$TheSetOf ?Y (%s ?X ?Y)) (#$TheSetOf ?Z (%s ?Z)))) (%s ?X))'%(p(),r(),p(),p())
        if k==5: return '(#$implies (#$and (%s ?X ?Y) (#$elementOf ?Y (#$TheSet %s %s))) (%s ?X))'%(r(),inds[1],inds[3],p())
        return '(#$implies (#$and (%s ?X) (#$extentCardinality (#$TheSetOf ?Y (%s ?Y)) ?N) (#$greaterThan ?N 1)) (%s ?X))'%(p(),p(),p())
    if SN and R.random()<0.5:
        k=R.randrange(8)
        if k==0: return '(#$implies (#$and (%s ?X) (#$not (#$knownSentence (%s ?X)))) (%s ?X))'%(p(),p(),p())
        if k==1: return '(#$implies (#$and (%s ?X) (#$knownSentence (#$not (%s ?X)))) (%s ?X))'%(p(),p(),p())
        if k==2: return '(#$implies (#$and (%s ?X) (#$unknownSentence (#$knownSentence (%s ?X)))) (%s ?X))'%(p(),p(),p())
        if k==3: return '(#$implies (#$and (%s ?X) (#$knownSentence (#$thereExists ?Y (%s ?X ?Y)))) (%s ?X))'%(p(),r(),p())
        if k==4: return '(#$implies (#$and (%s ?X) (#$unknownSentence (#$and (%s ?X) (%s ?X)))) (%s ?X))'%(p(),p(),p(),p())
        if k==5: return '(#$implies (#$and (%s ?X) (#$knownSentence (#$or (%s ?X) (%s ?X)))) (%s ?X))'%(p(),p(),p(),p())
        if k==6: return '(#$implies (#$and (%s ?X ?Y) (#$not (#$trueSentence (%s ?Y)))) (%s ?X))'%(r(),p(),p())
        return '(#$implies (#$and (%s ?X) (#$unknownSentence (#$not (%s ?X)))) (%s ?X))'%(p(),p(),p())
    if QN and R.random()<0.5:
        k=R.randrange(8)
        if k==0: return '(#$implies (#$and (%s ?X) (#$thereExistAtLeast 2 ?Y (%s ?X ?Y))) (%s ?X))'%(p(),r(),p())
        if k==1: return '(#$implies (#$and (%s ?X) (#$thereExistExactly 1 ?Y (%s ?X ?Y))) (%s ?X))'%(p(),r(),p())
        if k==2: return '(#$implies (#$and (%s ?X) (#$thereExistAtMost 1 ?Y (%s ?X ?Y))) (%s ?X))'%(p(),r(),p())
        if k==3: return '(#$implies (#$and (%s ?X) (#$thereExists ?Y (#$and (%s ?X ?Y) (%s ?Y)))) (%s ?X))'%(p(),r(),p(),p())
        if k==4: return '(#$implies (#$and (%s ?X) (#$forAll ?Y (#$implies (%s ?X ?Y) (%s ?Y)))) (%s ?X))'%(p(),r(),p(),p())
        if k==5: return '(#$implies (#$thereExistAtLeast 1 ?Y (%s ?X ?Y)) (%s ?X))'%(r(),p())
        if k==6: return '(#$implies (#$and (%s ?X) (#$not (#$thereExists ?Y (%s ?X ?Y)))) (%s ?X))'%(p(),r(),p())
        return '(#$implies (%s ?X) (#$thereExists ?Y (%s ?X ?Y)))'%(p(),r())
    if ME and R.random()<0.5:
        k=R.randrange(9)
        if k==0: return '(#$implies (#$and (%s ?X) (#$unknownSentence (%s ?X))) (%s ?X))'%(p(),p(),p())
        if k==1: return '(#$implies (#$and (%s ?X) (#$knownSentence (%s ?X))) (%s ?X))'%(p(),p(),p())
        if k==2: return '(#$implies (#$and (%s ?X) (#$assertedSentence (%s ?X))) (%s ?X))'%(p(),p(),p())
        if k==3: return '(#$implies (#$and (%s ?X ?Y) (#$unknownSentence (%s ?Y ?X))) (%s ?X))'%(r(),r(),p())
        if k==4: return '(#$implies (#$and (%s ?X) (#$unknownSentence (#$thereExists ?Y (%s ?X ?Y)))) (%s ?X))'%(p(),r(),p())
        if k==5: return '(#$implies (#$and (%s ?X) (#$trueSentence (%s ?X))) (%s ?X))'%(p(),p(),p())
        if k==6: return '(#$implies (#$and (%s ?X) (#$elementOf ?X (#$TheSet %s %s))) (%s ?X))'%(p(),inds[0],inds[2],p())
        if k==7: return '(#$implies (#$and (%s ?X) (#$ist m (%s ?X))) (%s ?X))'%(p(),p(),p())
        return '(#$implies (#$and (%s ?X ?Y) (#$assertedSentence (%s ?Y))) (%s ?X))'%(r(),p(),p())
    if FN and R.random()<0.4:
        k=R.randrange(5 if (B and FNC) else 3)
        if k==0: return '(#$implies (%s (f ?X)) (%s ?X))'%(p(),p())
        if k==1: return '(#$implies (#$and (%s ?X) (%s ?X (f ?X))) (%s ?X))'%(p(),r(),p())
        if k==2: return '(#$implies (%s ?X (f ?Y)) (%s ?Y ?X))'%(r(),r())
        if k==3: return '(#$implies (%s ?X) (%s (f ?X)))'%(p(),p())
        return '(#$implies (%s ?X ?Y) (%s ?X (f ?Y)))'%(r(),r())
    if CZ and R.random()<0.55:
        k=R.randrange(11 if SK else 9)
        if k==0: return '(#$implies (#$or (%s ?X) (%s ?X)) (%s ?X))'%(p(),p(),p())
        if k==1: return '(#$implies (%s ?X) (#$and (%s ?X) (%s ?X)))'%(p(),p(),p())
        if k==2: return '(#$equiv (%s ?X) (%s ?X))'%tuple(R.sample(un,2))
        if k==3: return '(#$or (#$not (%s ?X)) (%s ?X))'%(p(),p())
        if k==4: return '(#$forAll ?X (#$implies (%s ?X) (%s ?X)))'%(p(),p())
        if k==5: return '(#$implies (%s ?X) (#$implies (%s ?X) (%s ?X)))'%(p(),p(),p())
        if k==6: return '(#$implies (#$thereExists ?Y (%s ?X ?Y)) (%s ?X))'%(r(),p())
        if k==7: return '(#$implies (#$and (%s ?X) (#$thereExists ?Y (#$and (%s ?X ?Y) (%s ?Y)))) (%s ?X))'%(p(),r(),p(),p())
        if k==8: return '(#$implies (#$and (%s ?X ?Y) (#$or (%s ?X) (%s ?Y))) (%s ?Y ?X))'%(r(),p(),p(),r())
        if k==9: return '(#$implies (%s ?X) (#$thereExists ?Y (%s ?X ?Y)))'%(p(),r())
        return '(#$implies (%s ?X) (#$thereExists ?Y (#$and (%s ?X ?Y) (%s ?Y))))'%(p(),r(),p())
    if Y and R.random()<0.5:
        # TMS_SHAPES=y: harder shapes for backward rules
        k=R.randrange(6)
        if k==0: return '(#$implies (#$and (%s ?X ?Y) (%s ?Y ?Z)) (%s ?X ?Z))'%(r(),r(),r())
        if k==1: return '(#$implies (#$and (%s ?X) (%s ?X ?Y) (%s ?Y)) (%s ?X))'%(p(),r(),p(),p())
        if k==2: return '(#$implies (#$and (%s ?X) (#$different ?X %s)) (%s ?X))'%(p(),R.choice(inds),p())
        if k==3: return '(#$implies (#$and (%s ?X) (#$unknownSentence (%s ?X))) (%s ?X))'%(p(),p(),p())
        if k==4: return '(#$implies (#$and (%s ?X) (%s ?Y)) (%s ?X ?Y))'%(p(),p(),r())
        return '(#$implies (#$and (%s ?X ?Y) (%s ?X ?Y)) (%s ?X))'%(r(),r(),p())
    k=R.randrange(9 if X else 5)
    if k==0: return '(#$implies (%s ?X) (%s ?X))'%(p(),p())
    if k==1: return '(#$implies (#$and (%s ?X) (%s ?X)) (%s ?X))'%(p(),p(),p())
    if k==2: return '(#$implies (%s ?X ?Y) (%s %s))'%(r(),p(),R.choice(['?X','?Y']))
    if k==3: return '(#$implies (#$and (%s ?X) (%s ?X ?Y)) (%s ?Y))'%(p(),r(),p())
    if k==4: return '(#$implies (%s ?X ?Y) (%s ?Y ?X))'%(r(),r())
    c=lambda: R.choice(cols)
    if k==5: return '(#$implies (#$isa ?X %s) (%s ?X))'%(c(),p())
    if k==6: return '(#$implies (%s ?X) (#$isa ?X %s))'%(p(),c())
    if k==7: return '(#$implies (#$and (%s ?X) (%s ?X)) (#$not (%s ?X)))'%(p(),p(),p())
    return '(#$implies (#$and (#$isa ?X %s) (%s ?X ?Y)) (%s ?Y))'%(c(),r(),p())
rules=[]
while len(rules)<NR:
    x=rule()
    if x not in rules: rules.append(x)
GP=os.environ.get('TMS_GP')=='y'   # #$genlPreds, #$genlInverse and #$negationPreds links between the predicates among the changes
PP=os.environ.get('TMS_PP')=='y'   # kinds of the binary predicates (symmetric, transitive, asymmetric, irreflexive, reflexive, antisymmetric) among the changes
AT=os.environ.get('TMS_AT')=='y'   # with x or xb: argument types of the predicates and #$disjointWith between the collections among the changes
BC=os.environ.get('TMS_BC')=='y'   # the predicates that steer the search among the changes: #$backchainRequired, #$backchainForbidden, #$backchainForbiddenWhenUnboundInArg, #$completeExtentAsserted, -Enumerable, -Decidable, and with x or xb #$completelyAssertedCollection, #$completelyEnumerableCollection
CB=os.environ.get('TMS_CB')=='y'   # with x or xb: the collection backchaining marks among the changes (#$collectionBackchainEncouraged, -Required and their #$isa and #$genls forms), which let a rule that concludes #$isa be used backward
RM=os.environ.get('TMS_RM')=='y'   # with x or xb: rule macro facts among the changes: #$relationAllInstance, #$relationInstanceAll, #$relationAllExists, #$relationExistsAll on the binary predicates and the collections
EQ=os.environ.get('TMS_EQ')=='y'   # equalities among the changes: #$equals, #$rewriteOf and #$different between the individuals
def fact():
    if SG and R.random()<0.25:
        if R.random()<0.7: return '(#$not (%s %s))'%(R.choice(un),R.choice(inds))
        return '(#$not (%s %s %s))'%(R.choice(bi),R.choice(inds),R.choice(inds))
    if EQ and R.random()<0.18:
        k=R.randrange(5)
        a,b=R.sample(inds,2)
        if k<2: return '(#$equals %s %s)'%(a,b)
        if k<4: return '(#$rewriteOf %s %s)'%(a,b)
        return '(#$different %s %s)'%(a,b)
    if RM and X and R.random()<0.22:
        k=R.randrange(4)
        if k==0: return '(#$relationAllInstance %s %s %s)'%(R.choice(bi),R.choice(cols),R.choice(inds))
        if k==1: return '(#$relationInstanceAll %s %s %s)'%(R.choice(bi),R.choice(inds),R.choice(cols))
        if k==2: return '(#$relationAllExists %s %s %s)'%(R.choice(bi),R.choice(cols),R.choice(cols))
        return '(#$relationExistsAll %s %s %s)'%(R.choice(bi),R.choice(cols),R.choice(cols))
    if CB and X and R.random()<0.25:
        return '(#$%s %s)'%(R.choice(['collectionBackchainEncouraged','collectionBackchainEncouraged','collectionIsaBackchainEncouraged','collectionGenlsBackchainEncouraged','collectionBackchainRequired','collectionIsaBackchainRequired']),R.choice(cols))
    if BC and R.random()<0.2:
        k=R.randrange(8 if X else 6)
        if k==0: return '(#$backchainRequired %s)'%R.choice(un)
        if k==1: return '(#$backchainForbidden %s)'%R.choice(un+bi)
        if k==2: return '(#$completeExtentAsserted %s)'%R.choice(un+bi)
        if k==3: return '(#$completeExtentEnumerable %s)'%R.choice(un+bi)
        if k==4: return '(#$completeExtentDecidable %s)'%R.choice(un)
        if k==5: return '(#$backchainForbiddenWhenUnboundInArg %s 1)'%R.choice(un)
        if k==6: return '(#$completelyAssertedCollection %s)'%R.choice(cols)
        return '(#$completelyEnumerableCollection %s)'%R.choice(cols)
    if GM and MTS and R.random()<0.15: return R.choice(['(#$genlMt ma m)','(#$genlMt mb ma)','(#$genlMt mb m)','(#$genlMt ma mb)'])
    if AT and X and R.random()<0.2:
        k=R.randrange(4)
        if k==0: return '(#$arg1Isa %s %s)'%(R.choice(un),R.choice(cols))
        if k==1: return '(#$arg%dIsa %s %s)'%(R.choice([1,2]),R.choice(bi),R.choice(cols))
        if k==2: return '(#$disjointWith %s %s)'%tuple(R.sample(cols,2))
        return '(#$arg1Genl %s %s)'%(R.choice(un),R.choice(cols))
    if PP and R.random()<0.2:
        # r0 gets the kinds that add answers, r1 the kinds that refuse facts, so that no predicate has kinds that contradict each other
        if R.random()<0.5: return '(#$isa r0 %s)'%R.choice(['#$SymmetricBinaryPredicate','#$TransitiveBinaryPredicate'])   # not reflexive: both systems give its pairs only where the join order binds an argument first
        return '(#$isa r1 %s)'%R.choice(['#$AsymmetricBinaryPredicate','#$IrreflexiveBinaryPredicate','#$AntiSymmetricBinaryPredicate'])
    if GP and R.random()<0.2:
        k=R.randrange(5)
        if k<2:
            a,b=R.sample(un,2); return '(#$genlPreds %s %s)'%(a,b)
        if k==2: return '(#$genlPreds %s %s)'%tuple(R.sample(bi,2))
        if k==3: return '(#$genlInverse %s %s)'%(R.choice(bi),R.choice(bi))
        a,b=R.sample(un,2); return '(#$negationPreds %s %s)'%(a,b)
    if X:
        k=R.random()
        if CM and k<0.08: return '(#$isa %s ct)'%R.choice(cols)
        if k<0.15: return '(#$isa %s %s)'%(R.choice(inds),R.choice(cols))
        if k<0.27: return R.choice(['(#$genls c1 c0)','(#$genls c2 c1)','(#$genls c2 c0)'])
        if k<0.40: return '(#$not (%s %s))'%(R.choice(un),R.choice(inds))
    if F2 and R.random()<0.35:
        hh=lambda: '(h %s %s)'%(R.choice(inds),R.choice(inds))
        k=R.randrange(4)
        if k==0: return '(%s %s)'%(R.choice(un),hh())
        if k==1: return '(%s %s %s)'%(R.choice(bi),R.choice(inds),hh())
        if k==2: return '(%s %s %s)'%(R.choice(bi),hh(),R.choice(inds))
        return '(%s (h %s %s))'%(R.choice(un),R.choice(inds),R.choice(inds))
    if ST and R.random()<0.4: return '(%s %s %s)'%(R.choice(bi),R.choice(inds),R.choice(STR))
    if PV and R.random()<0.25: return R.choice(['(#$isa r0 k)','(#$isa r1 k)','(lk r0 r1)','(lk r1 r0)'])
    if T3 and R.random()<0.3: return '(t0 %s %s %s)'%(R.choice(inds),R.choice(inds),R.choice(inds))
    ind=(lambda: ('(f %s)'%R.choice(inds) if R.random()<0.3 else R.choice(inds))) if FN else (lambda: R.choice(inds))
    if R.random()<(0.5 if NUM else 0.7): return '(%s %s)'%(R.choice(un),ind())
    if NUM and R.random()<0.75: return '(%s %s %d)'%(R.choice(bi),R.choice(inds),R.randrange(1,10))
    return '(%s %s %s)'%(R.choice(bi),ind(),ind())
PROOFS=os.environ.get('TMS_PROOFS')   # with b or xb: the questions of the second set are asked with this instead of a second depth: p = one answer for each proof, m = at most two answers, n = no new terms and no indeterminate results
XP={'p':' :result-uniqueness :proof','m':' :max-number 2','n':' :allow-indeterminate-results? nil :new-terms-allowed? nil','a':' :allow-abnormality-checking? nil','h':' :answer-language :hl :return :bindings-and-supports'}
def N1(q,d,mt,extra=''): return "(clet ((r (callf (quote new-cyc-query) (list %s %s (quote (:max-transformation-depth %d :max-time 20%s)))))) (fif (listp r) (length r) r))"%(E(q),mt if mt[0] in '(*' else '*%s*'%mt,d,extra)
def N(q,d=0,extra=''): return ' '.join(N1(q,d,mt,extra) for mt in (TMASK if TM else mts))
QC=os.environ.get('TMS_Q')=='y'   # with b or xb: twelve compound questions, drawn once, in place of the single literals
def compound():
    p=lambda: R.choice(un); r=lambda: R.choice(bi)
    k=R.randrange(12)
    if k==0: return '(#$and (%s ?X) (%s ?X))'%(p(),p())
    if k==1: return '(#$and (%s ?X) (%s ?X ?Y))'%(p(),r())
    if k==2: return '(#$and (%s ?X ?Y) (%s ?Y ?Z))'%(r(),r())
    if k==3: return '(#$and (%s ?X) (#$not (%s ?X)))'%(p(),p())
    if k==4: return '(#$and (%s ?X) (#$unknownSentence (%s ?X)))'%(p(),p())
    if k==5: return '(#$or (%s ?X) (%s ?X))'%(p(),p())
    if k==6: return '(#$and (%s ?X) (#$thereExists ?Y (%s ?X ?Y)))'%(p(),r())
    if k==7: return '(#$and (%s ?X ?Y) (#$different ?X ?Y))'%r()
    if k==8: return '(#$and (%s ?X) (%s ?X ?Y) (%s ?Y))'%(p(),r(),p())
    if k==9 and NUM: return '(#$and (r0 ?X ?N) (#$evaluate ?M (#$TimesFn ?N ?N)) (#$greaterThan ?M %d))'%R.randrange(5,40)
    if k==7 and NUM: return '(#$and (%s ?X ?N) (%s ?Y ?N) (#$different ?X ?Y))'%(r(),r())
    if k==9: return '(#$thereExists ?Y (#$and (%s ?X ?Y) (%s ?Y)))'%(r(),p())
    if k==10: return '(#$and (%s ?X) (#$or (%s ?X) (%s ?X ?Y)))'%(p(),p(),r())
    return '(#$and (%s ?X ?Y) (%s ?Y ?X))'%(r(),r())
cq=[]
if QC:
    while len(cq)<12:
        x=compound()
        if x not in cq: cq.append(x)
def snap():
    if QC and PROOFS: return [N(q,D1) for q in cq]+[N(q,D1,XP[PROOFS]) for q in cq]
    if QC: return [N(q,D1) for q in cq]+[N(q,D2) for q in cq]
    qs=['(%s ?X)'%p for p in un]+['(%s ?X ?Y)'%p for p in bi]
    if RV: qs+=['(r0 ?X ?X)','(r1 ?X ?X)','(r0 ?X %s)'%inds[0],'(r1 %s ?X)'%inds[1]]
    if F2: qs+=['(%s (h ?X ?Y))'%un[0],'(%s (h ?X ?X))'%un[1],'(r0 ?X (h %s ?Y))'%inds[0],'(#$isa (h ?X ?Y) t)']
    if CM and X: qs+=['(#$and (#$genls ?C c0) (#$genls c2 ?C))','(#$and (#$isa %s ?C) (#$isa ?C ct))'%inds[0],'(#$and (#$isa ?X ?C) (#$isa ?C ct))','(#$and (#$isa ?Y c0) (r0 %s ?Y))'%inds[0],'(#$and (#$isa ?Y c1) (r1 ?X ?Y) (%s ?X))'%un[0],'(#$and (#$genls ?C c0) (#$isa ?X ?C))']
    if FU: qs+=['(#$and (r0 ?X ?A) (r0 ?X ?B))','(#$and (r1 ?A ?X) (r1 ?B ?X))','(#$and (r0 ?X ?A) (r0 ?X ?B) (%s ?A))'%un[0],'(#$and (r0 ?X ?A) (r0 ?X %s))'%inds[0],'(#$and (r0 ?X ?A) (r0 ?Y ?A))']
    if ST: qs+=['(r0 ?X "red")','(r1 ?X "Red")','(r0 %s ?S)'%inds[0]]
    if PV: qs+=['(?P %s ?X)'%inds[0],'(#$isa ?P k)','(lk ?P ?Q)']
    if T3: qs+=['(t0 ?X ?Y ?Z)','(t0 ?X %s ?Y)'%inds[1],'(t0 ?X ?X ?Y)']
    if X: qs+=['(#$isa ?X %s)'%c for c in cols]+['(#$not (%s ?X))'%p for p in un]
    elif SG: qs+=['(#$not (%s ?X))'%p for p in un]
    if B and PROOFS: return [N(q,D1) for q in qs]+[N(q,D1,XP[PROOFS]) for q in qs]
    if B: return [N(q,D1) for q in qs]+[N(q,D2) for q in qs]
    return [N(q) for q in qs]+[N('(#$assertedSentence (%s ?X))'%p) for p in un]+["(- (assertion-count) *n0*)"]
body.append("(csetq *n0* (assertion-count))")
facts_in=(['(#$genlMt ma m)','(#$genlMt mb ma)'] if (GM and MTS) else []); rules_in=[]; states=[]   # states: what is asserted after each change (TMS_STATE=FILE writes it, for checking answers by hand)
# start: half the rules, six facts
first=[]
for x in rules[:NR//2]: first.append(AF(x)); rules_in.append(x)
for i in range(6 if NU==8 else 16):
    f=fact(); first.append(A(f))
    if f not in facts_in: facts_in.append(f)
if name.endswith('split'):
    for i,op in enumerate(first): step('s%02d'%i,op,*snap())   # to find the change that differs
else:
    step('start',*first,*snap())
KILL=os.environ.get('TMS_KILL')=='y'   # among the changes: an individual killed and made again under the same name (its facts go with it)
import re as _re
for i in range(NC):
    k=R.random()
    if KILL and R.random()<0.12:
        x=R.choice(inds); nm=dict(terms)[x]
        op=C('cyc-kill','*%s*'%x)+' (constant-p (csetq *%s* (cyc-create-new-ephemeral "%s")))'%(x,nm)+' '+A('(#$isa %s t)'%x,UV)
        facts_in=[f for f in facts_in if not _re.search(r'[ (]%s[ )]'%x,f)]
    elif k<0.30 or not facts_in:
        f=fact(); op=A(f)
        if f not in facts_in: facts_in.append(f)
    elif k<0.60:
        f=R.choice(facts_in); facts_in.remove(f); op=U(f)
    elif k<0.68:
        f=fact(); op=U(f)          # a fact that may never have been asserted, or is only derived
        if f in facts_in: facts_in.remove(f)
    elif k<0.84:
        out=[x for x in rules if x not in rules_in]
        if out: x=R.choice(out); rules_in.append(x); op=AF(x)
        else: x=R.choice(rules_in); rules_in.remove(x); op=U(x)
    else:
        if rules_in: x=R.choice(rules_in); rules_in.remove(x); op=U(x)
        else: x=R.choice(rules); rules_in.append(x); op=AF(x)
    step('c%02d'%i,op,*snap())
    states.append(('c%02d'%i,list(rules_in),list(facts_in)))
step('end',*[U(x) for x in list(rules_in)],*snap(),*[U(f) for f in list(facts_in)],*snap())
step('kill',*[C('cyc-kill','*%s*'%v) for v,_ in reversed(terms)])
open(T+name+'-steps.txt','w').write('\n'.join(body)+'\n')
vars_=[v for v,_ in terms]+['n0']
hdr=['(in-package :clyc)',';; The same steps as %s-server.subl, both made from %s-steps.txt. Compare the (:TAG ...) lines.'%(name,name),
'(setf *inference-debug?* nil *print-circle* nil *print-pretty* nil)',
"(defmacro pr (form) `(handler-case (print ,form) (error (e) (print (list :error ',(second form) (remove #\\Newline (princ-to-string e)))))))",
' '.join('(defvar *%s* nil)'%v for v in vars_),
"(defun callf (f args) (if (fboundp f) (multiple-value-bind (v e) (ignore-errors (apply f args)) (if (and (null v) (typep e 'condition)) :error (if (or (constant-p v) (assertion-p v) (nart-p v)) :object v))) :undefined))"]
open(T+name+'-clyc.lisp','w').write('\n'.join(hdr+body)+'\n')
sub=["(csetq *n0* 0)","(define callf (f args) (clet ((msg nil) (v nil)) (pif (fboundp f) (progn (catch-error-message (msg) (csetq v (apply f args))) (ret (fif msg :error (fif (cor (constant-p v) (assertion-p v) (nart-p v)) :object v)))) (ret :undefined))))"]
def srv(l): return l.replace('(pr ','(print ',1) if l.startswith('(pr ') else l
open(T+name+'-server.subl','w').write('\n'.join(sub+[srv(l) for l in body])+'\n(halt-cyc-image)\n')
if os.environ.get('TMS_STATE'):
    import json; json.dump({'states':states,'questions':cq,'mts':mts},open(os.environ['TMS_STATE'],'w'))
print(name,len(rules),NC)
for x in rules: print('  ',x)
for x in cq: print('   Q',x)

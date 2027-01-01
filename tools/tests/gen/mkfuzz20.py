# mkfuzz20.py SEED [NAME]: as mkfuzz19.py, through the API port, where an
# assertion made with KE-ASSERT-NOW is stamped with the cyclist and the day
# and more names are known than at the server's prompt.
# Writes NAME-forms.txt for apiport-test.sh (NAME defaults to yzSEED): new
# constants are made with KE-CREATE-NOW, facts and two rules asserted with
# KE-ASSERT-NOW, then 200 calls with random arguments, and the constants are
# killed at the end. [Clyc] 2027-01-01.
import sys,random
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
seed=int(sys.argv[1]); name=sys.argv[2] if len(sys.argv)>2 else 'yz%d'%seed
rnd=random.Random(seed); tag='Yz%d'%seed
def c(n): return '#$Clyc%s%s'%(tag,n)
def p(n): return '#$clyc%s%s'%(tag,n)
MTS=[c('M'),c('M2'),c('M3')]; CS=[c('Ca'),c('Cb'),c('Cc'),c('Cd')]; inds=[c('X%d'%k) for k in range(1,6)]
U=[p('U1'),p('U2')]; B=[p('B1'),p('B2')]; F=c('Fn')
UV='#$UniversalVocabularyMt'
forms=['(ke-create-now "%s")'%t[2:] for t in MTS+CS+inds+U+B+[F]]
def A(s,mt,extra=''): forms.append("(ke-assert-now '%s %s%s)"%(s,mt,extra))
for m in MTS: A('(#$isa %s #$Microtheory)'%m,UV)
A('(#$genlMt %s #$BaseKB)'%MTS[0],UV); A('(#$genlMt %s %s)'%(MTS[1],MTS[0]),UV); A('(#$genlMt %s #$BaseKB)'%MTS[2],UV)
for k in CS: A('(#$isa %s #$Collection)'%k,UV)
for i,k in enumerate(CS):
    up=rnd.choice(CS[:i]) if i and rnd.random()<0.6 else '#$Individual'
    A('(#$genls %s %s)'%(k,up),UV)
for x in inds: A('(#$isa %s %s)'%(x,rnd.choice(CS)),UV)
for u in U: A('(#$isa %s #$UnaryPredicate)'%u,UV); A('(#$arg1Isa %s %s)'%(u,rnd.choice(CS+['#$Thing'])),UV)
for b in B: A('(#$isa %s #$BinaryPredicate)'%b,UV); A('(#$arg1Isa %s %s)'%(b,rnd.choice(CS+['#$Thing'])),UV); A('(#$arg2Isa %s %s)'%(b,rnd.choice(CS+['#$Thing'])),UV)
if rnd.random()<0.5: A('(#$genlPreds %s %s)'%(B[1],B[0]),UV)
A('(#$isa %s #$UnaryFunction)'%F,UV); A('(#$isa %s #$ReifiableFunction)'%F,UV); A('(#$arg1Isa %s #$Thing)'%F,UV); A('(#$resultIsa %s %s)'%(F,rnd.choice(CS)),UV)
def x(): return rnd.choice(inds)
def mt(): return rnd.choice(MTS)
def fact():
    r=rnd.random()
    if r<0.3: return '(%s %s)'%(rnd.choice(U),x())
    if r<0.9: return '(%s %s %s)'%(rnd.choice(B),x(),x())
    return '(%s %s (%s %s))'%(rnd.choice(B),x(),F,x())
RULES=[('(#$implies (%s ?X) (%s ?X))'%(U[0],U[1]),MTS[0],' :default :forward'),('(#$implies (#$and (%s ?X ?Y) (%s ?X)) (%s ?Y ?X))'%(B[0],U[1],B[1]),MTS[0],'')]
for r,m,e in RULES: A(r,m,e)
facts=[]
while len(facts)<14:
    f=(fact(),mt())
    if f not in facts: facts.append(f); A(f[0],f[1],rnd.choice(['','',' :monotonic',' :default :forward']))
def q(s): return "'"+s if s.startswith('(') else s
def anyterm():
    r=rnd.random()
    if r<0.3: return x()
    if r<0.45: return rnd.choice(CS)
    if r<0.6: return rnd.choice(U+B)
    if r<0.7: return rnd.choice(MTS)
    if r<0.78: return F
    if r<0.88: return "'(%s %s)"%(F,x())
    return rnd.choice(['5','"abc"',':kw',"'?X",'nil','#$Thing','#$isa','#$BaseKB','3.5',"'(#$MtSpace #$BaseKB (#$MtTimeDimFn #$Now))"])
def sent():
    r=rnd.random()
    if r<0.45: return q(rnd.choice(facts)[0])
    if r<0.7: return q(fact())
    if r<0.8: return q(RULES[rnd.randrange(2)][0])
    if r<0.9: return q('(%s %s)'%(rnd.choice(B),x()))
    return q('(%s %s 5)'%(rnd.choice(B),rnd.choice(CS)))
def asrt():
    f=rnd.choice(facts) if rnd.random()<0.85 else (fact(),mt())
    if rnd.random()<0.12:
        r=RULES[rnd.randrange(2)]; return "(find-assertion-cycl '%s %s)"%(r[0],r[1])
    return "(find-gaf '%s %s)"%(f[0],f[1]) if rnd.random()<0.5 else "(find-assertion-cycl '%s %s)"%(f[0],f[1])
KIND=['fort-p','constant-p','nart-p','collection?','predicate?','function?','relation?','mt?','microtheory-p','hlmt-p','isa-collection?','isa-predicate?','isa-mt?','binary-predicate?','reifiable-function?','symmetric-predicate?','transitive-predicate?','individual?','el-var?','cycl-term-p','cycl-sentence-p','el-formula-p','indexed-term-p','valid-constant?','reified-term-p','closed-naut?','possibly-naut-p','first-order-collection?','quantifier?','logical-connective?','sentence?','atomic-sentence?','ground?','naut-p','cycl-denotational-term-p','cycl-represented-term-p','kb-predicate?','kb-function?','kb-collection?','hl-term-p','functor?','unary-predicate?','reflexive-predicate?','irreflexive-predicate?','asymmetric-predicate?','sbhl-predicate-p','evaluatable-predicate?','evaluatable-function?','skolem-function?','variable-arity-relation?','fixed-arity-relation?','commutative-relation?','scoping-relation?','cyc-var?','kb-variable?','string-p','function-symbol-p','nat?','open-nat?','closed-nat?','el-relation-expression?','collection-p','predicate-p','isa-function?','isa-relation?']
REL=['arity','arg1-isa','arg2-isa','result-isa','argn-isa','min-arity','max-arity','arity-min','arity-max','arg1-genl','arg2-genl','result-genl','argn-quoted-isa','argn-genl','arg1-quoted-isa','arg2-quoted-isa','result-quoted-isa','arg-isa-applicable?','arity-robust']
AS1=['assertion-mt','assertion-direction','assertion-strength','assertion-truth','assertion-formula','assertion-el-formula','assertion-ist-formula','assertion-cnf','assertion-variable-names','assertion-has-dependents-p','asserted-assertion?','deduced-assertion?','forward-assertion?','backward-assertion?','gaf-assertion?','rule-assertion?','assertion-p','valid-assertion?','assertion-el-ist-formula','code-assertion?','assertion-type','assertion-has-meta-assertions?','assertion-tv','assertion-hl-formula','gaf-formula','gaf-predicate','gaf-arg1','gaf-arg2','gaf-args','assertion-dependent-count','asserted-by','asserted-when','assertion-arguments','only-argument-of-assertion-p','assertion-dnf','assertion-hl-cnf','assertion-gaf-hl-formula','assertion-free-variables','assertion-id','gaf-arg3','forward-rule?','backward-rule?','assertion-el-mt','assertion-hl-mt','gaf-el-formula','gaf-hl-formula','assertion-ground?','lifting-assertion?','assertion-still-there?','assertion-has-argument?','assertion-dependents','assertion-fi-formula']
MT1=['genl-mts','min-genl-mts','spec-mts','max-spec-mts','all-spec-mts','all-genl-mts','all-base-mts','mt-root?','mt?','hlmt-monad-mt','hlmt-temporal-mt','mt-in-some-genl-mt-cycle?','core-microtheory-p','broad-mt?']
MT2=['genl-mt?','spec-mt?','mts-accessible?','base-mt?','any-genl-mt?','hlmt-equal','hlmt-equal?','max-floor-mts','min-mts','max-mts']
WF=['el-wff?','el-wff-assertible?','cyc-assertion-wff?','hl-wff-syntax?','el-wff-syntax?','wff?','el-sentence-p','el-formula-ok?','semantically-wf-sentence?','syntactically-wf-sentence?','well-formed-el-sentence?','el-strictly-wff?','el-query-ok?','el-sentence-assertible?','wff-el-sentence?','query-ok?','wf-wrt-arity?']
# names that are no API functions on the server (asked in three seeds), left out
NOAPI=set('''assertion-id gaf-args kb-variable? all-base-mts all-genl-mts arg-isa-applicable? arg1-genl arg1-quoted-isa arg2-genl arg2-quoted-isa arity-max arity-min arity-robust assertion-dependent-count assertion-dependents assertion-dnf assertion-el-mt assertion-free-variables assertion-gaf-hl-formula assertion-ground? assertion-has-argument? assertion-hl-cnf assertion-hl-mt assertion-still-there? assertion-tv assertion-type atomic-sentence? backward-rule? base-mt? broad-mt? closed-nat? closed-naut? collection? core-microtheory-p cyc-assertion-wff? cyc-var? cycl-represented-term-p el-formula-p el-sentence-p el-strictly-wff? evaluatable-function? first-order-collection? fixed-arity-relation? forward-rule? function-symbol-p function? functor? gaf-assertion? gaf-el-formula gaf-hl-formula genl-mts hl-wff-syntax? hlmt-equal? hlmt-p isa-collection? isa-function? isa-mt? isa-predicate? isa-relation? kb-function? kb-predicate? logical-connective? max-arity max-floor-mts max-mts max-spec-mts microtheory-p min-arity min-mts mt-in-some-genl-mt-cycle? mt-root? mt? mts-accessible? nat? only-argument-of-assertion-p open-nat? possibly-naut-p predicate? query-ok? reifiable-function? reified-term-p rule-assertion? sbhl-predicate-p semantically-wf-sentence? sentence? spec-mt? spec-mts string-p syntactically-wf-sentence? unary-predicate? variable-arity-relation? well-formed-el-sentence? wf-wrt-arity? wff-el-sentence?'''.split())
KIND=[n for n in KIND if n not in NOAPI]; REL=[n for n in REL if n not in NOAPI]; AS1=[n for n in AS1 if n not in NOAPI]
MT1=[n for n in MT1 if n not in NOAPI]; MT2=[n for n in MT2 if n not in NOAPI]; WF=[n for n in WF if n not in NOAPI]
def call():
    r=rnd.random()
    if r<0.3: return '(%s %s)'%(rnd.choice(KIND),anyterm())
    if r<0.44:
        f_=rnd.choice(REL); t=rnd.choice(U+B+[F]) if rnd.random()<0.85 else anyterm()
        if f_ in ('argn-isa','argn-quoted-isa','argn-genl','arg-isa-applicable?'): return '(%s %s %s)'%(f_,t,rnd.choice(['1','2','3']))
        return '(%s %s)'%(f_,t)
    if r<0.74: return '(%s %s)'%(rnd.choice(AS1),asrt())
    if r<0.84:
        if rnd.random()<0.5: return '(%s %s)'%(rnd.choice(MT1),rnd.choice(MTS))
        f_=rnd.choice(MT2); a_,b_=rnd.choice(MTS+['#$BaseKB']),rnd.choice(MTS+['#$BaseKB',UV])
        if f_ in ('any-genl-mt?',): return '(%s %s (list %s %s))'%(f_,a_,b_,rnd.choice(MTS))
        if f_ in ('max-floor-mts','min-mts','max-mts'): return '(%s (list %s %s %s))'%(f_,a_,b_,rnd.choice(MTS))
        return '(%s %s %s)'%(f_,a_,b_)
    f_=rnd.choice(WF)
    return '(%s %s %s)'%(f_,sent(),mt()) if rnd.random()<0.8 else '(%s %s)'%(f_,sent())
for _ in range(200): forms.append(call())
for t in MTS+CS+inds+U+B+[F]: forms.append('(ke-kill-now %s)'%t)
open(T+name+'-forms.txt','w').write('\n'.join(forms)+'\n')
print(len(forms))

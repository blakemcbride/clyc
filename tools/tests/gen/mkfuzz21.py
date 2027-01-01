# mkfuzz21.py SEED [NAME]: the formula functions of the API on random CycL:
# taking a formula apart (operator, arguments, arity, literals), the kinds of
# sentence (conjunction, negation, rule, quantified, ground, closed), free
# variables, the makers of formulas, replacing and finding inside one.
# No constant is made: the formulas are drawn over a few terms of the KB, so a
# seed is 400 calls for apiport-test.sh (NAME-forms.txt, NAME defaults to
# azSEED). Names that are no API functions on the server (asked in three
# seeds) are left out. [Clyc] 2027-01-01.
import sys,random
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
seed=int(sys.argv[1]); name=sys.argv[2] if len(sys.argv)>2 else 'az%d'%seed
rnd=random.Random(seed)
CONST=['#$Dog','#$Cat','#$Animal','#$Thing','#$Collection','#$BaseKB','#$PlanetMars','#$Individual']
PRED1=['#$isa','#$genls','#$likesAsFriend','#$different','#$equals','#$disjointWith']
VARS=['?X','?Y','?Z','?DOG']
def term(d=0):
    r=rnd.random()
    if r<0.4: return rnd.choice(CONST)
    if r<0.62: return rnd.choice(VARS)
    if r<0.7: return rnd.choice(['5','-2','3.5','"abc"','""'])
    if r<0.9 and d<2: return '(%s %s)'%(rnd.choice(['#$JuvenileFn','#$FruitFn','#$GroupFn']),term(d+1))
    if d<2: return '(#$PlusFn %s %s)'%(rnd.choice(['1','?X','2']),term(d+1))
    return rnd.choice(CONST)
def lit():
    rnd.random()   # (no literal of the wrong arity: CYCL-GAF-P of one never answers on the server)
    return '(%s %s %s)'%(rnd.choice(PRED1),term(),term())
def sent(d=0):
    r=rnd.random()
    if r<0.45 or d>2: return lit()
    if r<0.57: return '(#$not %s)'%sent(d+1)
    if r<0.72: return '(#$and %s)'%' '.join(sent(d+1) for _ in range(rnd.choice([1,2,2,3])))
    if r<0.82: return '(#$or %s)'%' '.join(sent(d+1) for _ in range(rnd.choice([2,2,3])))
    if r<0.92: return '(#$implies %s %s)'%(sent(d+1),sent(d+1))
    return '(%s %s %s)'%(rnd.choice(['#$forAll','#$thereExists']),rnd.choice(VARS),sent(d+1))
def q(s): return "'"+s if s[0] in '(?' else s
def obj():
    r=rnd.random()
    if r<0.55: return q(sent())
    if r<0.75: return q(lit())
    if r<0.9: return q(term())
    return rnd.choice(['nil','5','"abc"',':kw',"'(1 2 3)","'(#$Dog #$Cat)"])
ONE=['formula-arity','formula-length','formula-operator','formula-args','formula-terms','formula-arg0','formula-arg1','formula-arg2','formula-arg3',
 'sentence-arg0','sentence-arg1','sentence-arg2','sentence-args','sentence-arity','literal-arity','literal-args','literal-predicate','literal-arg0','literal-arg1','literal-arg2','literal-atomic-sentence','literal-sense',
 'atomic-sentence-predicate','atomic-sentence-args','atomic-sentence-arg1','atomic-sentence-arg2','atomic-sentence-arity',
 'el-formula-p','el-sentence-p','el-conjunction-p','el-disjunction-p','el-negation-p','el-implication-p','el-universal-p','el-existential-p','el-atomic-sentence?','el-binary-formula-p','el-unary-formula-p','el-ternary-formula-p','el-literal-p','el-negative-sentence?','el-positive-sentence?','el-logical-operator-formula-p','el-bounded-existential-p','el-general-implication-p','el-exception-p','el-empty-list-p','el-non-empty-list-p','el-set-p','el-list-p',
 'cycl-formula-p','cycl-sentence-p','cycl-atomic-sentence-p','cycl-literal-p','cycl-closed-sentence-p','cycl-open-sentence-p','cycl-closed-formula-p','cycl-open-formula-p','cycl-generalized-tensed-literal-p','cycl-nat-p','cycl-closed-nat-p','cycl-open-nat-p','cycl-variable-p','cycl-ground-sentence-p','cycl-negated-atomic-sentence-p','cycl-quantified-sentence-p','cycl-rule-sentence-p','cycl-true-sentence-p','cycl-closed-denotational-term-p','cycl-open-denotational-term-p','cycl-closed-expression-p','cycl-open-expression-p','cycl-expression-p','cycl-atomic-term-p','cycl-constant-p','cycl-fort-p','cycl-subl-symbol-p','cycl-subl-escape-p','cycl-unbound-relation-formula-p','cycl-non-atomic-term-p','cycl-reifiable-non-atomic-term-p','cycl-ist-sentence-p','cycl-gaf-p','cycl-query-p','cycl-assertion-p','cycl-el-variable-p','cycl-hl-variable-p','cycl-reified-denotational-term-p','cycl-represented-atomic-term-p','cycl-represented-term-p','cycl-closed-atomic-sentence-p','cycl-closed-atomic-term-p','cycl-closed-non-atomic-term-p','cycl-open-non-atomic-term-p','cycl-string-p','cycl-real-number-p','cycl-integer-p','cycl-non-negative-integer-p','cycl-positive-integer-p',
 'ground?','closed?','fully-bound-p','free-variables','sentence-free-variables','formula-free-variables','all-free-variables','expression-free-variables','referenced-variables','el-var?','el-variable-p','variables-in','literal-free-variables','term-free-variables','closed-naut?','open-naut?','possibly-naut-p','possibly-sentence-p','possibly-atomic-sentence-p','possibly-fo-naut-p',
 'negate','make-negation','nat-functor','nat-args','nat-arg1','nat-arg2','nat-arity','naut-functor','naut-args','function-terms','formula-forts','formula-constants','expression-forts','expression-constants','all-constants-in','constants-in','forts-in','tree-forts','formula-symbols','formula-keywords',
 'el-wff-syntax?','el-formula-ok?','cyc-simplify','simplify-cycl-sentence','simplify-cycl-sentence-syntax','el-negate','canonicalize-term','cycl-to-el','el-to-hl','hl-to-el','el-version','quantified-sub-sentence','quantified-var','sentence-quantifier','el-implication-antecedent','el-implication-consequent','el-negation-sentence','antecedent','consequent','disjuncts','conjuncts','el-conjuncts','el-disjuncts','formula-non-var-symbols','strip-sense','unmake-binary-formula','unmake-unary-formula','unmake-ternary-formula','formula-to-string','el-uniquify?','contains-subformula-p','sentence?','wff?','tou-lit?','isa-lit?','genls-lit?','mt-designating-literal?','ist-sentence-p','true-sentence?','equals-el?','cyc-var?','variable-p','sequence-var','sequence-term','formula-with-sequence-term?','ignore-sequence-vars','el-meets-pragmatic-requirement-p','pragmatic-requirement-sentence-p','sentence-free-sequence-variables','explicitly-scoped-variables','scoped-vars','expression-nesting-depth','formula-depth','term-depth']
TWO=[('formula-arg',lambda: '%s %s'%(obj(),rnd.choice(['0','1','2','3','4']))),
 ('replace-formula-arg',lambda: '%s %s %s'%(rnd.choice(['0','1','2','3']),q(term()),obj())),
 ('make-binary-formula',lambda: '%s %s %s'%(rnd.choice(PRED1),q(term()),q(term()))),
 ('make-unary-formula',lambda: '%s %s'%(rnd.choice(PRED1+['#$not']),q(term()))),
 ('make-ternary-formula',lambda: '%s %s %s %s'%(rnd.choice(PRED1),q(term()),q(term()),q(term()))),
 ('make-formula',lambda: '%s (list %s %s)'%(rnd.choice(PRED1),q(term()),q(term()))),
 ('make-el-formula',lambda: '%s (list %s %s)'%(rnd.choice(PRED1),q(term()),q(term()))),
 ('make-el-literal',lambda: '%s (list %s %s)'%(rnd.choice(PRED1),q(term()),q(term()))),
 ('make-conjunction',lambda: '(list %s %s)'%(q(sent()),q(lit()))),
 ('make-disjunction',lambda: '(list %s %s)'%(q(sent()),q(lit()))),
 ('make-implication',lambda: '%s %s'%(q(sent()),q(lit()))),
 ('make-universal',lambda: "'%s %s"%(rnd.choice(VARS),q(sent()))),
 ('make-existential',lambda: "'%s %s"%(rnd.choice(VARS),q(sent()))),
 ('make-ist-sentence',lambda: '#$BaseKB %s'%q(sent())),
 ('make-el-var',lambda: rnd.choice(['"X"','"dog"','"?Y"',"'foo"])),
 ('conjoin',lambda: '(list %s %s)'%(q(sent()),q(lit()))),
 ('disjoin',lambda: '(list %s %s)'%(q(sent()),q(lit()))),
 ('expression-subst',lambda: '%s %s %s'%(q(term()),q(rnd.choice(CONST+VARS)),obj())),
 ('expression-find',lambda: '%s %s'%(q(rnd.choice(CONST+VARS)),obj())),
 ('expression-count',lambda: '%s %s'%(q(rnd.choice(CONST+VARS)),obj())),
 ('tree-find',lambda: '%s %s'%(q(rnd.choice(CONST+VARS)),obj())),
 ('tree-count',lambda: '%s %s'%(q(rnd.choice(CONST+VARS)),obj())),
 ('term-is-one-of-args?',lambda: '%s %s'%(q(rnd.choice(CONST+VARS)),obj())),
 ('formula-has-arg?',lambda: '%s %s'%(obj(),q(rnd.choice(CONST+VARS)))),
 ('formula-arity<',lambda: '%s %s'%(obj(),rnd.choice(['1','2','3']))),
 ('formula-arity>',lambda: '%s %s'%(obj(),rnd.choice(['1','2','3']))),
 ('formula-arity=',lambda: '%s %s'%(obj(),rnd.choice(['1','2','3']))),
 ('formula-arity>=',lambda: '%s %s'%(obj(),rnd.choice(['1','2','3']))),
 ('el-formula-with-operator-p',lambda: '%s %s'%(obj(),rnd.choice(PRED1+['#$and','#$not']))),
 ('arg-positions-dfs',lambda: '%s %s'%(q(rnd.choice(CONST+VARS)),obj())),
 ('arg-positions-bfs',lambda: '%s %s'%(q(rnd.choice(CONST+VARS)),obj())),
 ('formula-arg-position',lambda: "%s '(%s)"%(obj(),rnd.choice(['1','2','1 1','2 1','0','3']))),
 ('replace-formula-arg-position',lambda: "'(%s) %s %s"%(rnd.choice(['1','2','1 1','2 1','0']),q(term()),obj())),
 ('literal-arg',lambda: '%s %s'%(obj(),rnd.choice(['0','1','2','3']))),
 ('atomic-sentence-arg',lambda: '%s %s'%(obj(),rnd.choice(['0','1','2','3']))),
 ('sentence-arg',lambda: '%s %s'%(obj(),rnd.choice(['0','1','2','3']))),
 ('nat-arg',lambda: '%s %s'%(q(term()),rnd.choice(['0','1','2']))),
 ('equal-el?',lambda: '%s %s'%(obj(),obj())),
 ('el-formula-equal?',lambda: '%s %s'%(obj(),obj())),
 ('occurs-as-sequence-variable?',lambda: "'%s %s"%(rnd.choice(VARS),obj())),
 ('occurs-free-in?',lambda: "'%s %s"%(rnd.choice(VARS),obj())),
 ('var-free-in?',lambda: "'%s %s"%(rnd.choice(VARS),obj())),
 ('expression-gather-vars',lambda: obj()),
 ('el-var-name',lambda: "'%s"%rnd.choice(VARS)),
 ('el-var-name-without-prefix',lambda: "'%s"%rnd.choice(VARS)),
 ('correct-variable',lambda: "'%s"%rnd.choice(VARS)),
]
NOAPI=set('''all-constants-in antecedent arg-positions-bfs atomic-sentence-arg atomic-sentence-arity closed-naut? closed? conjuncts consequent constants-in correct-variable cycl-atomic-sentence-p cycl-closed-atomic-sentence-p cycl-closed-denotational-term-p cycl-closed-formula-p cycl-closed-nat-p cycl-closed-sentence-p cycl-expression-p cycl-formula-p cycl-ground-sentence-p cycl-hl-variable-p cycl-integer-p cycl-ist-sentence-p cycl-literal-p cycl-nat-p cycl-negated-atomic-sentence-p cycl-non-atomic-term-p cycl-open-denotational-term-p cycl-open-expression-p cycl-open-formula-p cycl-open-nat-p cycl-open-non-atomic-term-p cycl-open-sentence-p cycl-quantified-sentence-p cycl-real-number-p cycl-rule-sentence-p cycl-string-p cycl-subl-escape-p cycl-to-el cycl-true-sentence-p disjuncts el-atomic-sentence? el-conjunction-p el-conjuncts el-disjunction-p el-disjuncts el-exception-p el-formula-with-operator-p el-general-implication-p el-implication-p el-literal-p el-negation-p el-positive-sentence? el-sentence-p el-ternary-formula-p el-uniquify? el-var-name el-var-name-without-prefix equal-el? expression-count formula-arg formula-arg-position formula-arg0 formula-arg3 formula-arity< formula-arity= formula-arity>= formula-constants formula-depth formula-forts formula-free-variables formula-has-arg? formula-symbols formula-terms formula-to-string formula-with-sequence-term? forts-in free-variables ignore-sequence-vars isa-lit? ist-sentence-p literal-arg literal-arg0 literal-arg1 literal-args literal-arity literal-free-variables literal-predicate literal-sense make-el-literal make-ist-sentence make-universal nat-arg nat-args occurs-as-sequence-variable? occurs-free-in? possibly-sentence-p quantified-sub-sentence quantified-var replace-formula-arg replace-formula-arg-position scoped-vars sentence-arg sentence-arg2 sentence-args sentence-arity sentence? sequence-term sequence-var simplify-cycl-sentence strip-sense term-depth term-free-variables term-is-one-of-args? tou-lit? tree-count unmake-binary-formula unmake-ternary-formula unmake-unary-formula var-free-in? variables-in'''.split())
ONE=[n for n in ONE if n not in NOAPI]; TWO=[t for t in TWO if t[0] not in NOAPI]
forms=[]
for _ in range(int(sys.argv[3]) if len(sys.argv)>3 else 400):
    if rnd.random()<0.62: forms.append('(%s %s)'%(rnd.choice(ONE),obj()))
    else:
        f,g=rnd.choice(TWO); forms.append('(%s %s)'%(f,g()))
open(T+name+'-forms.txt','w').write('\n'.join(forms)+'\n')
print(len(forms))

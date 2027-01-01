# mkfuzz19.py SEED [NAME]: the term, assertion and microtheory functions of the
# API on new KB content. Three microtheories, four collections in a random
# hierarchy, typed predicates, a reifiable function, facts, a forward rule
# with its conclusions and a backward rule; then 240 calls drawn from ninety
# functions: what kind of thing a term is, arities and argument types, the
# accessors of an assertion found by its sentence (microtheory, direction,
# strength, truth, formula, arguments, dependents), microtheory relations,
# well-formedness of random sentences, and lookups by name. Only names the
# server defines at its prompt are called (61 of the 130 first tried are
# not: PREDICATE?, MT?, HLMT-P, GAF-ASSERTION? ... are internal there).
# NAME defaults to xzSEED. [Clyc] 2027-01-01.
# mkfuzz6.py SEED [NAME]: as mkfuzz4.py, read through the API functions instead of
# queries (all-isa, all-genls, min-isa, all-instances, all-specs, isa?, genl?,
# disjoint-with?, collections-disjoint?, pred-values, min-ceiling-cols, ...).
# NAME defaults to kzSEED.
# mkfuzz4.py SEED [NAME]: taxonomy, argument types and truth maintenance: a random
# hierarchy of six collections with disjointness, typed predicates, facts some
# of which are ill typed (the result of every assert is compared), forward
# and backward rules on types, then eight change steps on the hierarchy.
# NAME defaults to izSEED. [Clyc] 2027-01-01.
# mkfuzz.py SEED [NAME]: a scenario drawn at random from rule shapes that mix
# features (unknownSentence, bounded existentials, a reifiable function in a
# conclusion, different, disjunction, genlPreds, forward rules, exceptions),
# with random facts, asked in full at depths 0 to 2 in three states with the
# numbers of new NARTs and assertions. Writes NAME-steps.txt, NAME-clyc.lisp
# and NAME-server.subl (NAME defaults to fzSEED). [Clyc] 2027-01-01.
import re,sys,random
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
seed=int(sys.argv[1]); name=sys.argv[2] if len(sys.argv)>2 else 'xz%d'%seed
rnd=random.Random(seed)
tag='Xz%d'%seed
inds=['x%d'%k for k in range(1,6)]; MTS=['m','m2','m3']; U=['u1','u2']; B=['b1','b2']; TR=[]; CS=['ca','cb','cc','cd']
terms=[(n,'Clyc'+tag+n.capitalize()) for n in MTS+inds+CS]+[(n,'clyc'+tag+n.capitalize()) for n in U+B+TR]+[('f','Clyc'+tag+'Fn')]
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
    if x.startswith('?'): return '(quote %s)'%x
    if x.startswith(':') or x.startswith('#$') or x.startswith('"') or re.match(r'^-?\d',x): return x
    return '*%s*'%x
def S(s): return emit(parse(tok(s)))
def A(s,mt='m',props=''): return '(cyc-assert %s %s%s)'%(S(s),emit(mt),' (quote %s)'%props if props else '')
def Un(s,mt='m'): return '(cyc-unassert %s %s)'%(S(s),emit(mt))
def R(q,t,d,mt='m'): return '(sort (mapcar (function prin1-to-string) (new-cyc-query %s %s (quote (:return (:template %s) :max-time 10 :max-transformation-depth %d)))) (function string<))'%(S(q),emit(mt),t,d)
steps=[]
def step(tg,*forms): steps.append('(pr (list :%s %s))'%(tg,' '.join(forms)))
UV='#$UniversalVocabularyMt'
setup=[A('(#$isa %s #$Microtheory)'%x,UV) for x in MTS]+[A('(#$genlMt m #$BaseKB)',UV),A('(#$genlMt m2 m)',UV),A('(#$genlMt m3 #$BaseKB)',UV)]
for c_ in CS: setup.append(A('(#$isa %s #$Collection)'%c_,UV))
for i,c_ in enumerate(CS):
    up=rnd.choice(CS[:i]) if i and rnd.random()<0.6 else '#$Individual'
    setup.append(A('(#$genls %s %s)'%(c_,up),UV))
if rnd.random()<0.5: setup.append(A('(#$disjointWith %s %s)'%tuple(rnd.sample(CS,2)),UV))
types={}
for x in inds:
    types[x]=rnd.choice(CS); setup.append(A('(#$isa %s %s)'%(x,types[x]),UV))
for u in U: setup+=[A('(#$isa %s #$UnaryPredicate)'%u,UV),A('(#$arg1Isa %s %s)'%(u,rnd.choice(CS)),UV)]
for b in B: setup+=[A('(#$isa %s #$BinaryPredicate)'%b,UV),A('(#$arg1Isa %s %s)'%(b,rnd.choice(CS+['#$Thing'])),UV),A('(#$arg2Isa %s %s)'%(b,rnd.choice(CS+['#$Thing'])),UV)]
rnd.random()   # no symmetric predicate: its facts are stored in the order of GUIDs, drawn anew on each system
if rnd.random()<0.5: setup.append(A('(#$genlPreds b2 b1)',UV))
setup+=[A('(#$isa f #$UnaryFunction)',UV),A('(#$isa f #$ReifiableFunction)',UV),A('(#$arg1Isa f %s)'%rnd.choice(CS+['#$Thing']),UV),A('(#$resultIsa f %s)'%rnd.choice(CS),UV)]
step('setup',*setup)
def x(): return rnd.choice(inds)
def mt(): return rnd.choice(MTS)
def fact():
    r=rnd.random()
    if r<0.3: return '(%s %s)'%(rnd.choice(U),x())
    if r<0.9: return '(%s %s %s)'%(rnd.choice(B),x(),x())
    return '(%s %s (f %s))'%(rnd.choice(B),x(),x())
facts=[]
while len(facts)<14:
    f=(fact(),mt())
    if f not in facts: facts.append(f)
RULES=[('(#$implies (u1 ?X) (u2 ?X))','m','(:direction :forward)'),('(#$implies (#$and (b1 ?X ?Y) (u2 ?X)) (b2 ?Y ?X))','m','')]
step('rules',*[A(r,m_,p) for r,m_,p in RULES])
step('facts',*[A(f,m_,rnd.choice(['','','(:strength :monotonic)','(:direction :forward)'])) for f,m_ in facts])
def v(n): return '*%s*'%n
def C(f,*args): return '(callf (quote %s) (list %s))'%(f,' '.join(args))
def anyterm():
    r=rnd.random()
    if r<0.3: return v(x())
    if r<0.45: return v(rnd.choice(CS))
    if r<0.6: return v(rnd.choice(U+B))
    if r<0.7: return v(rnd.choice(MTS))
    if r<0.78: return v('f')
    if r<0.86: return '(list *f* %s)'%v(x())
    return rnd.choice(['5','"abc"',':kw','(quote ?X)','nil','#$Thing','#$isa','#$BaseKB','3.5'])
def sent():
    r=rnd.random()
    if r<0.45 and facts: return S(rnd.choice(facts)[0])
    if r<0.7: return S(fact())
    if r<0.8: return S(RULES[rnd.randrange(2)][0])
    if r<0.9: return S('(%s %s)'%(rnd.choice(B),x()))         # wrong arity
    return S('(%s %s %s)'%(rnd.choice(B),rnd.choice(CS),'5'))  # likely ill typed
def asrt():
    # an assertion found by its sentence (or NIL when it is not there)
    f=rnd.choice(facts) if rnd.random()<0.8 else (fact(),mt())
    if rnd.random()<0.12:
        r=RULES[rnd.randrange(2)]; return '(find-assertion-cycl %s %s)'%(S(r[0]),v(r[1]))
    return '(find-assertion-cycl %s %s)'%(S(f[0]),v(f[1]))
KIND=['fort-p','constant-p','nart-p','relation?','binary-predicate?','symmetric-predicate?','transitive-predicate?','individual?','el-var?','cycl-term-p','cycl-sentence-p','indexed-term-p','valid-constant?','ground?','naut-p','cycl-denotational-term-p','hl-term-p']
REL=['arity','arg1-isa','arg2-isa','result-isa','argn-isa','result-genl','argn-quoted-isa','arg-format?']
AS1=['assertion-mt','assertion-direction','assertion-strength','assertion-truth','assertion-formula','assertion-el-formula','assertion-ist-formula','assertion-cnf','assertion-variable-names','assertion-has-dependents-p','asserted-assertion?','deduced-assertion?','forward-assertion?','backward-assertion?','assertion-p','valid-assertion?','assertion-has-truth','assertion-el-ist-formula','code-assertion?','assertion-has-meta-assertions?','assertion-hl-formula','gaf-formula','gaf-predicate','gaf-arg1','gaf-arg2','assertion-mentions-term?','asserted-by','asserted-when','assertion-arguments']
def call():
    r=rnd.random()
    if r<0.27: return C(rnd.choice(KIND),anyterm())
    if r<0.4:
        f_=rnd.choice(REL); t=v(rnd.choice(U+B+['f'])) if rnd.random()<0.85 else anyterm()
        if f_ in ('argn-isa','argn-quoted-isa'): return C(f_,t,rnd.choice(['1','2','3']))
        if f_=='arg-format?': return C('argn-isa',t,'1')
        return C(f_,t)
    if r<0.7:
        f_=rnd.choice(AS1)
        if f_=='assertion-mentions-term?': return C(f_,asrt(),anyterm())
        if f_=='assertion-has-truth': return C(f_,asrt(),rnd.choice([':true',':false']))
        if f_ in ('assertion-arguments',): return '(callf (quote length) (list (callf (quote assertion-arguments) (list %s))))'%asrt()
        return C(f_,asrt())
    if r<0.78:
        a_,b_=rnd.choice(MTS+['#$BaseKB']),rnd.choice(MTS+['#$BaseKB','#$UniversalVocabularyMt'])
        vv=lambda n: n if n.startswith('#$') else v(n)
        return C(rnd.choice(['genl-mt?','min-genl-mts']),vv(a_),vv(b_)) if rnd.random()<0.6 else C(rnd.choice(['min-genl-mts','all-spec-mts']),v(rnd.choice(MTS)))
    if r<0.9:
        f_=rnd.choice(['el-wff?','el-wff-assertible?','el-wff-syntax?','wff?','el-formula-ok?','why-not-wff-assert'])
        if f_=='why-not-wff-assert': return '(null '+C(f_,sent(),v(mt()))+')'
        return C(f_,sent(),v(mt())) if rnd.random()<0.8 else C(f_,sent())
    n_=rnd.choice(terms)[1]
    return C(rnd.choice(['find-constant','constant-name','find-constant-by-name','constant-complete','constant-name-available','valid-constant-name-p','kb-constant-name']),rnd.choice(['"%s"'%n_,'"%s"'%n_[:9],v(rnd.choice(inds)),'"Zz Qq"','"ZzQq9"']))
def ask(tg):
    for i in range(6):
        step('%s%s'%(tg,'abcdef'[i]),*[call() for _ in range(8)])
ask('t')
for k in range(4):
    kind=rnd.choice(['fact','unfact','kill','genl'])
    ops=[]
    if kind=='fact':
        for _ in range(3):
            f=(fact(),mt())
            if f not in facts: facts.append(f); ops.append(A(f[0],f[1]))
    elif kind=='unfact':
        for f in rnd.sample(facts,3): facts.remove(f); ops.append(Un(f[0],f[1]))
    elif kind=='kill' and len(inds)>3:
        d=inds.pop(rnd.randrange(len(inds))); ops.append('(cyc-kill *%s*)'%d); facts=[f for f in facts if (' '+d+' ') not in f[0] and (' '+d+')') not in f[0]]
    elif kind=='genl':
        ops.append(A('(#$genlMt m m3)',UV))
    if not ops:
        f=(fact(),mt()); facts.append(f); ops=[A(f[0],f[1])]
    step('c%d'%k,*ops)
    ask('s%d'%k)
step('kill',*['(cyc-kill *%s*)'%v_ for v_,_ in terms])
creates=['(csetq *%s* (cyc-create-new-ephemeral "%s"))'%t for t in terms]
body=creates+steps
open(T+name+'-steps.txt','w').write('\n'.join(body)+'\n')
hdr=['(in-package :clyc)',';; The same steps as %s-server.subl, both made from %s-steps.txt (gen/mkfuzz19.py %d). Compare the (:TAG ...) lines.'%(name,name,seed),
'(setf *inference-debug?* nil *print-circle* nil *print-pretty* nil *read-default-float-format* (quote double-float))',
"(defmacro pr (form) `(handler-case (print ,form) (error (e) (print (list :error ',(second form) (remove #\\Newline (princ-to-string e)))))))",
' '.join('(defvar *%s* nil)'%v for v,_ in terms)+' (defvar *n0* 0) (defvar *a0* 0)',
"(defun callf (f args) (if (fboundp f) (multiple-value-bind (v e) (ignore-errors (apply f args)) (if (and (null v) (typep e 'condition)) :error (if (listp v) (sort (mapcar (function prin1-to-string) v) (function string<)) (if (or (numberp v) (eq v t)) v (prin1-to-string v))))) :undefined))"]
sub=["(define callf (f args) (clet ((msg nil) (v nil)) (pif (fboundp f) (progn (catch-error-message (msg) (csetq v (apply f args))) (ret (fif msg :error (fif (listp v) (sort (mapcar (function prin1-to-string) v) (function string<)) (fif (cor (numberp v) (eq v t)) v (prin1-to-string v)))))) (ret :undefined))))"]
open(T+name+'-clyc.lisp','w').write('\n'.join(hdr+body)+'\n')
def srv(l):
    if not l.startswith('(pr '): return l
    inner=l[4:-1]; tg=inner.split()[1]
    return '(print (clet ((msg nil) (v nil)) (catch-error-message (msg) (csetq v %s)) (fif msg (list :error %s) v)))'%(inner,tg)
open(T+name+'-server.subl','w').write('\n'.join(sub)+'\n'+'\n'.join(srv(l) for l in body)+'\n(halt-cyc-image)\n')

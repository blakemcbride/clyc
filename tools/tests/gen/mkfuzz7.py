# mkfuzz7.py SEED [NAME]: the argument-type checker. Five collections in a random
# hierarchy with a disjoint pair, five predicates each given a random set of
# constraints (argIsa, argGenl, interArgIsa, argNot..., irreflexive, asymmetric,
# symmetric, a functional arg), two functions with argument and result types,
# then forty random asserts (facts, negations, function terms, some ill typed):
# the answer of every assert is compared, and afterwards what is stored.
# NAME defaults to lzSEED.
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
seed=int(sys.argv[1]); name=sys.argv[2] if len(sys.argv)>2 else 'lz%d'%seed
rnd=random.Random(seed)
tag='Lz%d'%seed
inds=['x%d'%k for k in range(1,8)]; CS=['k%d'%k for k in range(1,6)]; P=['p%d'%k for k in range(1,6)]; F=['f1','f2']
terms=[(n,'Clyc'+tag+n.capitalize()) for n in ['m']+CS+inds]+[(n,'clyc'+tag+n.capitalize()) for n in P]+[(n,'Clyc'+tag+n.capitalize()+'Fn') for n in F]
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
setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV)]
for k_ in CS: setup+=[A('(#$isa %s #$Collection)'%k_,UV)]
step('setup',*setup)
genls=[]
for i,k_ in enumerate(CS):
    ups=rnd.sample(CS[:i],min(len(CS[:i]),rnd.choice([0,1,1,2])))
    if not ups: genls.append((k_,'#$Individual'))
    for up in ups: genls.append((k_,up))
step('genls',*[A('(#$genls %s %s)'%g,UV) for g in genls])
a_,b_=rnd.sample(CS,2)
step('disjoint',A('(#$disjointWith %s %s)'%(a_,b_),UV))
def rk(): return rnd.choice(CS)
ps=[]
for p in P:
    ps.append(A('(#$isa %s #$BinaryPredicate)'%p,UV))
    cons=[lambda: '(#$arg1Isa %s %s)'%(p,rk()), lambda: '(#$arg2Isa %s %s)'%(p,rk()), lambda: '(#$arg1Genl %s %s)'%(p,rk()), lambda: '(#$arg2Genl %s %s)'%(p,rk()),
          lambda: '(#$interArgIsa1-2 %s %s %s)'%(p,rk(),rk()), lambda: '(#$interArgIsa2-1 %s %s %s)'%(p,rk(),rk()),
          lambda: '(#$isa %s #$IrreflexiveBinaryPredicate)'%p, lambda: '(#$isa %s #$AsymmetricBinaryPredicate)'%p, lambda: '(#$isa %s #$SymmetricBinaryPredicate)'%p,
          lambda: '(#$isa %s #$AntiSymmetricBinaryPredicate)'%p, lambda: '(#$isa %s #$ReflexiveBinaryPredicate)'%p,
          lambda: '(#$argsIsa %s %s)'%(p,rk()), lambda: '(#$arg1NotIsa %s %s)'%(p,rk()), lambda: '(#$arg2NotIsa %s %s)'%(p,rk()),
          lambda: '(#$isa %s #$StrictlyFunctionalSlot)'%p, lambda: '(#$arg2Isa %s #$Collection)'%p, lambda: '(#$arg1Isa %s #$Collection)'%p]
    for cfn in rnd.sample(cons,rnd.choice([1,2,2,3])): ps.append(A(cfn(),UV))
step('preds',*ps)
fs=[]
for f in F:
    fs+=[A('(#$isa %s #$UnaryFunction)'%f,UV),A('(#$isa %s #$ReifiableFunction)'%f,UV),A('(#$arg1Isa %s %s)'%(f,rk()),UV),A('(#$resultIsa %s %s)'%(f,rk()),UV)]
    if rnd.random()<0.4: fs.append(A('(#$resultGenl %s %s)'%(f,rk()),UV))
    if rnd.random()<0.3: fs.append(A('(#$arg1Genl %s %s)'%(f,rk()),UV))
step('funs',*fs)
isa=[]
for x in inds:
    for k_ in rnd.sample(CS,rnd.choice([1,1,2])): isa.append((x,k_))
step('isa',*[A('(#$isa %s %s)'%p_) for p_ in isa])
step('n0','(progn (csetq *n0* (nart-count)) (csetq *a0* (assertion-count)) 0)')
def rt():
    r=rnd.random()
    if r<0.55: return rnd.choice(inds)
    if r<0.75: return rnd.choice(CS)
    if r<0.93: return '(%s %s)'%(rnd.choice(F),rnd.choice(inds+CS[:2]))
    return rnd.choice(['5','"text"','#$Dog','(%s (%s %s))'%(rnd.choice(F),rnd.choice(F),rnd.choice(inds))])
tried=[]
for blk in range(5):
    ops=[]
    for _ in range(8):
        r=rnd.random()
        if r<0.72: sen='(%s %s %s)'%(rnd.choice(P),rt(),rt())
        elif r<0.82: sen='(#$not (%s %s %s))'%(rnd.choice(P),rt(),rt())
        elif r<0.92: sen='(#$isa %s %s)'%(rt(),rk())
        else: sen='(#$genls %s %s)'%(rt(),rk())
        tried.append(sen); ops.append(A(sen))
    step('a%d'%blk,*ops)
QS=[('(%s ?X ?Y)'%p,'(?X ?Y)') for p in P]+[('(#$not (%s ?X ?Y))'%p,'(?X ?Y)') for p in P[:2]]+[('(#$isa ?X %s)'%k_,'?X') for k_ in CS]+[('(#$natFunction ?N %s)'%f,'?N') for f in F]
step('q0',*[R(q,t,0) for q,t in QS[:7]]); step('q1',*[R(q,t,0) for q,t in QS[7:]])
step('adm',*['(new-cyc-query %s *m* (quote (:max-time 10)))'%S('(#$admittedArgument %s %d %s)'%(rnd.choice(inds+CS),rnd.choice([1,2]),rnd.choice(P))) for _ in range(10)])
step('wff',*['(el-wff? %s *m*)'%S(sen) for sen in rnd.sample(tried,10)])
step('un',*[Un(sen) for sen in rnd.sample(tried,8)])
step('q2',*[R(q,t,0) for q,t in QS[:7]]); step('q3',*[R(q,t,0) for q,t in QS[7:]])
step('n','(- (nart-count) *n0*)','(- (assertion-count) *a0*)')
step('kill',*['(cyc-kill *%s*)'%v_ for v_,_ in terms])
creates=['(csetq *%s* (cyc-create-new-ephemeral "%s"))'%t for t in terms]
body=creates+steps
open(T+name+'-steps.txt','w').write('\n'.join(body)+'\n')
hdr=['(in-package :clyc)',';; The same steps as %s-server.subl, both made from %s-steps.txt (gen/mkfuzz7.py %d). Compare the (:TAG ...) lines.'%(name,name,seed),
'(setf *inference-debug?* nil *print-circle* nil *print-pretty* nil *read-default-float-format* (quote double-float))',
"(defmacro pr (form) `(handler-case (print ,form) (error (e) (print (list :error ',(second form) (remove #\\Newline (princ-to-string e)))))))",
' '.join('(defvar *%s* nil)'%v for v,_ in terms)+' (defvar *n0* 0) (defvar *a0* 0)']
open(T+name+'-clyc.lisp','w').write('\n'.join(hdr+body)+'\n')
open(T+name+'-server.subl','w').write('\n'.join(l.replace('(pr ','(print ',1) if l.startswith('(pr ') else l for l in body)+'\n(halt-cyc-image)\n')

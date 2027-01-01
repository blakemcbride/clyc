# mkfuzz16.py SEED [NAME]: the fact accessors of the API across microtheories.
# Three microtheories (m2 under m, m3 apart, joined under m in a later step),
# unary, binary and ternary predicates, facts and negated facts spread over
# the three, and after each change forty calls of the PRED-VALUES family
# (PRED-VALUES-IN-MT, -IN-MTS, -IN-ANY-MT, -IN-RELEVANT-MTS, FPRED-VALUE...,
# PRED-REFS..., PRED-U-V-HOLDS..., PRED-VALUE-TUPLES..., SOME-PRED-VALUE...,
# FIND-GAF, FIND-GAF-ANY-MT) with random argument places and truth.
# NAME defaults to uzSEED. [Clyc] 2027-01-01.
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
seed=int(sys.argv[1]); name=sys.argv[2] if len(sys.argv)>2 else 'uz%d'%seed
rnd=random.Random(seed)
tag='Uz%d'%seed
inds=['x%d'%k for k in range(1,7)]; MTS=['m','m2','m3']; U=['u1','u2']; B=['b1','b2','b3']; TR=['t1']
terms=[(n,'Clyc'+tag+n.capitalize()) for n in MTS+inds]+[(n,'clyc'+tag+n.capitalize()) for n in U+B+TR]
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
for x in inds: setup.append(A('(#$isa %s #$Individual)'%x,UV))
for u in U: setup+=[A('(#$isa %s #$UnaryPredicate)'%u,UV),A('(#$arg1Isa %s #$Thing)'%u,UV)]
for b in B: setup+=[A('(#$isa %s #$BinaryPredicate)'%b,UV),A('(#$arg1Isa %s #$Thing)'%b,UV),A('(#$arg2Isa %s #$Thing)'%b,UV)]
for t in TR: setup+=[A('(#$isa %s #$TernaryPredicate)'%t,UV),A('(#$arg1Isa %s #$Thing)'%t,UV),A('(#$arg2Isa %s #$Thing)'%t,UV),A('(#$arg3Isa %s #$Thing)'%t,UV)]
step('setup',*setup)
def x(): return rnd.choice(inds)
def mt(): return rnd.choice(MTS)
def fact():
    r=rnd.random()
    if r<0.2: f='(%s %s)'%(rnd.choice(U),x())
    elif r<0.85: f='(%s %s %s)'%(rnd.choice(B),x(),x())
    else: f='(%s %s %s %s)'%(rnd.choice(TR),x(),x(),x())
    if rnd.random()<0.15: f='(#$not %s)'%f
    return f
facts=[]
while len(facts)<22:
    f=(fact(),mt())
    if f not in facts: facts.append(f)
step('facts',*[A(f,m_) for f,m_ in facts])
def v(n): return '*%s*'%n
def C(f,*args): return '(callf (quote %s) (list %s))'%(f,' '.join(args))
def truth(): return rnd.choice([':true',':true',':true',':false'])
def places(): return rnd.choice([('1','2'),('1','2'),('2','1')])
def mts(): return '(list %s)'%' '.join(v(m_) for m_ in rnd.sample(MTS,rnd.choice([1,2,2,3])))
def call():
    r=rnd.randrange(26); b_=rnd.choice(B); ia,ga=places()
    if r==24: return C('fpred-value-in-mts',v(x()),v(b_),mts(),ia,ga)
    if r==25: return C('fpred-value',v(x()),v(b_),ia,ga)
    if r==0: return C('pred-values-in-mt',v(x()),v(b_),v(mt()),ia,ga,truth())
    if r==1: return C('pred-values-in-mt',v(x()),v(b_),v(mt()))
    if r==2: return C('pred-values-in-mts',v(x()),v(b_),mts(),ia,ga,truth())
    if r==3: return C('pred-values-in-any-mt',v(x()),v(b_),ia,ga,truth())
    if r==4: return C('pred-values-in-relevant-mts',v(x()),v(b_),v(mt()),ia,ga,truth())
    if r==5: return C('fpred-value-in-mt',v(x()),v(b_),v(mt()),ia,ga,truth())
    if r==6: return C('fpred-value-in-any-mt',v(x()),v(b_),ia,ga)
    if r==7: return C('fpred-value-in-relevant-mts',v(x()),v(b_),v(mt()),ia,ga)
    if r==8: return C('pred-refs-in-mt',v(b_),v(mt()),rnd.choice(['1','2']),truth())
    if r==9: return C('pred-refs-in-any-mt',v(rnd.choice(B+U)),'1',truth())
    if r==10: return C('pred-refs-in-relevant-mts',v(b_),v(mt()),rnd.choice(['1','2']))
    if r==11: return C('pred-refs-in-mts',v(b_),mts(),rnd.choice(['1','2']))
    if r==12: return C('pred-u-v-holds-in-mt',v(b_),v(x()),v(x()),v(mt()))
    if r==13: return C('pred-u-v-holds-in-any-mt',v(b_),v(x()),v(x()),ia,ga,truth())
    if r==14: return C('pred-u-v-holds-in-relevant-mts',v(b_),v(x()),v(x()),v(mt()))
    if r==15: return C('pred-value-tuples-in-mt',v(x()),v(rnd.choice(TR)),rnd.choice(['1','2','3']),'(quote (%s))'%rnd.choice(['2 3','1 3','3 1','2']),v(mt()))
    if r==16: return C('pred-value-tuples-in-any-mt',v(x()),v(rnd.choice(TR)),'1','(quote (2 3))')
    if r==17: return C('some-pred-value-in-mt',v(x()),v(b_),v(mt()),rnd.choice(['1','2']),truth())
    if r==18: return C('some-pred-value-in-any-mt',v(x()),v(b_),rnd.choice(['1','2']),truth())
    if r==19: return C('some-pred-value-in-relevant-mts',v(x()),v(b_),v(mt()),rnd.choice(['1','2']))
    if r==20: return '(null '+C('find-gaf','(list %s %s %s)'%(v(b_),v(x()),v(x())),v(mt()))+')'
    if r==21: return '(null '+C('find-gaf-any-mt','(list %s %s %s)'%(v(b_),v(x()),v(x())))+')'
    if r==22: return C('pred-values-in-mt',v(x()),v(rnd.choice(TR)),v(mt()),rnd.choice(['1','2','3']),rnd.choice(['1','2','3']))
    return C('pred-u-v-holds-in-mts',v(b_),v(x()),v(x()),mts())
def ask(tg):
    for i in range(5):
        step('%s%s'%(tg,'abcde'[i]),*[call() for _ in range(8)])
ask('t')
joined=False
for k in range(5):
    kind=rnd.choice(['fact','unfact','join','kill','fact'])
    ops=[]
    if kind=='fact':
        for _ in range(4):
            f=(fact(),mt())
            if f not in facts: facts.append(f); ops.append(A(f[0],f[1]))
    elif kind=='unfact':
        for f in rnd.sample(facts,3): facts.remove(f); ops.append(Un(f[0],f[1]))
    elif kind=='join' and not joined:
        joined=True; ops.append(A('(#$genlMt m m3)',UV))
    elif kind=='kill' and len(inds)>4:
        d=inds.pop(rnd.randrange(len(inds))); ops.append('(cyc-kill *%s*)'%d); facts=[f for f in facts if (' '+d+' ') not in f[0] and (' '+d+')') not in f[0]]
    if not ops:
        f=(fact(),mt()); facts.append(f); ops=[A(f[0],f[1])]
    step('c%d'%k,*ops)
    ask('s%d'%k)
step('kill',*['(cyc-kill *%s*)'%v_ for v_,_ in terms])
creates=['(csetq *%s* (cyc-create-new-ephemeral "%s"))'%t for t in terms]
body=creates+steps
open(T+name+'-steps.txt','w').write('\n'.join(body)+'\n')
hdr=['(in-package :clyc)',';; The same steps as %s-server.subl, both made from %s-steps.txt (gen/mkfuzz16.py %d). Compare the (:TAG ...) lines.'%(name,name,seed),
'(setf *inference-debug?* nil *print-circle* nil *print-pretty* nil *read-default-float-format* (quote double-float))',
"(defmacro pr (form) `(handler-case (print ,form) (error (e) (print (list :error ',(second form) (remove #\\Newline (princ-to-string e)))))))",
' '.join('(defvar *%s* nil)'%v for v,_ in terms)+' (defvar *n0* 0) (defvar *a0* 0)',
"(defun callf (f args) (if (fboundp f) (multiple-value-bind (v e) (ignore-errors (apply f args)) (if (and (null v) (typep e 'condition)) :error (if (listp v) (sort (mapcar (function prin1-to-string) v) (function string<)) (if (or (numberp v) (eq v t)) v (prin1-to-string v))))) :undefined))"]
sub=["(define callf (f args) (clet ((msg nil) (v nil)) (pif (fboundp f) (progn (catch-error-message (msg) (csetq v (apply f args))) (ret (fif msg :error (fif (listp v) (sort (mapcar (function prin1-to-string) v) (function string<)) (fif (cor (numberp v) (eq v t)) v (prin1-to-string v)))))) (ret :undefined))))"]
open(T+name+'-clyc.lisp','w').write('\n'.join(hdr+body)+'\n')
open(T+name+'-server.subl','w').write('\n'.join(sub)+'\n'+'\n'.join(l.replace('(pr ','(print ',1) if l.startswith('(pr ') else l for l in body)+'\n(halt-cyc-image)\n')

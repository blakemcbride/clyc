# mkfuzz12.py SEED [NAME]: the KB's indexes. The hierarchies, typed predicates, rules
# and change steps of mkfuzz4.py, read after each step through the indexing
# functions (num-index, num-gaf-arg-index, num-predicate-extent-index,
# num-nart-arg-index, num-predicate-rule-index, num-isa-rule-index,
# num-mt-index, key-gaf-arg-index, relevant-num-..., gather counts) for an
# individual, a collection, a predicate and the microtheory.
# NAME defaults to qzSEED. [Clyc] 2027-01-01.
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
seed=int(sys.argv[1]); name=sys.argv[2] if len(sys.argv)>2 else 'qz%d'%seed
rnd=random.Random(seed)
tag='Qz%d'%seed
inds=['x%d'%k for k in range(1,8)]; CS=['k%d'%k for k in range(1,7)]; U=['u1','u2','u3']; B=['b1','b2','b3']
terms=[(n,'Clyc'+tag+n.capitalize()) for n in ['m']+CS+inds]+[(n,'clyc'+tag+n.capitalize()) for n in U+B]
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
UV='#$UniversalVocabularyMt'; FW='(:direction :forward)'
setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV)]
for k_ in CS: setup+=[A('(#$isa %s #$Collection)'%k_,UV)]
step('setup',*setup)
# a random hierarchy: each collection under #$Individual or under earlier ones
genls=[]
for i,k_ in enumerate(CS):
    ups=rnd.sample(CS[:i],min(len(CS[:i]),rnd.choice([0,1,1,2])))
    if not ups: genls.append((k_,'#$Individual'))
    for up in ups: genls.append((k_,up))
step('genls',*[A('(#$genls %s %s)'%g,UV) for g in genls])
dj=[]
for _ in range(2):
    a_,b_=rnd.sample(CS,2)
    dj.append((a_,b_))
step('disjoint',*[A('(#$disjointWith %s %s)'%p,UV) for p in dj])
typ={}
ps=[]
for u in U:
    t=rnd.choice(CS); typ[u]=(t,); ps+=[A('(#$isa %s #$UnaryPredicate)'%u,UV),A('(#$arg1Isa %s %s)'%(u,t),UV)]
for b in B:
    t1,t2=rnd.choice(CS),rnd.choice(CS); typ[b]=(t1,t2); ps+=[A('(#$isa %s #$BinaryPredicate)'%b,UV),A('(#$arg1Isa %s %s)'%(b,t1),UV),A('(#$arg2Isa %s %s)'%(b,t2),UV)]
step('preds',*ps)
isa=[]
for x in inds:
    for k_ in rnd.sample(CS,rnd.choice([1,1,2])): isa.append((x,k_))
step('isa',*[A('(#$isa %s %s)'%p) for p in isa])
def rk(): return rnd.choice(CS)
def ru(): return rnd.choice(U)
def rb(): return rnd.choice(B)
shapes=[
 lambda: '(#$implies (#$isa ?X %s) (%s ?X))'%(rk(),ru()),
 lambda: '(#$implies (#$and (#$isa ?X %s) (#$isa ?X %s)) (%s ?X))'%(rk(),rk(),ru()),
 lambda: '(#$implies (#$and (%s ?X ?Y) (#$isa ?Y %s)) (%s ?X))'%(rb(),rk(),ru()),
 lambda: '(#$implies (#$and (%s ?X) (#$isa ?Y %s) (#$different ?X ?Y)) (%s ?X ?Y))'%(ru(),rk(),rb()),
 lambda: '(#$implies (#$and (#$isa ?X %s) (#$unknownSentence (#$isa ?X %s))) (%s ?X))'%(rk(),rk(),ru()),
 lambda: '(#$implies (#$and (#$genls ?C %s) (#$isa ?X ?C)) (%s ?X))'%(rk(),ru()),
 lambda: '(#$implies (%s ?X ?Y) (%s ?Y))'%(rb(),ru()),
 lambda: '(#$implies (#$and (%s ?X) (#$not (#$isa ?X %s))) (%s ?X))'%(ru(),rk(),ru()),
]
rules=[]; seen=set()
while len(rules)<6:
    r=rnd.choice(shapes)()
    if r in seen: continue
    seen.add(r); rules.append((r,FW if rnd.random()<0.6 else ''))
step('rules',*[A(r,'m',p) for r,p in rules])
facts=set()
while len(facts)<12:
    facts.add(('(%s %s)'%(ru(),rnd.choice(inds))) if rnd.random()<0.4 else ('(%s %s %s)'%(rb(),rnd.choice(inds),rnd.choice(inds))))
facts=sorted(facts); rnd.shuffle(facts)
step('facts',*[A(x) for x in facts])
QS=[('(#$isa ?X %s)'%k_,'?X') for k_ in CS]+[('(#$genls %s ?Y)'%k_,'?Y') for k_ in CS[3:]]+[('(%s ?X)'%x,'?X') for x in U]+[('(%s ?X ?Y)'%x,'(?X ?Y)') for x in B]+[('(#$disjointWith %s ?Y)'%CS[0],'?Y'),('(#$not (#$isa ?X %s))'%dj[0][0],'?X')]
def flt(forms): return ['(remove-if (lambda (s) (search "#$" s :test (function char=))) %s)'%f if False else f for f in forms]
def Rk(q,t,d): return R(q,t,d)
def C(f,*args): return '(callf (quote %s) (list %s))'%(f,' '.join(('*%s*'%x) if isinstance(x,str) else ('(list %s)'%' '.join('*%s*'%y for y in x)) if isinstance(x,(list,tuple)) else str(x) for x in args))
def CK(f,*args): return '(callk (quote %s) (list %s))'%(f,' '.join(('*%s*'%x) if isinstance(x,str) and not x.startswith('#$') and not x.startswith(':') else str(x) for x in args))
def ask(tg):
    x1=rnd.choice(inds); k1=rnd.choice(CS); u_=rnd.choice(U); b_=rnd.choice(B)
    step(tg+'a',C('num-index',x1),C('num-index',k1),C('num-index',u_),C('num-index',b_),C('num-index','m'),
         C('num-gaf-arg-index',x1),C('num-gaf-arg-index',x1,1),C('num-gaf-arg-index',x1,2),CK('num-gaf-arg-index',x1,1,'#$isa'),C('num-gaf-arg-index',x1,1,u_),C('num-gaf-arg-index',x1,1,b_),C('num-gaf-arg-index',x1,2,b_),
         C('num-gaf-arg-index',k1),CK('num-gaf-arg-index',k1,2,'#$isa'),CK('num-gaf-arg-index',k1,1,'#$genls'),CK('num-gaf-arg-index',k1,2,'#$genls'))
    step(tg+'b',C('num-predicate-extent-index',u_),C('num-predicate-extent-index',b_),C('num-predicate-extent-index',b_,'m'),C('num-predicate-rule-index',u_),C('num-predicate-rule-index',b_),CK('num-predicate-rule-index',u_,':pos'),CK('num-predicate-rule-index',u_,':neg'),
         CK('num-isa-rule-index',k1),CK('num-isa-rule-index',k1,':neg'),CK('num-genls-rule-index',k1),C('num-mt-index','m'),C('num-other-index',x1),C('num-nart-arg-index',x1),C('num-function-extent-index',u_))
    step(tg+'c',C('key-gaf-arg-index',x1),C('key-gaf-arg-index',x1,1),C('key-gaf-arg-index',k1),C('key-predicate-extent-index',b_),C('key-predicate-rule-index',u_),C('key-isa-rule-index',k1),
         C('relevant-num-gaf-arg-index',x1),C('relevant-num-predicate-extent-index',u_))
    step(tg+'n','(- (nart-count) *n0*)','(- (assertion-count) *a0*)')
step('n0','(progn (csetq *n0* (nart-count)) (csetq *a0* (assertion-count)) 0)')
ask('t')
for k in range(8):
    kind=rnd.choice(['ungenls','asgenls','unisa','asisa','fact','dj','kill','unfact'] if k>1 else ['ungenls','asgenls','unisa','asisa'])
    ops=[]
    if kind=='ungenls' and genls:
        g=rnd.choice(genls); genls.remove(g); ops.append(Un('(#$genls %s %s)'%g,UV))
    elif kind=='asgenls':
        a_,b_=rnd.sample(CS,2); genls.append((a_,b_)); ops.append(A('(#$genls %s %s)'%(a_,b_),UV))
    elif kind=='unisa' and isa:
        for p in rnd.sample(isa,min(2,len(isa))): isa.remove(p); ops.append(Un('(#$isa %s %s)'%p))
    elif kind=='asisa':
        for _ in range(2):
            p=(rnd.choice(inds),rk()); isa.append(p); ops.append(A('(#$isa %s %s)'%p))
    elif kind=='fact':
        for _ in range(3):
            ops.append(A(('(%s %s)'%(ru(),rnd.choice(inds))) if rnd.random()<0.4 else ('(%s %s %s)'%(rb(),rnd.choice(inds),rnd.choice(inds)))))
    elif kind=='dj':
        a_,b_=rnd.sample(CS,2); ops.append(A('(#$disjointWith %s %s)'%(a_,b_),UV))
    elif kind=='kill':
        ops.append('(cyc-kill *%s*)'%rnd.choice(inds+CS[3:]))
    elif kind=='unfact' and facts:
        for x in rnd.sample(facts,min(2,len(facts))): facts.remove(x); ops.append(Un(x))
    if not ops: ops=[A('(#$isa %s %s)'%(rnd.choice(inds),rk()))]
    step('c%d'%k,*ops)
    ask('s%d'%k)
step('kill',*['(cyc-kill *%s*)'%v_ for v_,_ in terms])
creates=['(csetq *%s* (cyc-create-new-ephemeral "%s"))'%t for t in terms]
body=creates+steps
open(T+name+'-steps.txt','w').write('\n'.join(body)+'\n')
hdr=['(in-package :clyc)',';; The same steps as %s-server.subl, both made from %s-steps.txt (gen/mkfuzz12.py %d). Compare the (:TAG ...) lines.'%(name,name,seed),
'(setf *inference-debug?* nil *print-circle* nil *print-pretty* nil *read-default-float-format* (quote double-float))',
"(defmacro pr (form) `(handler-case (print ,form) (error (e) (print (list :error ',(second form) (remove #\\Newline (princ-to-string e)))))))",
' '.join('(defvar *%s* nil)'%v for v,_ in terms)+' (defvar *n0* 0) (defvar *a0* 0)',
"(defun callk (f args) (callf f args))",
"(defun callf (f args) (if (fboundp f) (multiple-value-bind (v e) (ignore-errors (apply f args)) (if (and (null v) (typep e 'condition)) :error (if (listp v) (sort (mapcar (function prin1-to-string) v) (function string<)) (if (or (numberp v) (eq v t)) v (prin1-to-string v))))) :undefined))"]
sub=["(define callk (f args) (ret (callf f args)))","(define callf (f args) (clet ((msg nil) (v nil)) (pif (fboundp f) (progn (catch-error-message (msg) (csetq v (apply f args))) (ret (fif msg :error (fif (listp v) (sort (mapcar (function prin1-to-string) v) (function string<)) (fif (cor (numberp v) (eq v t)) v (prin1-to-string v)))))) (ret :undefined))))"]
open(T+name+'-clyc.lisp','w').write('\n'.join(hdr+body)+'\n')
open(T+name+'-server.subl','w').write('\n'.join(sub)+'\n'+'\n'.join(l.replace('(pr ','(print ',1) if l.startswith('(pr ') else l for l in body)+'\n(halt-cyc-image)\n')

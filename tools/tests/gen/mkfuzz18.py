# mkfuzz18.py SEED [NAME]: the supports of answers. The predicate hierarchy of
# mkfuzz8.py (six binary predicates with random #$genlPreds, #$genlInverse,
# #$negationPreds and #$negationInverse links and properties, facts and
# negated facts, six change steps), each question asked with
# :return :bindings-and-supports; for every answer the supports are compared
# (sorted), not only the bindings. No predicate is symmetric: such facts are
# stored in the order of the GUIDs of their arguments, which are drawn anew
# on each system, and the proofs follow that order. NAME defaults to wzSEED. [Clyc] 2027-01-01.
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
seed=int(sys.argv[1]); name=sys.argv[2] if len(sys.argv)>2 else 'wz%d'%seed
rnd=random.Random(seed)
tag='Wz%d'%seed
inds=['x%d'%k for k in range(1,6)]; P=['p%d'%k for k in range(1,7)]
terms=[(n,'Clyc'+tag+n.capitalize()) for n in ['m']+inds]+[(n,'clyc'+tag+n.capitalize()) for n in P]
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
def R(q,t,d,mt='m'): return '(qsup (new-cyc-query %s %s (quote (:return :bindings-and-supports :max-time 10 :max-transformation-depth %d))))'%(S(q),emit(mt),d)
steps=[]
def step(tg,*forms): steps.append('(pr (list :%s %s))'%(tg,' '.join(forms)))
UV='#$UniversalVocabularyMt'
setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV)]+[A('(#$isa %s #$Individual)'%x,UV) for x in inds]
for p in P: setup+=[A('(#$isa %s #$BinaryPredicate)'%p,UV),A('(#$arg1Isa %s #$Individual)'%p,UV),A('(#$arg2Isa %s #$Individual)'%p,UV)]
step('setup',*setup)
props=[]
for p in P:
    if rnd.random()<0.55:
        props.append(A('(#$isa %s %s)'%(p,rnd.choice(['#$TransitiveBinaryPredicate','#$TransitiveBinaryPredicate','#$ReflexiveBinaryPredicate','#$IrreflexiveBinaryPredicate','#$AsymmetricBinaryPredicate','#$AntiSymmetricBinaryPredicate'])),UV))
step('props',*props) if props else step('props','0')
links=[]
def newlink():
    i,j=sorted(rnd.sample(range(len(P)),2))
    kind=rnd.choice(['#$genlPreds','#$genlPreds','#$genlInverse','#$negationPreds','#$negationInverse'])
    return '(%s %s %s)'%(kind,P[j],P[i])
while len(links)<5:
    l=newlink()
    if l not in links: links.append(l)
step('links',*[A(l,UV) for l in links])
def rf(): return '(%s %s %s)'%(rnd.choice(P),rnd.choice(inds),rnd.choice(inds))
facts=[]
while len(facts)<16:
    f=rf()
    if f not in facts: facts.append(f)
step('facts',*[A(f) for f in facts[:8]]); step('facts2',*[A(f) for f in facts[8:]])
negs=[]
while len(negs)<6:
    f=rf()
    if f not in negs: negs.append(f)
step('negs',*[A('(#$not %s)'%f) for f in negs])
def ask(tg):
    x=rnd.choice(inds)
    step('%sp0'%tg,*[R('(%s ?X ?Y)'%p,'(?X ?Y)',0) for p in P])
    step('%sn0'%tg,*[R('(#$not (%s ?X ?Y))'%p,'(?X ?Y)',0) for p in P[:3]])
    step(tg+'h',*([R('(%s %s ?Y)'%(p,x),'?Y',1) for p in P]+[R('(%s ?Y %s)'%(p,x),'?Y',1) for p in P[:3]]+[R('(#$not (%s %s ?Y))'%(p,x),'?Y',1) for p in P[:3]]))
    step(tg+'c','(- (nart-count) *n0*)','(- (assertion-count) *a0*)')
step('n0','(progn (csetq *n0* (nart-count)) (csetq *a0* (assertion-count)) 0)')
ask('t')
for k in range(6):
    kind=rnd.choice(['unlink','link','fact','unfact','neg','unneg','prop'])
    ops=[]
    if kind=='unlink' and links:
        l=rnd.choice(links); links.remove(l); ops.append(Un(l,UV))
    elif kind=='link':
        l=newlink(); links.append(l); ops.append(A(l,UV))
    elif kind=='fact':
        for _ in range(3):
            f=rf(); facts.append(f); ops.append(A(f))
    elif kind=='unfact' and facts:
        for f in rnd.sample(facts,min(3,len(facts))): facts.remove(f); ops.append(Un(f))
    elif kind=='neg':
        for _ in range(2):
            f=rf(); negs.append(f); ops.append(A('(#$not %s)'%f))
    elif kind=='unneg' and negs:
        f=rnd.choice(negs); negs.remove(f); ops.append(Un('(#$not %s)'%f))
    elif kind=='prop':
        ops.append(A('(#$isa %s %s)'%(rnd.choice(P),rnd.choice(['#$SymmetricBinaryPredicate','#$TransitiveBinaryPredicate','#$IrreflexiveBinaryPredicate'])),UV))
    if not ops: ops=[A(rf())]
    step('c%d'%k,*ops)
    ask('s%d'%k)
step('kill',*['(cyc-kill *%s*)'%v_ for v_,_ in terms])
creates=['(csetq *%s* (cyc-create-new-ephemeral "%s"))'%t for t in terms]
body=creates+steps
open(T+name+'-steps.txt','w').write('\n'.join(body)+'\n')
hdr=['(in-package :clyc)',';; The same steps as %s-server.subl, both made from %s-steps.txt (gen/mkfuzz18.py %d). Compare the (:TAG ...) lines.'%(name,name,seed),
'(setf *inference-debug?* nil *print-circle* nil *print-pretty* nil *read-default-float-format* (quote double-float))',
"(defmacro pr (form) `(handler-case (print ,form) (error (e) (print (list :error ',(second form) (remove #\\Newline (princ-to-string e)))))))",
' '.join('(defvar *%s* nil)'%v for v,_ in terms)+' (defvar *n0* 0) (defvar *a0* 0)',
'(defun qsupa (s) (cond ((assertion-p s) (prin1-to-string (list :as (assertion-truth s) (first (gaf-formula s)) (sort (mapcar (function prin1-to-string) (rest (gaf-formula s))) (function string<))))) ((and (consp s) (consp (second s)) (member (first (second s)) (list #$negationInverse #$negationPreds))) (prin1-to-string (list (first s) (first (second s)) (sort (mapcar (function prin1-to-string) (rest (second s))) (function string<))))) (t (prin1-to-string s))))',
'(defun qsup1 (a) (prin1-to-string (list (first a) (sort (mapcar (function qsupa) (second a)) (function string<)))))',
'(defun qsup (l) (sort (mapcar (function qsup1) l) (function string<)))']
open(T+name+'-clyc.lisp','w').write('\n'.join(hdr+body)+'\n')
def srv(l):
    if not l.startswith('(pr '): return l
    inner=l[4:-1]; tg=inner.split()[1]
    return '(print (clet ((msg nil) (v nil)) (catch-error-message (msg) (csetq v %s)) (fif msg (list :error %s) v)))'%(inner,tg)
sub=['(define qsupa (s) (ret (fif (assertion-p s) (prin1-to-string (list :as (assertion-truth s) (first (gaf-formula s)) (sort (mapcar (function prin1-to-string) (rest (gaf-formula s))) (function string<)))) (fif (cand (consp s) (consp (second s)) (member (first (second s)) (list #$negationInverse #$negationPreds))) (prin1-to-string (list (first s) (first (second s)) (sort (mapcar (function prin1-to-string) (rest (second s))) (function string<)))) (prin1-to-string s)))))','(define qsup1 (a) (ret (prin1-to-string (list (first a) (sort (mapcar (function qsupa) (second a)) (function string<))))))','(define qsup (l) (ret (sort (mapcar (function qsup1) l) (function string<))))']
open(T+name+'-server.subl','w').write('\n'.join(sub+[srv(l) for l in body])+'\n(halt-cyc-image)\n')

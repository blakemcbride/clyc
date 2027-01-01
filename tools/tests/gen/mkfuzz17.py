# mkfuzz17.py SEED [NAME]: the editing functions of the API at random. Facts are
# asserted, removed, asserted again and reconsidered beside two rules through
# the variants the OpenCyc server defines and runs at once (CYC-ASSERT,
# FI-ASSERT-INT, KE-ASSERT-NOW, KE-ASSERT-WFF-NOW; CYC-UNASSERT,
# FI-UNASSERT-INT, KE-UNASSERT-NOW, KE-UNASSERT-ASSERTION-NOW,
# CYC-REMOVE-ALL-ARGUMENTS; FI-REASSERT-INT; CYC-TMS-RECONSIDER-SENTENCE;
# CYC-RECREATE), with strength and direction drawn at random, and constants
# are made, found, renamed and killed by name (FI-CREATE-INT, KE-CREATE-NOW,
# CYC-CREATE, CYC-FIND-OR-CREATE, FI-RENAME-INT, CYC-RENAME, FI-KILL-INT,
# KE-KILL-NOW). The value of every call is compared, and after each step
# every answer and the number of assertions. A plain FI- function only
# queues on the server, and it has no FI-EDIT-INT, FI-BLAST-INT, FI-FIND-INT
# or FI-GET-ERROR-INT. NAME defaults to vzSEED. [Clyc] 2027-01-01.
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
seed=int(sys.argv[1]); name=sys.argv[2] if len(sys.argv)>2 else 'vz%d'%seed
rnd=random.Random(seed)
tag='Vz%d'%seed
inds=['x%d'%k for k in range(1,6)]; MTS=['m','m2']; U=['u1','u2','u3']; B=['b1','b2']; TR=[]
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
setup=[A('(#$isa %s #$Microtheory)'%x,UV) for x in MTS]+[A('(#$genlMt m #$BaseKB)',UV),A('(#$genlMt m2 m)',UV)]
for x in inds: setup.append(A('(#$isa %s #$Individual)'%x,UV))
for u in U: setup+=[A('(#$isa %s #$UnaryPredicate)'%u,UV),A('(#$arg1Isa %s #$Thing)'%u,UV)]
for b in B: setup+=[A('(#$isa %s #$BinaryPredicate)'%b,UV),A('(#$arg1Isa %s #$Thing)'%b,UV),A('(#$arg2Isa %s #$Thing)'%b,UV)]
step('setup',*setup)
RULES=['(#$implies (u1 ?X) (u2 ?X))','(#$implies (#$and (b1 ?X ?Y) (u2 ?X)) (u3 ?Y))']
step('rules',A(RULES[0],'m','(:direction :forward)'),A(RULES[1],'m'))
step('n0','(progn (csetq *n0* (nart-count)) (csetq *a0* (assertion-count)) 0)')
new=[]       # names of constants made by name
made=0
def nm(k): return '"Clyc%sN%d"'%(tag,k)
def x():
    if new and rnd.random()<0.2: return '(find-constant %s)'%rnd.choice(new)
    return '*%s*'%rnd.choice(inds)
def mt(): return '*%s*'%rnd.choice(MTS)
def fact():
    r=rnd.random()
    if r<0.45: return '(list *%s* %s)'%(rnd.choice(U),x())
    return '(list *%s* %s %s)'%(rnd.choice(B),x(),x())
def sd(): return rnd.choice(['',' :default',' :monotonic',' :default :forward',' :default :backward',' :monotonic :forward'])
def props(): return rnd.choice(['',' (quote (:strength :monotonic))',' (quote (:direction :forward))',' (quote (:direction :backward :strength :default))'])
def C(f,args): return '(callf (quote %s) (list %s))'%(f,args)
facts=[]
def op():
    global made
    r=rnd.random()
    if r<0.36 or not facts:
        f=(fact(),mt()); facts.append(f)
        v=rnd.randrange(4)
        if v==0: return C('cyc-assert','%s %s%s'%(f[0],f[1],props()))
        if v==1: return C('fi-assert-int','%s %s%s'%(f[0],f[1],sd()))
        if v==2: return C('ke-assert-now','%s %s%s'%(f[0],f[1],sd()))
        return C('ke-assert-wff-now','%s %s%s'%(f[0],f[1],sd()))
    if r<0.58:
        f=rnd.choice(facts) if rnd.random()<0.85 else (fact(),mt())
        if f in facts: facts.remove(f)
        v=rnd.randrange(5)
        if v==0: return C('cyc-unassert','%s %s'%f)
        if v==1: return C('fi-unassert-int','%s %s'%f)
        if v==2: return C('ke-unassert-now','%s %s'%f)
        if v==3: return C('ke-unassert-assertion-now','(find-gaf %s %s)'%f)
        return C('cyc-remove-all-arguments','%s %s'%f)
    if r<0.68:
        f=rnd.choice(facts) if rnd.random()<0.8 else (fact(),mt())
        return C('fi-reassert-int','%s %s%s'%(f[0],f[1],rnd.choice([' :default :forward',' :monotonic :backward',' :default :backward'])))
    if r<0.75:
        f=rnd.choice(facts)
        if rnd.random()<0.7: return C('cyc-tms-reconsider-sentence','%s %s'%f)
        return C('cyc-recreate',x())
    if r<0.85:
        # a name that is there already only with CYC-FIND-OR-CREATE: the others
        # make a second constant whose name gets a suffix drawn at random
        if new and rnd.random()<0.3: return C('cyc-find-or-create',rnd.choice(new)+' nil')
        made+=1; n=nm(made); new.append(n)
        v=rnd.randrange(4)
        if v==0: return C('fi-create-int',n)
        if v==1: return C('ke-create-now',n)
        if v==2: return C('cyc-find-or-create',n+' nil')
        return C('cyc-create',n+' nil')
    if r<0.91:
        n=rnd.choice(new) if new and rnd.random()<0.8 else nm(99)
        return C(rnd.choice(['find-constant','constant-complete']),n)
    if r<0.96 and new:
        made+=1; n=rnd.choice(new); n2=nm(made+50)
        new.remove(n); new.append(n2)
        return C(rnd.choice(['fi-rename-int','cyc-rename']),'(find-constant %s) %s'%(n,n2))
    if new:
        n=rnd.choice(new); new.remove(n)
        return C(rnd.choice(['fi-kill-int','cyc-kill','ke-kill-now']),'(find-constant %s)'%n)
    return C('find-constant',nm(98))
QS=[('(%s ?X)'%u,'?X') for u in U]+[('(%s ?X ?Y)'%b,'(?X ?Y)') for b in B]
def ask(tg):
    step(tg+'q',*([R(q,t,1,mt_) for q,t in QS for mt_ in ['m2']]+[R(QS[0][0],QS[0][1],0,'m'),R(QS[3][0],QS[3][1],0,'m')]))
    step(tg+'n','(- (nart-count) *n0*)','(- (assertion-count) *a0*)')
for k in range(10):
    ops=[]
    for _ in range(6): ops.append(op())
    step('c%d'%k,*ops)
    ask('s%d'%k)
step('kill',*(['(callf (quote cyc-kill) (list (find-constant %s)))'%n for n in sorted(set(new))]+['(cyc-kill *%s*)'%v_ for v_,_ in terms]))
creates=['(csetq *%s* (cyc-create-new-ephemeral "%s"))'%t for t in terms]
body=creates+steps
open(T+name+'-steps.txt','w').write('\n'.join(body)+'\n')
hdr=['(in-package :clyc)',';; The same steps as %s-server.subl, both made from %s-steps.txt (gen/mkfuzz17.py %d). Compare the (:TAG ...) lines.'%(name,name,seed),
'(setf *inference-debug?* nil *print-circle* nil *print-pretty* nil *read-default-float-format* (quote double-float))',
"(defmacro pr (form) `(handler-case (print ,form) (error (e) (print (list :error ',(second form) (remove #\\Newline (princ-to-string e)))))))",
' '.join('(defvar *%s* nil)'%v for v,_ in terms)+' (defvar *n0* 0) (defvar *a0* 0)',
"(defun callf (f args) (if (fboundp f) (multiple-value-bind (v e) (ignore-errors (apply f args)) (if (and (null v) (typep e 'condition)) :error (if (listp v) (sort (mapcar (function prin1-to-string) v) (function string<)) (if (or (numberp v) (eq v t)) v (prin1-to-string v))))) :undefined))"]
sub=["(define callf (f args) (clet ((msg nil) (v nil)) (pif (fboundp f) (progn (catch-error-message (msg) (csetq v (apply f args))) (ret (fif msg :error (fif (listp v) (sort (mapcar (function prin1-to-string) v) (function string<)) (fif (cor (numberp v) (eq v t)) v (prin1-to-string v)))))) (ret :undefined))))"]
open(T+name+'-clyc.lisp','w').write('\n'.join(hdr+body)+'\n')
open(T+name+'-server.subl','w').write('\n'.join(sub)+'\n'+'\n'.join(l.replace('(pr ','(print ',1) if l.startswith('(pr ') else l for l in body)+'\n(halt-cyc-image)\n')

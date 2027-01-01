# mkfuzz11.py SEED [NAME]: the canonicalizer. Twenty sentences drawn from thirty
# shapes of the logical operators and quantifiers (disjunctive and conjunctive
# antecedents and consequents, #$equiv, #$xor, negations, #$forAll,
# #$thereExists in each place, the counting quantifiers, nested
# implications, ground disjunctions and conjunctions) are asserted one by
# one; after each, the answer and the change in the numbers of assertions,
# NARTs and constants. Then every predicate is asked, each sentence is
# asserted a second time and unasserted, with the counts again.
# NAME defaults to pzSEED. [Clyc] 2027-01-01.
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
seed=int(sys.argv[1]); name=sys.argv[2] if len(sys.argv)>2 else 'pz%d'%seed
rnd=random.Random(seed)
tag='Pz%d'%seed
inds=['x%d'%k for k in range(1,5)]; U=['u1','u2','u3']; B=['b1','b2']
terms=[(n,'Clyc'+tag+n.capitalize()) for n in ['m']+inds]+[(n,'clyc'+tag+n.capitalize()) for n in U+B]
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
setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV)]+[A('(#$isa %s #$Individual)'%x,UV) for x in inds]
for p in U: setup+=[A('(#$isa %s #$UnaryPredicate)'%p,UV),A('(#$arg1Isa %s #$Thing)'%p,UV)]
for p in B: setup+=[A('(#$isa %s #$BinaryPredicate)'%p,UV),A('(#$arg1Isa %s #$Thing)'%p,UV),A('(#$arg2Isa %s #$Thing)'%p,UV)]
step('setup',*setup)
def ru(): return rnd.choice(U)
def rb(): return rnd.choice(B)
def ri(): return rnd.choice(inds)
def ux(v='?X'): return '(%s %s)'%(ru(),v)
def bxy(a='?X',b_='?Y'): return '(%s %s %s)'%(rb(),a,b_)
shapes=[
 lambda: '(#$implies (#$and %s %s) (#$or %s %s))'%(ux(),bxy(),ux(),ux('?Y')),
 lambda: '(#$implies (#$or %s %s) %s)'%(ux(),ux(),ux()),
 lambda: '(#$implies %s (#$and %s %s))'%(bxy(),ux(),ux('?Y')),
 lambda: '(#$equiv %s %s)'%(ux(),ux()),
 lambda: '(#$xor %s %s)'%(ux(),ux()),
 lambda: '(#$not (#$and %s %s))'%(ux(),ux()),
 lambda: '(#$forAll ?X (#$implies %s %s))'%(ux(),ux()),
 lambda: '(#$implies %s (#$thereExists ?Y %s))'%(ux(),bxy()),
 lambda: '(#$thereExists ?X (#$and %s %s))'%(ux(),bxy('?X',ri())),
 lambda: '(#$implies (#$and %s (#$not %s)) %s)'%(ux(),ux(),ux()),
 lambda: '(#$or (%s %s) (%s %s))'%(ru(),ri(),ru(),ri()),
 lambda: '(#$and (%s %s) (%s %s %s))'%(ru(),ri(),rb(),ri(),ri()),
 lambda: '(#$implies (#$thereExists ?Y %s) %s)'%(bxy(),ux()),
 lambda: '(#$implies %s (#$forAll ?Y (#$implies %s %s)))'%(ux(),bxy(),ux('?Y')),
 lambda: '(#$implies %s (#$thereExistExactly 1 ?Y %s))'%(ux(),bxy()),
 lambda: '(#$implies %s (#$thereExistAtLeast 2 ?Y %s))'%(ux(),bxy()),
 lambda: '(#$implies %s (#$thereExistAtMost 1 ?Y %s))'%(ux(),bxy()),
 lambda: '(#$implies %s (#$implies %s %s))'%(ux(),bxy(),ux('?Y')),
 lambda: '(#$implies (#$not %s) %s)'%(ux(),ux()),
 lambda: '(#$not (%s %s))'%(ru(),ri()),
 lambda: '(#$not (#$or %s %s))'%('(%s %s)'%(ru(),ri()),'(%s %s %s)'%(rb(),ri(),ri())),
 lambda: '(#$implies (#$and %s %s) %s)'%(bxy(),bxy('?Y','?Z'),bxy('?X','?Z')),
 lambda: '(#$forAll ?X (#$thereExists ?Y (#$implies %s %s)))'%(ux(),bxy()),
 lambda: '(#$thereExists ?X (#$forAll ?Y (#$implies %s %s)))'%(ux('?Y'),bxy('?Y','?X')),
 lambda: '(#$implies (#$forAll ?Y (#$implies %s %s)) %s)'%(bxy(),ux('?Y'),ux()),
 lambda: '(#$or (#$not %s) %s %s)'%(ux(),ux(),bxy('?X',ri())),
 lambda: '(#$implies (#$equiv %s %s) %s)'%(ux(),ux(),ux()),
 lambda: '(#$implies %s (#$not %s))'%(ux(),bxy('?X',ri())),
 lambda: '(#$implies (#$and %s (#$different ?X ?Y) %s) %s)'%(ux(),ux('?Y'),bxy()),
 lambda: '(#$thereExists ?X (#$thereExists ?Y (#$and %s %s)))'%(bxy(),ux('?Y')),
]
sens=[]
while len(sens)<20:
    x=rnd.choice(shapes)()
    if x not in sens: sens.append(x)
facts=[]
while len(facts)<8:
    f=('(%s %s)'%(ru(),ri())) if rnd.random()<0.5 else ('(%s %s %s)'%(rb(),ri(),ri()))
    if f not in facts: facts.append(f)
step('facts',*[A(f) for f in facts])
CNT='(list (- (assertion-count) *a0*) (- (nart-count) *n0*) (- (constant-count) *c0*))'
step('n0','(progn (csetq *n0* (nart-count)) (csetq *a0* (assertion-count)) (csetq *c0* (constant-count)) 0)')
for i,x in enumerate(sens):
    step('a%02d'%i,A(x),CNT)
QS=[('(%s ?X)'%p,'?X') for p in U]+[('(%s ?X ?Y)'%p,'(?X ?Y)') for p in B]+[('(#$not (%s ?X))'%p,'?X') for p in U]
def flt(f): return '(skf-split %s)'%f   # (number of answers with a skolem term, the other answers)
for dd in (0,1):
    step('q%d'%dd,*[flt(R(q,t,dd)) for q,t in QS])
step('again',*([A(x) for x in sens[:10]]+[CNT]))
for i,x in enumerate(sens):
    step('u%02d'%i,Un(x),CNT)
step('kill',*['(cyc-kill *%s*)'%v_ for v_,_ in terms])
creates=['(csetq *%s* (cyc-create-new-ephemeral "%s"))'%t for t in terms]
body=creates+steps
open(T+name+'-steps.txt','w').write('\n'.join(body)+'\n')
hdr=['(in-package :clyc)',';; The same steps as %s-server.subl, both made from %s-steps.txt (gen/mkfuzz11.py %d). Compare the (:TAG ...) lines.'%(name,name,seed),
'(setf *inference-debug?* nil *print-circle* nil *print-pretty* nil *read-default-float-format* (quote double-float))',
"(defmacro pr (form) `(handler-case (print ,form) (error (e) (print (list :error ',(second form) (remove #\\Newline (princ-to-string e)))))))",
' '.join('(defvar *%s* nil)'%v for v,_ in terms)+' (defvar *n0* 0) (defvar *a0* 0) (defvar *c0* 0)',
'(defun has-skf (s) (search "SKF" s)) (defun skf-split (l) (let ((rest (remove-if (function has-skf) l))) (list (- (length l) (length rest)) rest)))']
open(T+name+'-clyc.lisp','w').write('\n'.join(hdr+body)+'\n')
def srv(l):
    # an error in a step is caught, so that the server does not stop in its debugger
    if not l.startswith('(pr '): return l
    inner=l[4:-1]; tg=inner.split()[1]
    return '(print (clet ((msg nil) (v nil)) (catch-error-message (msg) (csetq v %s)) (fif msg (list :error %s) v)))'%(inner,tg)
open(T+name+'-server.subl','w').write('(define has-skf (s) (ret (search "SKF" s)))\n(define skf-split (l) (clet ((rest (remove-if (function has-skf) l))) (ret (list (- (length l) (length rest)) rest))))\n'+'\n'.join(srv(l) for l in body)+'\n(halt-cyc-image)\n')

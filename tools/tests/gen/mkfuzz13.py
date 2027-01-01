# mkfuzz13.py SEED [NAME]: query properties. The rules and facts of mkfuzz.py, and
# forty questions each asked with a random set of query properties (the
# return form, :max-number, :max-transformation-depth, :result-uniqueness,
# :answer-language, :transformation-allowed?, :productivity-limit,
# :allow-indeterminate-results?, :compute-answer-justifications?,
# :negation-by-failure? and more; not :cache-inference-results?, which changes the KB); both values of
# new-cyc-query are compared (answers and halt reason).
# NAME defaults to rzSEED. [Clyc] 2027-01-01.
# mkfuzz.py SEED [NAME]: a scenario drawn at random from rule shapes that mix
# features (unknownSentence, bounded existentials, a reifiable function in a
# conclusion, different, disjunction, genlPreds, forward rules, exceptions),
# with random facts, asked in full at depths 0 to 2 in three states with the
# numbers of new NARTs and assertions. Writes NAME-steps.txt, NAME-clyc.lisp
# and NAME-server.subl (NAME defaults to fzSEED). [Clyc] 2027-01-01.
import re,sys,random
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
seed=int(sys.argv[1]); name=sys.argv[2] if len(sys.argv)>2 else 'rz%d'%seed
rnd=random.Random(seed)
tag='Rz%d'%seed
inds=['x%d'%k for k in range(1,7)]; U=['u%d'%k for k in range(1,6)]; B=['b%d'%k for k in range(1,6)]
terms=[(n,'Clyc'+tag+n.capitalize()) for n in ['m','ca','cb','f']+inds]+[(n,'clyc'+tag+n.capitalize()) for n in U+B]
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
setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa ca #$Collection)',UV),A('(#$isa cb #$Collection)',UV),A('(#$genls ca #$Individual)',UV),A('(#$genls cb ca)',UV)]
for u in U: setup+=[A('(#$isa %s #$UnaryPredicate)'%u,UV),A('(#$arg1Isa %s #$Thing)'%u,UV)]
for b in B: setup+=[A('(#$isa %s #$BinaryPredicate)'%b,UV),A('(#$arg1Isa %s #$Thing)'%b,UV),A('(#$arg2Isa %s #$Thing)'%b,UV)]
setup+=[A('(#$isa f #$UnaryFunction)',UV),A('(#$isa f #$ReifiableFunction)',UV),A('(#$arg1Isa f #$Thing)',UV),A('(#$resultIsa f ca)',UV)]
for k,x in enumerate(inds): setup.append(A('(#$isa %s %s)'%(x,'cb' if k%3==0 else 'ca'),UV))
if rnd.random()<0.5: setup.append(A('(#$genlPreds %s %s)'%tuple(rnd.sample(B,2)),UV))
if rnd.random()<0.3: setup.append(A('(#$isa %s #$SymmetricBinaryPredicate)'%rnd.choice(B),UV)) if False else None
step('setup',*[s for s in setup if s])
def u(): return rnd.choice(U)
def b(): return rnd.choice(B)
shapes=[
 lambda: '(#$implies (#$and (%s ?X ?Y) (%s ?Y)) (%s ?X))'%(b(),u(),u()),
 lambda: '(#$implies (#$and (%s ?X) (#$unknownSentence (%s ?X))) (%s ?X))'%(u(),u(),u()),
 lambda: '(#$implies (#$and (%s ?X ?Y) (%s ?Y ?Z)) (%s ?X ?Z))'%(b(),b(),b()),
 lambda: '(#$implies (#$and (%s ?X) (#$unknownSentence (#$thereExists ?Y (%s ?X ?Y)))) (%s ?X))'%(u(),b(),u()),
 lambda: '(#$implies (%s ?X) (%s ?X (f ?X)))'%(u(),b()),
 lambda: '(#$implies (#$and (%s ?X ?Y) (#$different ?X ?Y)) (%s ?Y ?X))'%(b(),b()),
 lambda: '(#$implies (#$and (#$isa ?X ca) (#$thereExistAtLeast 2 ?Y (%s ?X ?Y))) (%s ?X))'%(b(),u()),
 lambda: '(#$implies (#$or (%s ?X) (%s ?X)) (%s ?X))'%(u(),u(),u()),
 lambda: '(#$implies (#$and (%s ?X ?Y) (#$isa ?Y cb)) (%s ?X))'%(b(),u()),
 lambda: '(#$implies (#$and (%s ?X) (%s ?X ?Y)) (%s ?Y))'%(u(),b(),u()),
 lambda: '(#$implies (#$and (%s ?X) (#$trueSentence (#$thereExists ?Y (%s ?Y ?X)))) (%s ?X))'%(u(),b(),u()),
 lambda: '(#$implies (#$and (%s ?X ?Y) (#$unknownSentence (%s ?Y ?X))) (%s ?X ?Y))'%(b(),b(),b()),
 lambda: '(#$implies (#$and (#$isa ?X cb) (%s ?X)) (%s ?X ?X))'%(u(),b()),
 lambda: '(#$implies (#$and (%s ?X ?Y) (%s ?X)) (%s ?Y))'%(b(),u(),u()),
]
rules=[]; seen=set(); fcount=0
while len(rules)<9:
    k=rnd.randrange(len(shapes))
    if k==4:
        if fcount: continue
        fcount=1
    r=shapes[k]()
    if r in seen: continue
    seen.add(r); rules.append((r,FW if rnd.random()<0.25 and k not in (4,) else ''))
step('rules',*[A(r,'m',p) for r,p in rules])
exc=[]
for r,p in rules:
    if '?X' in r and rnd.random()<0.2 and len(exc)<2:
        exc.append(A('(#$exceptWhen (%s ?X) %s)'%(u(),r)))
if exc: step('exc',*exc)
facts=set()
while len(facts)<9: facts.add('(%s %s)'%(u(),rnd.choice(inds)))
bf=set()
while len(bf)<10:
    x,y=rnd.choice(inds),rnd.choice(inds)
    bf.add('(%s %s %s)'%(b(),x,y))
facts=sorted(facts)+sorted(bf)
rnd.shuffle(facts)
step('facts',*[A(x) for x in facts])
QS=[('(%s ?X)'%x,['?X']) for x in U]+[('(%s ?X ?Y)'%x,['?X','?Y']) for x in B]+[('(#$and (%s ?X) (%s ?X ?Y))'%(U[0],B[0]),['?X','?Y']),('(#$and (%s ?X ?Y) (%s ?Y))'%(B[1],U[1]),['?X','?Y']),('(#$and (%s ?X) (#$unknownSentence (%s ?X)))'%(U[1],U[2]),['?X']),('(#$or (%s ?X) (%s ?X))'%(U[0],U[2]),['?X']),('(%s %s ?Y)'%(B[0],inds[0]),['?Y']),('(%s %s)'%(U[0],inds[1]),[]),('(#$thereExists ?Y (%s ?X ?Y))'%B[1],['?X'])]
def props(vs):
    p=[':max-time 10',':max-transformation-depth %d'%rnd.choice([0,1,1,2])]
    sortable=True; maxn=False
    r=rnd.random()
    if r<0.45 and vs: p.append(':return (:template %s)'%(vs[0] if len(vs)==1 else '(%s)'%' '.join(vs)))
    elif r<0.6: p.append(':return :bindings')
    elif r<0.7 and vs: p.append(':return (:template (#$TheList %s))'%' '.join(vs))
    elif r<0.8: p.append(':return :bindings-and-hypothetical-bindings')
    opts=[(':max-number %d'%rnd.choice([1,2,3]),'maxn'),(':result-uniqueness :bindings',''),(':result-uniqueness :proof','proof'),(':answer-language :hl',''),(':answer-language :el',''),
          (':transformation-allowed? nil',''),(':productivity-limit %d'%rnd.choice([10,1000,200000]),''),(':allow-indeterminate-results? nil',''),(':allow-indeterminate-results? t',''),
          (':compute-answer-justifications? nil',''),(':negation-by-failure? t',''),(':max-proof-depth %d'%rnd.choice([1,3,10]),''),
          (':removal-backtracking-productivity-limit %d'%rnd.choice([1,200]),''),(':new-terms-allowed? nil',''),
          (':min-rule-utility %d'%rnd.choice([-100,0,50]),''),(':probably-approximately-done 1.0',''),(':disjunction-free-el-vars-policy :compute-intersection',''),
          (':intermediate-step-validation-level :none',''),(':intermediate-step-validation-level :all',''),(':browsable? t',''),(':continuable? t',''),(':allow-abnormality-checking? nil',''),
          (':max-problem-count %d'%rnd.choice([5,1000]),''),(':equality-reasoning-method :czer-equal',''),(':evaluate-subl-allowed? nil',''),(':rewrite-allowed? t',''),(':abduction-allowed? nil','')]
    for o,flag in rnd.sample(opts,rnd.choice([1,2,2,3])):
        key=o.split()[0]
        if any(x.startswith(key+' ') for x in p): continue
        p.append(o)
        if flag=='maxn': maxn=True
    return '(%s)'%' '.join(p),maxn
def Q(q,vs):
    pr,maxn=props(vs)
    f='(multiple-value-list (new-cyc-query %s *m* (quote %s)))'%(S(q),pr.replace('#$TheList','#$TheList'))
    # answers in a steady order: sorted printed forms; with :max-number only how many
    if maxn: return '(qnum %s)'%f
    if ':bindings-and-hypothetical-bindings' in pr: return '(qpair %s)'%f
    return '(qsort %s)'%f
step('n0','(progn (csetq *n0* (nart-count)) (csetq *a0* (assertion-count)) 0)')
for i in range(8):
    fs=[]
    for _ in range(5):
        q,vs=rnd.choice(QS); fs.append(Q(q,vs))
    step('q%d'%i,*fs)
step('n','(- (nart-count) *n0*)','(- (assertion-count) *a0*)')
step('kill',*['(cyc-kill *%s*)'%v_ for v_,_ in terms])
creates=['(csetq *%s* (cyc-create-new-ephemeral "%s"))'%t for t in terms]
body=creates+steps
open(T+name+'-steps.txt','w').write('\n'.join(body)+'\n')
hdr=['(in-package :clyc)',';; The same steps as %s-server.subl, both made from %s-steps.txt (gen/mkfuzz13.py %d). Compare the (:TAG ...) lines.'%(name,name,seed),
'(setf *inference-debug?* nil *print-circle* nil *print-pretty* nil *read-default-float-format* (quote double-float))',
"(defmacro pr (form) `(handler-case (print ,form) (error (e) (print (list :error ',(second form) (remove #\\Newline (princ-to-string e)))))))",
' '.join('(defvar *%s* nil)'%v for v,_ in terms)+' (defvar *n0* 0) (defvar *a0* 0)',
'(defun qsort (l) (list (if (listp (first l)) (sort (mapcar (function prin1-to-string) (first l)) (function string<)) (first l)) (second l)))',
'(defun qpair (l) (list (if (and (listp (first l)) (listp (first (first l)))) (list (sort (mapcar (function prin1-to-string) (first (first l))) (function string<)) (second (first l))) (first l)) (second l)))',
'(defun qnum (l) (list (if (listp (first l)) (length (first l)) (first l)) (second l)))']
open(T+name+'-clyc.lisp','w').write('\n'.join(hdr+body)+'\n')
def srv(l):
    if not l.startswith('(pr '): return l
    inner=l[4:-1]; tg=inner.split()[1]
    return '(print (clet ((msg nil) (v nil)) (catch-error-message (msg) (csetq v %s)) (fif msg (list :error %s) v)))'%(inner,tg)
sub=['(define qpair (l) (ret (list (fif (cand (listp (first l)) (listp (first (first l)))) (list (sort (mapcar (function prin1-to-string) (first (first l))) (function string<)) (second (first l))) (first l)) (second l))))','(define qsort (l) (ret (list (fif (listp (first l)) (sort (mapcar (function prin1-to-string) (first l)) (function string<)) (first l)) (second l))))','(define qnum (l) (ret (list (fif (listp (first l)) (length (first l)) (first l)) (second l))))']
open(T+name+'-server.subl','w').write('\n'.join(sub+[srv(l) for l in body])+'\n(halt-cyc-image)\n')

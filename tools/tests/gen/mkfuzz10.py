# mkfuzz10.py SEED [NAME]: arithmetic and comparison. Six individuals with two
# numeric predicates (integers and a few decimals), forty questions drawn from
# thirty shapes (#$evaluate with #$PlusFn, #$TimesFn, #$DifferenceFn,
# #$QuotientFn, #$ModuloFn, #$AbsoluteValueFn, #$Maximum, #$Minimum, the
# rounding functions, nested; #$greaterThan and its kin between facts and
# numbers; #$different, #$equals, #$numericallyEquals, #$elementOf a #$TheSet,
# #$integerBetween; under #$thereExists and #$unknownSentence), four rules with
# arithmetic, then the same questions again after a change of the facts.
# NAME defaults to ozSEED. [Clyc] 2027-01-01.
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
seed=int(sys.argv[1]); name=sys.argv[2] if len(sys.argv)>2 else 'oz%d'%seed
rnd=random.Random(seed)
tag='Oz%d'%seed
inds=['x%d'%k for k in range(1,7)]
terms=[(n,'Clyc'+tag+n.capitalize()) for n in ['m']+inds]+[(n,'clyc'+tag+n.capitalize()) for n in ['n1','n2','u1','b1']]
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
setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV)]+[A('(#$isa %s #$Individual)'%x,UV) for x in inds]
for p in ('n1','n2'): setup+=[A('(#$isa %s #$BinaryPredicate)'%p,UV),A('(#$arg1Isa %s #$Individual)'%p,UV),A('(#$arg2Isa %s #$RealNumber)'%p,UV)]
setup+=[A('(#$isa u1 #$UnaryPredicate)',UV),A('(#$arg1Isa u1 #$Individual)',UV),A('(#$isa b1 #$BinaryPredicate)',UV),A('(#$arg1Isa b1 #$Individual)',UV),A('(#$arg2Isa b1 #$Thing)',UV)]
step('setup',*setup)
def num(): return rnd.choice(['0','1','2','3','5','7','10','12','-4','100','2.5','0.5','-1.5'])
def k(): return rnd.choice(['0','1','2','3','5','7','10','2.5','-1'])
facts=[]
for x in inds:
    facts.append('(n1 %s %s)'%(x,num()))
    if rnd.random()<0.8: facts.append('(n2 %s %s)'%(x,num()))
    if rnd.random()<0.3: facts.append('(n1 %s %s)'%(x,num()))
step('facts',*[A(f) for f in facts])
cmps=['#$greaterThan','#$lessThan','#$greaterThanOrEqualTo','#$lessThanOrEqualTo']
fn2=['#$PlusFn','#$TimesFn','#$DifferenceFn','#$QuotientFn','#$Maximum','#$Minimum']
fn1=['#$AbsoluteValueFn','#$RoundUpFn','#$RoundDownFn','#$RoundClosestFn','#$SquaredFn']
def rc(): return rnd.choice(cmps)
shapes=[
 lambda: ('(#$and (n1 ?X ?N) (%s ?N %s))'%(rc(),k()),'(?X ?N)'),
 lambda: ('(#$and (n1 ?X ?N) (%s %s ?N))'%(rc(),k()),'(?X ?N)'),
 lambda: ('(#$and (n1 ?X ?N) (n2 ?X ?M) (#$evaluate ?S (%s ?N ?M)))'%rnd.choice(fn2),'(?X ?S)'),
 lambda: ('(#$and (n1 ?X ?N) (#$evaluate ?S (%s ?N %s)))'%(rnd.choice(fn2),k()),'(?X ?S)'),
 lambda: ('(#$and (n1 ?X ?N) (#$evaluate ?S (%s %s ?N)))'%(rnd.choice(fn2),k()),'(?X ?S)'),
 lambda: ('(#$and (n1 ?X ?N) (#$evaluate ?S (%s ?N)))'%rnd.choice(fn1),'(?X ?S)'),
 lambda: ('(#$and (n1 ?X ?N) (n1 ?Y ?M) (%s ?N ?M))'%rc(),'(?X ?Y)'),
 lambda: ('(#$and (n1 ?X ?N) (n2 ?X ?M) (%s ?N ?M))'%rc(),'?X'),
 lambda: ('(#$and (n1 ?X ?N) (#$different ?N %s))'%k(),'(?X ?N)'),
 lambda: ('(#$and (n1 ?X ?N) (#$equals ?N %s))'%k(),'(?X ?N)'),
 lambda: ('(#$and (n1 ?X ?N) (#$numericallyEquals ?N %s))'%k(),'(?X ?N)'),
 lambda: ('(#$and (n1 ?X ?N) (#$elementOf ?N (#$TheSet %s %s %s)))'%(k(),k(),num()),'(?X ?N)'),
 lambda: ('(#$and (n1 ?X ?N) (#$integerBetween %s ?N %s))'%(rnd.choice(['0','1','2']),rnd.choice(['5','7','10'])),'(?X ?N)'),
 lambda: ('(#$and (n1 ?X ?N) (#$evaluate ?S (#$PlusFn (#$TimesFn ?N %s) %s)) (%s ?S %s))'%(k(),k(),rc(),k()),'(?X ?S)'),
 lambda: ('(#$and (n1 ?X ?N) (#$evaluate ?S (#$ModuloFn ?N %s)))'%rnd.choice(['2','3','5']),'(?X ?S)'),
 lambda: ('(#$evaluate ?S (%s %s (%s %s %s)))'%(rnd.choice(fn2),num(),rnd.choice(fn2),num(),k()),'?S'),
 lambda: ('(#$evaluate ?S (%s (%s %s %s)))'%(rnd.choice(fn1),rnd.choice(fn2),num(),num()),'?S'),
 lambda: ('(%s (%s %s %s) %s)'%(rc(),rnd.choice(fn2[:3]),num(),num(),k()),'#$True'),
 lambda: ('(#$thereExists ?N (#$and (n1 ?X ?N) (%s ?N %s)))'%(rc(),k()),'?X'),
 lambda: ('(#$and (n1 ?X ?N) (#$unknownSentence (%s ?N %s)))'%(rc(),k()),'(?X ?N)'),
 lambda: ('(#$and (n1 ?X ?N) (#$unknownSentence (n2 ?X ?M)))','?X'),
 lambda: ('(#$and (n1 ?X ?N) (#$not (%s ?N %s)))'%(rc(),k()),'(?X ?N)'),
 lambda: ('(#$and (n1 ?X ?N) (#$not (#$equals ?N %s)))'%k(),'(?X ?N)'),
 lambda: ('(#$numericallyEquals (#$PlusFn %s %s) %s)'%(k(),k(),k()),'#$True'),
 lambda: ('(#$and (n1 ?X ?N) (n2 ?Y ?N))','(?X ?Y ?N)'),
 lambda: ('(#$and (n1 ?X ?N) (#$evaluate ?N (#$PlusFn %s %s)))'%(k(),k()),'?X'),
 lambda: ('(#$and (n1 ?X ?N) (n2 ?X ?M) (#$evaluate ?S (#$QuotientFn ?N ?M)) (#$greaterThan ?S %s))'%k(),'(?X ?S)'),
 lambda: ('(#$different %s %s)'%(num(),num()),'#$True'),
 lambda: ('(#$and (n1 ?X ?N) (#$or (%s ?N %s) (%s ?N %s)))'%(rc(),k(),rc(),k()),'(?X ?N)'),
 lambda: ('(u1 ?X)','?X'), lambda: ('(b1 ?X ?Y)','(?X ?Y)'),
]
rules=[
 ('(#$implies (#$and (n1 ?X ?N) (#$greaterThan ?N %s)) (u1 ?X))'%k(),''),
 ('(#$implies (#$and (n1 ?X ?N) (n2 ?X ?M) (#$evaluate ?S (#$PlusFn ?N ?M))) (b1 ?X ?S))',rnd.choice(['',FW])),
 ('(#$implies (#$and (n2 ?X ?N) (#$evaluate ?S (#$TimesFn ?N %s))) (b1 ?X ?S))'%k(),rnd.choice(['',FW])),
 ('(#$implies (#$and (n1 ?X ?N) (n1 ?Y ?M) (#$lessThan ?N ?M)) (b1 ?X ?Y))',''),
]
step('rules',*[A(r,'m',p) for r,p in rules])
qs=[]
while len(qs)<40:
    q=rnd.choice(shapes)()
    if q not in qs: qs.append(q)
def ask(tg):
    for i in range(0,40,5):
        step('%s%d'%(tg,i//5),*[R(q,t,1) for q,t in qs[i:i+5]])
ask('t')
ch=[]
for f in rnd.sample(facts,3): ch.append(Un(f))
for _ in range(3): ch.append(A('(%s %s %s)'%(rnd.choice(['n1','n2']),rnd.choice(inds),num())))
step('c1',*ch)
ask('s')
step('kill',*['(cyc-kill *%s*)'%v_ for v_,_ in terms])
creates=['(csetq *%s* (cyc-create-new-ephemeral "%s"))'%t for t in terms]
body=creates+steps
open(T+name+'-steps.txt','w').write('\n'.join(body)+'\n')
hdr=['(in-package :clyc)',';; The same steps as %s-server.subl, both made from %s-steps.txt (gen/mkfuzz10.py %d). Compare the (:TAG ...) lines.'%(name,name,seed),
'(setf *inference-debug?* nil *print-circle* nil *print-pretty* nil *read-default-float-format* (quote double-float))',
"(defmacro pr (form) `(handler-case (print ,form) (error (e) (print (list :error ',(second form) (remove #\\Newline (princ-to-string e)))))))",
' '.join('(defvar *%s* nil)'%v for v,_ in terms)+' (defvar *n0* 0) (defvar *a0* 0) (defvar *c0* 0)']
open(T+name+'-clyc.lisp','w').write('\n'.join(hdr+body)+'\n')
def srv(l):
    # an error in a step is caught, so that the server does not stop in its debugger
    if not l.startswith('(pr '): return l
    inner=l[4:-1]; tg=inner.split()[1]
    return '(print (clet ((msg nil) (v nil)) (catch-error-message (msg) (csetq v %s)) (fif msg (list :error %s) v)))'%(inner,tg)
open(T+name+'-server.subl','w').write('\n'.join(srv(l) for l in body)+'\n(halt-cyc-image)\n')

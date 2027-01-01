# mkfuzz15.py SEED [NAME]: sets and collection functions. Four collections
# (some under others, some disjoint), six individuals spread over them, a
# binary predicate with facts, and forty questions from thirty shapes:
# #$elementOf with #$TheSet and #$TheSetOf, #$subsetOf, #$isa and #$genls of
# #$CollectionUnionFn, #$CollectionIntersectionFn, #$CollectionIntersection2Fn,
# #$CollectionDifferenceFn, the #$SubcollectionOfWithRelation... functions and
# #$TheCollectionOf, #$different and #$equals, #$cardinality,
# #$extentCardinality, #$memberOfList, list and set functions, joins of these.
# Asked at depths 0 and 1. NAME defaults to tzSEED. [Clyc] 2027-01-01.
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
seed=int(sys.argv[1]); name=sys.argv[2] if len(sys.argv)>2 else 'tz%d'%seed
rnd=random.Random(seed)
tag='Tz%d'%seed
inds=['x%d'%k for k in range(1,7)]
cols=['ca','cb','cc','cd']
terms=[(n,'Clyc'+tag+n.capitalize()) for n in ['m']+cols+inds]+[('p','clyc'+tag+'P')]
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
for c_ in cols: setup+=[A('(#$isa %s #$Collection)'%c_,UV),A('(#$genls %s #$Individual)'%c_,UV)]
r=rnd.random()
if r<0.5: setup.append(A('(#$genls cb ca)',UV))
if rnd.random()<0.5: setup.append(A('(#$genls cd cc)',UV))
if rnd.random()<0.5: setup.append(A('(#$disjointWith ca cc)',UV))
for x in inds:
    for c_ in rnd.sample(cols,rnd.choice([1,1,2])): setup.append(A('(#$isa %s %s)'%(x,c_),UV))
setup+=[A('(#$isa p #$BinaryPredicate)',UV),A('(#$arg1Isa p #$Thing)',UV),A('(#$arg2Isa p #$Thing)',UV)]
step('setup',*setup)
facts=set()
while len(facts)<7: facts.add('(p %s %s)'%tuple(rnd.sample(inds,2)))
step('facts',*[A(f) for f in sorted(facts)])
def x(): return rnd.choice(inds)
def col(): return rnd.choice(cols)
def two(): return tuple(rnd.sample(cols,2))
def st(n=None):
    n=n or rnd.choice([1,2,3]); return '(#$TheSet %s)'%' '.join(rnd.sample(inds,n))
def cf():
    a_,b_=two(); r=rnd.random()
    if r<0.25: return '(#$CollectionUnionFn (#$TheSet %s %s))'%(a_,b_)
    if r<0.5: return '(#$CollectionIntersectionFn (#$TheSet %s %s))'%(a_,b_)
    if r<0.75: return '(#$CollectionIntersection2Fn %s %s)'%(a_,b_)
    return '(#$CollectionDifferenceFn %s %s)'%(a_,b_)
def sub():
    r=rnd.random()
    if r<0.4: return '(#$SubcollectionOfWithRelationToFn %s p %s)'%(col(),x())
    if r<0.8: return '(#$SubcollectionOfWithRelationFromFn %s p %s)'%(col(),x())
    return '(#$SubcollectionOfWithRelationToTypeFn %s p %s)'%(col(),col())
shapes=[
 lambda: ('(#$elementOf ?X %s)'%st(),'?X'),
 lambda: ('(#$elementOf %s %s)'%(x(),st()),'#$True'),
 lambda: ('(#$elementOf ?X (#$TheSetOf ?Y (#$isa ?Y %s)))'%col(),'?X'),
 lambda: ('(#$elementOf %s (#$TheSetOf ?Y (p %s ?Y)))'%(x(),x()),'#$True'),
 lambda: ('(#$elementOf ?X (#$TheSetOf ?Y (#$and (#$isa ?Y %s) (p ?Y ?Z))))'%col(),'?X'),
 lambda: ('(#$subsetOf %s %s)'%(st(),st(3)),'#$True'),
 lambda: ('(#$subsetOf %s %s)'%two(),'#$True'),
 lambda: ('(#$subsetOf %s %s)'%(st(),col()),'#$True'),
 lambda: ('(#$isa ?X %s)'%cf(),'?X'),
 lambda: ('(#$isa %s %s)'%(x(),cf()),'#$True'),
 # among the named collections only: the term itself comes back with its arguments in the order of their
 # GUIDs, which are drawn anew on each system
 lambda: ('(#$and (#$elementOf ?C (#$TheSet ca cb cc cd #$Individual #$Collection)) (#$genls %s ?C))'%cf(),'?C'),
 lambda: ('(#$genls %s %s)'%(cf(),col()),'#$True'),
 lambda: ('(#$genls %s %s)'%(col(),cf()),'#$True'),
 lambda: ('(#$isa ?X %s)'%sub(),'?X'),
 lambda: ('(#$isa %s %s)'%(x(),sub()),'#$True'),
 lambda: ('(#$isa ?X (#$TheCollectionOf ?Y (p ?Y %s)))'%x(),'?X'),
 lambda: ('(#$different %s %s)'%(x(),x()),'#$True'),
 lambda: ('(#$different %s %s %s)'%(x(),x(),x()),'#$True'),
 lambda: ('(#$equals %s %s)'%(x(),x()),'#$True'),
 lambda: ('(#$equals ?X %s)'%x(),'?X'),
 lambda: ('(#$equals %s %s)'%(st(2),st(2)),'#$True'),
 lambda: ('(#$cardinality %s ?N)'%st(),'?N'),
 lambda: ('(#$extentCardinality %s ?N)'%col(),'?N'),
 lambda: ('(#$memberOfList ?X (#$TheList %s %s))'%(x(),x()),'?X'),
 lambda: ('(#$evaluate ?N (#$LengthOfListFn (#$TheList %s %s %s)))'%(x(),x(),x()),'?N'),
 lambda: ('(#$evaluate ?N (#$Maximum (#$TheSet %d %d %d)))'%(rnd.randint(1,9),rnd.randint(1,9),rnd.randint(1,9)),'?N'),
 lambda: ('(#$and (#$isa ?X %s) (#$elementOf ?X %s))'%(col(),st(3)),'?X'),
 lambda: ('(#$and (#$elementOf ?X %s) (#$different ?X %s))'%(st(3),x()),'?X'),
 lambda: ('(#$and (#$isa ?X %s) (#$unknownSentence (#$isa ?X %s)))'%two(),'?X'),
 lambda: ('(#$and (#$elementOf ?X %s) (p ?X ?Y))'%st(3),'(?X ?Y)'),
 lambda: ('(#$disjointWith %s %s)'%two(),'#$True'),
 lambda: ('(#$not (#$elementOf %s %s))'%(x(),st()),'#$True'),
 lambda: ('(#$not (#$isa %s %s))'%(x(),cf()),'#$True'),
]
qs=[]
while len(qs)<40:
    q=rnd.choice(shapes)()
    if q not in qs: qs.append(q)
def ask(tg,dd,l):
    for i in range(0,len(l),5):
        step('%s%d'%(tg,i//5),*[R(q,t,dd) for q,t in l[i:i+5]])
ask('t',0,qs); ask('s',1,qs)
step('kill',*['(cyc-kill *%s*)'%v_ for v_,_ in terms])
creates=['(csetq *%s* (cyc-create-new-ephemeral "%s"))'%t for t in terms]
body=creates+steps
open(T+name+'-steps.txt','w').write('\n'.join(body)+'\n')
hdr=['(in-package :clyc)',';; The same steps as %s-server.subl, both made from %s-steps.txt (gen/mkfuzz15.py %d). Compare the (:TAG ...) lines.'%(name,name,seed),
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

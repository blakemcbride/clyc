# mkfuzz14.py SEED [NAME]: dates and time. Six events with #$startingDate and
# #$endingDate facts (years and months), some with #$dateOfEvent, three
# temporal relations asserted between events, and forty questions drawn
# from twenty-five shapes (#$laterThan and the duration functions between
# dates, #$temporallySubsumes, #$temporallyIntersects, #$temporallyDisjoint,
# #$startsAfterEndingOf and kin between events and between dates, the
# parts of a date, #$TimeElapsedFn, #$DateAfterFn), asked at depths 0 and 1.
# NAME defaults to szSEED. [Clyc] 2027-01-01.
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
seed=int(sys.argv[1]); name=sys.argv[2] if len(sys.argv)>2 else 'sz%d'%seed
rnd=random.Random(seed)
tag='Sz%d'%seed
inds=['e%d'%k for k in range(1,7)]
terms=[(n,'Clyc'+tag+n.capitalize()) for n in ['m']+inds]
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
setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV)]+[A('(#$isa %s #$Event)'%x,UV) for x in inds]
step('setup',*setup)
MON=['#$January','#$February','#$March','#$December']
def date(lo=1990,hi=2005):
    y=rnd.randint(lo,hi); r=rnd.random()
    if r<0.35: return '(#$YearFn %d)'%y
    m_=rnd.choice(MON)
    # no #$DayFn: the server's test for (#$IntegerFromToFn 1 31) is wrong and it refuses every day (notes/kb-editing.md)
    return '(#$MonthFn %s (#$YearFn %d))'%(m_,y)
facts=[]
for x in inds:
    r=rnd.random()
    if r<0.7:
        facts.append('(#$startingDate %s %s)'%(x,date(1990,1997)))
        if rnd.random()<0.8: facts.append('(#$endingDate %s %s)'%(x,date(1998,2005)))
    else:
        facts.append('(#$dateOfEvent %s %s)'%(x,date()))
RELS=['#$startsAfterEndingOf','#$startsAfterStartingOf','#$endsAfterEndingOf','#$temporallySubsumes','#$temporallyIntersects','#$temporallyDisjoint','#$contiguousAfter','#$startsDuring','#$cotemporal']
for _ in range(3):
    x,y=rnd.sample(inds,2); facts.append('(%s %s %s)'%(rnd.choice(RELS),x,y))
step('facts',*[A(f) for f in facts])
def ev(): return rnd.choice(inds)
def rel(): return rnd.choice(RELS)
shapes=[
 lambda: ('(#$laterThan %s %s)'%(date(),date()),'#$True'),
 lambda: ('(%s %s %s)'%(rel(),date(),date()),'#$True'),
 lambda: ('(%s %s %s)'%(rel(),ev(),ev()),'#$True'),
 lambda: ('(%s %s ?Y)'%(rel(),ev()),'?Y'),
 lambda: ('(%s ?X %s)'%(rel(),ev()),'?X'),
 lambda: ('(#$startingDate ?X ?D)','(?X ?D)'),
 lambda: ('(#$endingDate ?X ?D)','(?X ?D)'),
 lambda: ('(#$dateOfEvent %s ?D)'%ev(),'?D'),   # not (#$dateOfEvent ?X ?D): the server gives nothing for it at any depth
 lambda: ('(#$dateOfEvent ?X %s)'%date(),'?X'),
 lambda: ('(#$and (#$startingDate ?X ?D) (#$laterThan ?D %s))'%date(),'?X'),
 lambda: ('(#$and (#$endingDate ?X ?D) (#$laterThan %s ?D))'%date(),'?X'),
 lambda: ('(#$and (#$startingDate ?X ?D) (#$temporallySubsumes %s ?D))'%date(),'?X'),
 lambda: ('(#$and (#$startingDate ?X ?D) (#$startingDate ?Y ?E) (#$laterThan ?D ?E))','(?X ?Y)'),
 lambda: ('(#$and (#$startingDate ?X ?D) (#$endingDate ?X ?E) (#$evaluate ?T (#$TimeElapsedFn ?D ?E)))','(?X ?T)'),
 lambda: ('(#$evaluate ?T (#$TimeElapsedFn %s %s))'%(date(),date()),'?T'),
 lambda: ('(#$yearOfDate ?Y %s)'%date(),'?Y'),
 lambda: ('(#$monthOfDate ?M %s)'%date(),'?M'),
 lambda: ('(#$temporallySubsumes %s %s)'%(date(),ev()),'#$True'),
 lambda: ('(#$temporallySubsumes ?D %s)'%date(),'?D'),
 lambda: ('(#$and (#$startingDate ?X ?D) (#$yearOfDate ?Y ?D))','(?X ?Y)'),
 lambda: ('(#$evaluate ?D (#$DateAfterFn %s (#$DaysDuration %d)))'%(date(),rnd.choice([1,30,400])),'?D'),
 lambda: ('(#$evaluate ?D (#$DateBeforeFn %s (#$YearsDuration %d)))'%(date(),rnd.choice([1,5])),'?D'),
 lambda: ('(#$not (%s %s %s))'%(rel(),ev(),ev()),'#$True'),
 lambda: ('(#$not (#$laterThan %s %s))'%(date(),date()),'#$True'),
 lambda: ('(#$and (#$isa ?X #$Event) (%s ?X %s))'%(rel(),date()),'?X'),
 lambda: ('(#$duration %s ?T)'%ev(),'?T'),
]
qs=[]
while len(qs)<40:
    q=rnd.choice(shapes)()
    if q not in qs: qs.append(q)
# At depth 0 the server gives nothing for a time relation with one place
# open (its answers come at depth 1, and are Clyc's at both), so those are
# asked at depth 1 only.
OPEN=re.compile(r'^\(#\$(temporally|starts|ends|contiguous|cotemporal|dateOfEvent)\S* (\?\w+ .*|\S+ \?\w+)\)$')
def ask(tg,dd,l):
    for i in range(0,len(l),5):
        step('%s%d'%(tg,i//5),*[R(q,t,dd) for q,t in l[i:i+5]])
ask('t',0,[x for x in qs if not OPEN.match(x[0])]); ask('s',1,qs)
step('kill',*['(cyc-kill *%s*)'%v_ for v_,_ in terms])
creates=['(csetq *%s* (cyc-create-new-ephemeral "%s"))'%t for t in terms]
body=creates+steps
open(T+name+'-steps.txt','w').write('\n'.join(body)+'\n')
hdr=['(in-package :clyc)',';; The same steps as %s-server.subl, both made from %s-steps.txt (gen/mkfuzz14.py %d). Compare the (:TAG ...) lines.'%(name,name,seed),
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

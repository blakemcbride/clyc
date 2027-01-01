# mkfuzz9.py SEED [NAME]: as mkfuzz4.py with other change steps: a predicate or a
# collection killed, two individuals or two collections merged (cyc-merge), a
# term renamed (cyc-rename) and found again by its names.
# NAME defaults to nzSEED.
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
seed=int(sys.argv[1]); name=sys.argv[2] if len(sys.argv)>2 else 'nz%d'%seed
rnd=random.Random(seed)
tag='Nz%d'%seed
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
alive=set(inds+CS+U+B)
def ask(tg):
    al=alive
    qs=[('(#$isa ?X %s)'%k_,'?X') for k_ in CS if k_ in al]+[('(#$genls %s ?Y)'%k_,'?Y') for k_ in CS[3:] if k_ in al]+[('(%s ?X)'%x,'?X') for x in U if x in al]+[('(%s ?X ?Y)'%x,'(?X ?Y)') for x in B if x in al]
    fs=[Rk(q,t,0) for q,t in qs]
    step(tg+'a',*fs[:8]); step(tg+'b',*(fs[8:] or ['0']))
    step(tg+'c',*([Rk(q,t,1) for q,t in qs if not q.startswith('(#$')] or ['0']))
    step(tg+'n','(- (nart-count) *n0*)','(- (assertion-count) *a0*)','(- (constant-count) *c0*)')
step('n0','(progn (csetq *n0* (nart-count)) (csetq *a0* (assertion-count)) (csetq *c0* (constant-count)) 0)')
ask('t')
renames=0
def live(xs): return [x for x in xs if x in alive]
for k in range(8):
    kind=rnd.choice(['killpred','killcol','mergeind','mergecol','rename','asisa','fact','mergeind','rename'])
    ops=[]
    if kind=='killpred' and len(live(U+B))>2:
        x=rnd.choice(live(U+B)); alive.discard(x); ops.append('(cyc-kill *%s*)'%x)
    elif kind=='killcol' and len(live(CS))>3:
        x=rnd.choice(live(CS)[2:]); alive.discard(x); ops.append('(cyc-kill *%s*)'%x)
    elif kind=='mergeind' and len(live(inds))>3:
        x,y=rnd.sample(live(inds),2); alive.discard(x); ops.append('(cyc-merge *%s* *%s*)'%(x,y))
    elif kind=='mergecol' and len(live(CS))>3:
        x,y=rnd.sample(live(CS),2); alive.discard(x); ops.append('(cyc-merge *%s* *%s*)'%(x,y))
    elif kind=='rename':
        x=rnd.choice(live(inds+CS)); renames+=1; nm='Clyc%sRenamed%d'%(tag,renames)
        ops+=['(cyc-rename *%s* "%s")'%(x,nm),'(eq (find-constant "%s") *%s*)'%(nm,x),'(constant-name *%s*)'%x]
    elif kind=='asisa' and live(inds) and live(CS):
        for _ in range(2): ops.append(A('(#$isa %s %s)'%(rnd.choice(live(inds)),rnd.choice(live(CS)))))
    elif kind=='fact' and live(U) and live(inds):
        for _ in range(2): ops.append(A('(%s %s)'%(rnd.choice(live(U)),rnd.choice(live(inds)))))
    if not ops: ops=['(cyc-rename *%s* "Clyc%sSpare%d")'%(live(inds)[0],tag,k)]
    step('c%d'%k,*ops)
    ask('s%d'%k)
step('kill',*['(cyc-kill *%s*)'%v_ for v_,_ in terms if v_ in alive or v_=='m'])
creates=['(csetq *%s* (cyc-create-new-ephemeral "%s"))'%t for t in terms]
body=creates+steps
open(T+name+'-steps.txt','w').write('\n'.join(body)+'\n')
hdr=['(in-package :clyc)',';; The same steps as %s-server.subl, both made from %s-steps.txt (gen/mkfuzz9.py %d). Compare the (:TAG ...) lines.'%(name,name,seed),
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

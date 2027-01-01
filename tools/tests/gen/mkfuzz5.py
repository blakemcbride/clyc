# mkfuzz5.py SEED [NAME]: microtheories: five in a random genlMt hierarchy, facts
# and rules (some forward, some with an #$ist literal) spread over them, every
# predicate asked in three of them at depths 0 and 1, then eight change steps
# (genlMt links removed and added, facts moved, a microtheory killed).
# NAME defaults to jzSEED. [Clyc] 2027-01-01.
# mkfuzz.py SEED [NAME]: a scenario drawn at random from rule shapes that mix
# features (unknownSentence, bounded existentials, a reifiable function in a
# conclusion, different, disjunction, genlPreds, forward rules, exceptions),
# with random facts, asked in full at depths 0 to 2 in three states with the
# numbers of new NARTs and assertions. Writes NAME-steps.txt, NAME-clyc.lisp
# and NAME-server.subl (NAME defaults to fzSEED). [Clyc] 2027-01-01.
import re,sys,random
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
seed=int(sys.argv[1]); name=sys.argv[2] if len(sys.argv)>2 else 'jz%d'%seed
rnd=random.Random(seed)
tag='Jz%d'%seed
inds=['x%d'%k for k in range(1,7)]; MS=['m%d'%k for k in range(1,6)]; U=['u1','u2','u3']; B=['b1','b2','b3']
terms=[(n,'Clyc'+tag+n.capitalize()) for n in MS+inds]+[(n,'clyc'+tag+n.capitalize()) for n in U+B]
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
setup=[]
for m_ in MS: setup+=[A('(#$isa %s #$Microtheory)'%m_,UV)]
for x in inds: setup.append(A('(#$isa %s #$Individual)'%x,UV))
for u in U: setup+=[A('(#$isa %s #$UnaryPredicate)'%u,UV),A('(#$arg1Isa %s #$Thing)'%u,UV)]
for b in B: setup+=[A('(#$isa %s #$BinaryPredicate)'%b,UV),A('(#$arg1Isa %s #$Thing)'%b,UV),A('(#$arg2Isa %s #$Thing)'%b,UV)]
step('setup',*setup)
links=[]
for i,m_ in enumerate(MS):
    ups=rnd.sample(MS[:i],min(len(MS[:i]),rnd.choice([0,1,1,2])))
    if not ups: links.append((m_,'#$BaseKB'))
    for up in ups: links.append((m_,up))
step('genlmt',*[A('(#$genlMt %s %s)'%g,UV) for g in links])
def rm(): return rnd.choice(MS)
def ru(): return rnd.choice(U)
def rb(): return rnd.choice(B)
shapes=[
 lambda: '(#$implies (#$and (%s ?X ?Y) (%s ?Y)) (%s ?X))'%(rb(),ru(),ru()),
 lambda: '(#$implies (%s ?X) (%s ?X))'%(ru(),ru()),
 lambda: '(#$implies (#$and (%s ?X) (#$ist %s (%s ?X ?Y))) (%s ?Y))'%(ru(),rm(),rb(),ru()),
 lambda: '(#$implies (#$and (%s ?X ?Y) (%s ?Y ?Z)) (%s ?X ?Z))'%(rb(),rb(),rb()),
 lambda: '(#$implies (#$and (%s ?X) (#$unknownSentence (%s ?X))) (%s ?X))'%(ru(),ru(),ru()),
 lambda: '(#$implies (#$ist %s (%s ?X)) (%s ?X))'%(rm(),ru(),ru()),
 lambda: '(#$implies (%s ?X ?Y) (%s ?Y ?X))'%(rb(),rb()),
]
rules=[]; seen=set()
while len(rules)<6:
    r=rnd.choice(shapes)()
    if r in seen: continue
    seen.add(r); rules.append((r,rm(),FW if rnd.random()<0.5 else ''))
step('rules',*[A(r,m_,p) for r,m_,p in rules])
facts=set()
while len(facts)<16:
    f_=('(%s %s)'%(ru(),rnd.choice(inds))) if rnd.random()<0.5 else ('(%s %s %s)'%(rb(),rnd.choice(inds),rnd.choice(inds)))
    facts.add((f_,rm()))
facts=sorted(facts); rnd.shuffle(facts)
step('facts',*[A(x,m_) for x,m_ in facts])
askmts=rnd.sample(MS,3)
QS=[('(%s ?X)'%x,'?X') for x in U]+[('(%s ?X ?Y)'%x,'(?X ?Y)') for x in B]
def ask(tg):
    for j,m_ in enumerate(askmts):
        step('%s%d'%(tg,j),*([R(q,t,0,m_) for q,t in QS]+[R(q,t,1,m_) for q,t in QS]))
    step(tg+'x',R('(#$ist %s (%s ?X))'%(MS[-1],U[0]),'?X',1,MS[0]),R('(#$ist-Asserted ?M (%s ?X ?Y))'%B[0],'(?M ?X ?Y)',0,MS[-1]),R('(#$genlMt %s ?M)'%MS[-1],'?M',0,'#$BaseKB'),R('(#$genlMt ?M %s)'%MS[0],'?M',0,'#$BaseKB'))
    step(tg+'n','(- (nart-count) *n0*)','(- (assertion-count) *a0*)')
step('n0','(progn (csetq *n0* (nart-count)) (csetq *a0* (assertion-count)) 0)')
ask('t')
for k in range(8):
    kind=rnd.choice(['unlink','link','fact','unfact','move','kill','rule'] if k>1 else ['unlink','link','move'])
    ops=[]
    if kind=='unlink' and links:
        g=rnd.choice(links); links.remove(g); ops.append(Un('(#$genlMt %s %s)'%g,UV))
    elif kind=='link':
        i_,j_=sorted(rnd.sample(range(len(MS)),2)); g=(MS[j_],MS[i_]); links.append(g); ops.append(A('(#$genlMt %s %s)'%g,UV))
    elif kind=='fact':
        for _ in range(3):
            ops.append(A(('(%s %s)'%(ru(),rnd.choice(inds))) if rnd.random()<0.5 else ('(%s %s %s)'%(rb(),rnd.choice(inds),rnd.choice(inds))),rm()))
    elif kind=='unfact' and facts:
        for x in rnd.sample(facts,min(2,len(facts))): facts.remove(x); ops.append(Un(x[0],x[1]))
    elif kind=='move' and facts:
        x=rnd.choice(facts); facts.remove(x); m2_=rm(); ops+=[Un(x[0],x[1]),A(x[0],m2_)]; facts.append((x[0],m2_))
    elif kind=='kill':
        # never one that a later question names: the server stops in its
        # debugger on a question in a dead microtheory
        cand=[m_ for m_ in MS if m_ not in askmts and m_ not in (MS[0],MS[-1])]
        ops.append('(cyc-kill *%s*)'%(rnd.choice(cand) if cand else rnd.choice(inds)))
    elif kind=='rule':
        r,m_,p=rules[rnd.randrange(len(rules))]; ops.append(Un(r,m_))
    if not ops: ops=[A('(%s %s)'%(ru(),rnd.choice(inds)),rm())]
    step('c%d'%k,*ops)
    ask('s%d'%k)
step('kill',*['(cyc-kill *%s*)'%v_ for v_,_ in terms])
creates=['(csetq *%s* (cyc-create-new-ephemeral "%s"))'%t for t in terms]
body=creates+steps
open(T+name+'-steps.txt','w').write('\n'.join(body)+'\n')
hdr=['(in-package :clyc)',';; The same steps as %s-server.subl, both made from %s-steps.txt (gen/mkfuzz5.py %d). Compare the (:TAG ...) lines.'%(name,name,seed),
'(setf *inference-debug?* nil *print-circle* nil *print-pretty* nil *read-default-float-format* (quote double-float))',
"(defmacro pr (form) `(handler-case (print ,form) (error (e) (print (list :error ',(second form) (remove #\\Newline (princ-to-string e)))))))",
' '.join('(defvar *%s* nil)'%v for v,_ in terms)+' (defvar *n0* 0) (defvar *a0* 0)']
open(T+name+'-clyc.lisp','w').write('\n'.join(hdr+body)+'\n')
open(T+name+'-server.subl','w').write('\n'.join(l.replace('(pr ','(print ',1) if l.startswith('(pr ') else l for l in body)+'\n(halt-cyc-image)\n')

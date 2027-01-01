# mkfuzz3.py SEED [NAME]: truth maintenance. The rules of mkfuzz2.py all asserted
# forward before the facts, then eight change steps (unasserts, asserts, a
# rule unasserted and asserted again, a kill), after each of which every
# predicate is read at depth 0 with the numbers of NARTs and assertions.
# NAME defaults to hzSEED.
# mkfuzz2.py SEED [NAME]: as mkfuzz.py with more shapes (numbers and arithmetic,
# a transitive predicate, negative conclusions, knownSentence, bounded
# existentials, a function term in an antecedent, a second microtheory,
# genlInverse and negationPreds). NAME defaults to gzSEED.
# mkfuzz.py SEED [NAME]: a scenario drawn at random from rule shapes that mix
# features (unknownSentence, bounded existentials, a reifiable function in a
# conclusion, different, disjunction, genlPreds, forward rules, exceptions),
# with random facts, asked in full at depths 0 to 2 in three states with the
# numbers of new NARTs and assertions. Writes NAME-steps.txt, NAME-clyc.lisp
# and NAME-server.subl (NAME defaults to fzSEED). [Clyc] 2027-01-01.
import re,sys,random
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
seed=int(sys.argv[1]); name=sys.argv[2] if len(sys.argv)>2 else 'hz%d'%seed
rnd=random.Random(seed)
tag='Hz%d'%seed
inds=['x%d'%k for k in range(1,7)]; U=['u%d'%k for k in range(1,6)]; B=['b%d'%k for k in range(1,6)]
NP=['n1','n2']
terms=[(n,'Clyc'+tag+n.capitalize()) for n in ['m','m2','ca','cb','f']+inds]+[(n,'clyc'+tag+n.capitalize()) for n in U+B+NP]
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
setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa m2 #$Microtheory)',UV),A('(#$genlMt m2 m)',UV),A('(#$isa ca #$Collection)',UV),A('(#$isa cb #$Collection)',UV),A('(#$genls ca #$Individual)',UV),A('(#$genls cb ca)',UV)]
for u in U: setup+=[A('(#$isa %s #$UnaryPredicate)'%u,UV),A('(#$arg1Isa %s #$Thing)'%u,UV)]
for b in B: setup+=[A('(#$isa %s #$BinaryPredicate)'%b,UV),A('(#$arg1Isa %s #$Thing)'%b,UV),A('(#$arg2Isa %s #$Thing)'%b,UV)]
for b_ in NP: setup+=[A('(#$isa %s #$BinaryPredicate)'%b_,UV),A('(#$arg1Isa %s #$Thing)'%b_,UV),A('(#$arg2Isa %s #$Integer)'%b_,UV)]
setup+=[A('(#$isa f #$UnaryFunction)',UV),A('(#$isa f #$ReifiableFunction)',UV),A('(#$arg1Isa f #$Thing)',UV),A('(#$resultIsa f ca)',UV)]
for k,x in enumerate(inds): setup.append(A('(#$isa %s %s)'%(x,'cb' if k%3==0 else 'ca'),UV))
if rnd.random()<0.5: setup.append(A('(#$genlPreds %s %s)'%tuple(rnd.sample(B,2)),UV))
if rnd.random()<0.4: setup.append(A('(#$isa %s #$TransitiveBinaryPredicate)'%rnd.choice(B),UV))
if rnd.random()<0.3: setup.append(A('(#$genlInverse %s %s)'%tuple(rnd.sample(B,2)),UV))
if rnd.random()<0.3: setup.append(A('(#$negationPreds %s %s)'%tuple(rnd.sample(B,2)),UV))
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
 lambda: '(#$implies (#$and (%s ?X) (#$knownSentence (%s ?X ?Y))) (%s ?Y))'%(u(),b(),u()),
 lambda: '(#$implies (#$and (#$isa ?X ca) (#$thereExistExactly 1 ?Y (%s ?X ?Y))) (%s ?X))'%(b(),u()),
 lambda: '(#$implies (#$and (#$isa ?X ca) (#$thereExistAtMost 1 ?Y (%s ?Y ?X))) (%s ?X))'%(b(),u()),
 lambda: '(#$implies (%s ?Y (f ?X)) (%s ?X ?Y))'%(b(),b()),
 lambda: '(#$implies (#$and (%s ?X ?Y) (#$different ?Y (f ?X))) (%s ?Y))'%(b(),u()),
 lambda: '(#$implies (#$and (n1 ?X ?N) (#$greaterThan ?N 5)) (%s ?X))'%u(),
 lambda: '(#$implies (#$and (n1 ?X ?N) (#$evaluate ?M (#$PlusFn ?N %d))) (n2 ?X ?M))'%rnd.randrange(1,4),
 lambda: '(#$implies (#$and (n2 ?X ?N) (n1 ?Y ?N)) (%s ?X ?Y))'%b(),
 lambda: '(#$implies (#$and (%s ?X) (%s ?X ?Y)) (#$not (%s ?Y)))'%(u(),b(),u()),
 lambda: '(#$implies (#$and (%s ?X ?Y) (%s ?Y ?Z) (%s ?Z)) (%s ?X))'%(b(),b(),u(),u()),
 lambda: '(#$implies (#$and (%s ?X) (#$elementOf ?X (#$TheSet x1 x2 x3))) (%s ?X))'%(u(),u()),
 lambda: '(#$implies (#$and (%s ?X) (#$not (%s ?X))) (%s ?X))'%(u(),u(),u()),
 lambda: '(#$implies (#$and (%s ?X ?Y) (#$unknownSentence (#$thereExists ?Z (#$and (%s ?Y ?Z) (%s ?Z))))) (%s ?X))'%(b(),b(),u(),u()),
]
rules=[]; seen=set(); fcount=0
while len(rules)<11:
    k=rnd.randrange(len(shapes))
    if k==4:
        if fcount: continue
        fcount=1
    r=shapes[k]()
    if r in seen: continue
    seen.add(r); rules.append((r,FW))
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
nf=set()
while len(nf)<5: nf.add('(n1 %s %d)'%(rnd.choice(inds),rnd.randrange(1,10)))
facts=sorted(facts)+sorted(bf)+sorted(nf)
rnd.shuffle(facts)
step('facts',*[A(x) for x in facts])
QS=[('(%s ?X)'%x,'?X') for x in U]+[('(%s ?X ?Y)'%x,'(?X ?Y)') for x in B]+[('(#$isa ?X ca)','?X'),('(#$natFunction ?N f)','?N'),('(n2 ?X ?N)','(?X ?N)')]+[('(#$not (%s ?X))'%x,'?X') for x in U[:2]]
def ask(tg):
    fs=[R(q,t,0) for q,t in QS]
    step(tg+'a',*fs[:8]); step(tg+'b',*fs[8:])
    step(tg+'n','(- (nart-count) *n0*)','(- (assertion-count) *a0*)')
step('n0','(progn (csetq *n0* (nart-count)) (csetq *a0* (assertion-count)) 0)')
ask('t')
cur=list(facts)
def newfact():
    while True:
        c=('(%s %s)'%(u(),rnd.choice(inds))) if rnd.random()<0.5 else ('(%s %s %s)'%(b(),rnd.choice(inds),rnd.choice(inds)))
        if c not in cur: return c
for k in range(8):
    kind=rnd.choice(['un','un','as','as','rule','mix','mix','kill'] if k>2 else ['un','as','mix'])
    ops=[]
    if kind in ('un','mix') and cur:
        for x in rnd.sample(cur,min(2,len(cur))): cur.remove(x); ops.append(Un(x))
    if kind in ('as','mix'):
        for _ in range(2):
            c=newfact(); cur.append(c); ops.append(A(c))
    if kind=='rule':
        r=rules[rnd.randrange(len(rules))][0]
        ops.append(Un(r)); step('c%da'%k,*ops); ask('r%d'%k); ops=[A(r,'m',FW)]
    if kind=='kill':
        x=rnd.choice(inds); ops.append('(cyc-kill *%s*)'%x); cur=[c for c in cur if (' %s)'%x) not in c and (' %s '%x) not in c]
    step('c%d'%k,*ops)
    ask('s%d'%k)
step('kill',*['(cyc-kill *%s*)'%v_ for v_,_ in terms])
creates=['(csetq *%s* (cyc-create-new-ephemeral "%s"))'%t for t in terms]
body=creates+steps
open(T+name+'-steps.txt','w').write('\n'.join(body)+'\n')
hdr=['(in-package :clyc)',';; The same steps as %s-server.subl, both made from %s-steps.txt (gen/mkfuzz.py %d). Compare the (:TAG ...) lines.'%(name,name,seed),
'(setf *inference-debug?* nil *print-circle* nil *print-pretty* nil *read-default-float-format* (quote double-float))',
"(defmacro pr (form) `(handler-case (print ,form) (error (e) (print (list :error ',(second form) (remove #\\Newline (princ-to-string e)))))))",
' '.join('(defvar *%s* nil)'%v for v,_ in terms)+' (defvar *n0* 0) (defvar *a0* 0)']
open(T+name+'-clyc.lisp','w').write('\n'.join(hdr+body)+'\n')
open(T+name+'-server.subl','w').write('\n'.join(l.replace('(pr ','(print ',1) if l.startswith('(pr ') else l for l in body)+'\n(halt-cyc-image)\n')

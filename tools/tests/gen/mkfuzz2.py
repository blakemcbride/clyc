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
seed=int(sys.argv[1]); name=sys.argv[2] if len(sys.argv)>2 else 'gz%d'%seed
rnd=random.Random(seed)
tag='Gz%d'%seed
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
nf=set()
while len(nf)<5: nf.add('(n1 %s %d)'%(rnd.choice(inds),rnd.randrange(1,10)))
facts=sorted(facts)+sorted(bf)+sorted(nf)
rnd.shuffle(facts)
step('facts',*[A(x) for x in facts])
QS=[('(%s ?X)'%x,'?X') for x in U]+[('(%s ?X ?Y)'%x,'(?X ?Y)') for x in B]+[('(#$isa ?X ca)','?X'),('(#$natFunction ?N f)','?N'),('(n2 ?X ?N)','(?X ?N)')]+[('(#$not (%s ?X))'%x,'?X') for x in U[:3]]
def ask(tg):
    for k,(q,t) in enumerate(QS): step('%s%d'%(tg,k),*[R(q,t,d) for d in (0,1,2)])
    step(tg+'n','(- (nart-count) *n0*)','(- (assertion-count) *a0*)')
step('n0','(progn (csetq *n0* (nart-count)) (csetq *a0* (assertion-count)) 0)')
ask('t')
gone=rnd.sample(facts,4)
new=set()
while len(new)<4:
    c=('(%s %s)'%(u(),rnd.choice(inds))) if rnd.random()<0.5 else ('(%s %s %s)'%(b(),rnd.choice(inds),rnd.choice(inds)))
    if c not in facts: new.add(c)
step('c1',*([Un(x) for x in gone]+[A(x) for x in sorted(new)]))
ask('u')
step('c2','(cyc-kill *%s*)'%rnd.choice(inds),Un(rules[rnd.randrange(len(rules))][0]))
ask('v')
m2f=set()
while len(m2f)<4: m2f.add(('(%s %s)'%(u(),rnd.choice(inds))) if rnd.random()<0.5 else ('(%s %s %s)'%(b(),rnd.choice(inds),rnd.choice(inds))))
step('c3',*[A(x,'m2') for x in sorted(m2f)])
def ask2(tg):
    for k,(q,t) in enumerate(QS): step('%s%d'%(tg,k),*[R(q,t,d,'m2') for d in (0,1,2)])
    step(tg+'n','(- (nart-count) *n0*)','(- (assertion-count) *a0*)')
ask2('w')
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

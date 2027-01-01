# mkfuzz22.py SEED [NAME]: questions for the removal modules of the meta
# predicates, on new content: #$natFunction, #$natArgument,
# #$natArgumentsEqual, #$termOfUnit on new function terms; #$assertedSentence,
# #$assertedPredicateArg, #$assertedTermSentences, #$termFormulas on new
# facts; what #$relationAllInstance and #$relationInstanceAll give the
# instances of a collection; #$elementOf with #$TheSet and with collections;
# #$quotedIsa; #$knownSentence, #$unknownSentence, #$consistent... each with
# its places bound and open in turn, at depth 0 and 1, before and after four
# changes. These are the kinds of question of the 57 removal modules that
# docs/hl-module-status.md lists as lacking a function of their own.
# NAME defaults to bzSEED. [Clyc] 2027-01-01.
import re,sys,random
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
seed=int(sys.argv[1]); name=sys.argv[2] if len(sys.argv)>2 else 'bz%d'%seed
rnd=random.Random(seed)
tag='Bz%d'%seed
inds=['x%d'%k for k in range(1,6)]; MTS=['m','m2','m3']; U=['u1','u2']; B=['b1','b2']; TR=[]; CS=['ca','cb','cc','cd']
terms=[(n,'Clyc'+tag+n.capitalize()) for n in MTS+inds+CS]+[(n,'clyc'+tag+n.capitalize()) for n in U+B+TR]+[('f','Clyc'+tag+'Fn')]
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
setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV)]+[A('(#$isa %s #$Microtheory)'%x,UV) for x in ('m2','m3')]+[A('(#$genlMt m2 m)',UV),A('(#$genlMt m3 #$BaseKB)',UV)]
for c_ in CS: setup.append(A('(#$isa %s #$Collection)'%c_,UV))
for i,c_ in enumerate(CS):
    up=rnd.choice(CS[:i]) if i and rnd.random()<0.6 else '#$Individual'
    setup.append(A('(#$genls %s %s)'%(c_,up),UV))
types={}
for x_ in inds:
    types[x_]=rnd.choice(CS); setup.append(A('(#$isa %s %s)'%(x_,types[x_]),UV))
for u in U: setup+=[A('(#$isa %s #$UnaryPredicate)'%u,UV),A('(#$arg1Isa %s #$Thing)'%u,UV)]
for b in B: setup+=[A('(#$isa %s #$BinaryPredicate)'%b,UV),A('(#$arg1Isa %s #$Thing)'%b,UV),A('(#$arg2Isa %s #$Thing)'%b,UV)]
setup+=[A('(#$isa f #$UnaryFunction)',UV),A('(#$isa f #$ReifiableFunction)',UV),A('(#$arg1Isa f #$Thing)',UV),A('(#$resultIsa f %s)'%rnd.choice(CS),UV)]
step('setup',*setup)
def x(): return rnd.choice(inds)
def c(): return rnd.choice(CS)
def fact():
    r=rnd.random()
    if r<0.25: return '(%s %s)'%(rnd.choice(U),x())
    if r<0.8: return '(%s %s %s)'%(rnd.choice(B),x(),x())
    return '(%s %s (f %s))'%(rnd.choice(B),x(),x())
facts=[]
while len(facts)<12:
    f=(fact(),'m')
    if f not in facts: facts.append(f)
step('facts',*[A(f,m_) for f,m_ in facts])
meta=[('(#$relationAllInstance b1 %s %s)'%(c(),x()),'m'),('(#$relationInstanceAll b2 %s %s)'%(x(),c()),'m'),('(#$relationAllInstance b2 %s %s)'%(c(),x()),'m'),
      ('(#$quotedIsa %s #$CycLClosedAtomicTerm)'%x(),UV),('(#$elementOf %s (#$TheSet %s))'%(x(),x()),'m')]   # (a set of one: the members of a longer one are stored in the order of their GUIDs)
step('meta',*[A(f,m_) for f,m_ in meta])
step('rules',A('(#$implies (u1 ?X) (u2 ?X))','m','(:direction :forward)'),A('(#$implies (b1 ?X ?Y) (b2 ?Y ?X))','m'))
def q(sentence,template,depth): return R(sentence,template,depth)
def xo(): return rnd.choice([x(),x(),'?X'])
def yo(): return rnd.choice([x(),'?Y','?Y'])
def question():
    r=rnd.randrange(22); d=rnd.choice([0,0,1])
    if r==0: return q('(#$natFunction (f %s) ?F)'%x(),'?F',d)
    if r==1: return q('(#$natFunction ?N f)','?N',d)
    if r==2: return q('(#$natArgument (f %s) %s ?A)'%(x(),rnd.choice(['1','?K'])),'(?A)',d) if rnd.random()<0.5 else q('(#$natArgument ?N 1 %s)'%x(),'?N',d)
    if r==3: return q('(#$termOfUnit ?N (f %s))'%x(),'?N',d)
    if r==4: return q('(#$natArgumentsEqual (f %s) (f %s))'%(x(),x()),'T',d)
    if r==5:
        f=rnd.choice(facts)[0] if rnd.random()<0.7 else fact()
        return q('(#$assertedSentence %s)'%f,'T',d)
    if r==6: return q('(#$assertedSentence (%s %s ?Y))'%(rnd.choice(B),x()),'?Y',d)
    if r==7: return q('(#$assertedPredicateArg %s %s ?P)'%(x(),rnd.choice(['1','2'])),'?P',d)
    if r==8: return q('(#$assertedPredicateArg ?T 1 %s)'%rnd.choice(B+U),'?T',d)
    if r==9: return q('(#$assertedTermSentences %s ?S)'%rnd.choice(inds[:2]+B[:1]),'?S',d)
    if r==10: return q('(#$termFormulas %s (%s %s %s))'%(x(),rnd.choice(B),x(),x()),'T',d)
    if r==11: return q('(%s %s %s)'%(rnd.choice(B),xo(),yo()),'(?X ?Y)',d)
    if r==12: return q('(#$elementOf %s (#$TheSet %s %s))'%(xo(),x(),x()),'?X',d)
    if r==13: return q('(#$elementOf %s %s)'%(x(),c()),'T',d)
    if r==14: return q('(#$quotedIsa %s ?C)'%x(),'?C',0)
    if r==15: return q('(#$knownSentence %s)'%(rnd.choice(facts)[0] if rnd.random()<0.6 else fact()),'T',d)
    if r==16: return q('(#$unknownSentence %s)'%(rnd.choice(facts)[0] if rnd.random()<0.5 else fact()),'T',d)
    if r==17: return q('(#$and (#$isa ?X %s) (%s ?X ?Y))'%(c(),rnd.choice(B)),'(?X ?Y)',d)
    if r==18: return q('(#$relationAllInstance %s %s ?V)'%(rnd.choice(B),c()),'?V',d)
    if r==19: return q('(#$relationInstanceAll %s ?V %s)'%(rnd.choice(B),c()),'?V',d)
    if r==20: return q('(#$isa (f %s) ?C)'%x(),'?C',0)
    return q('(#$and (#$assertedSentence (%s ?X ?Y)) (#$isa ?Y %s))'%(rnd.choice(B),c()),'(?X ?Y)',d)
def ask(tg):
    for i in range(5):
        step('%s%s'%(tg,'abcde'[i]),*[question() for _ in range(6)])
ask('t')
for k in range(4):
    kind=rnd.choice(['fact','unfact','meta','type'])
    ops=[]
    if kind=='fact':
        for _ in range(3):
            f=(fact(),'m')
            if f not in facts: facts.append(f); ops.append(A(f[0],f[1]))
    elif kind=='unfact':
        for f in rnd.sample(facts,3): facts.remove(f); ops.append(Un(f[0],f[1]))
    elif kind=='meta':
        f=rnd.choice(meta[:3]); ops.append(Un(f[0],f[1])); ops.append(A('(#$relationAllInstance %s %s %s)'%(rnd.choice(B),c(),x()),'m'))
    else:
        ops.append(A('(#$isa %s %s)'%(x(),c()),UV))
    if not ops:
        f=(fact(),'m'); facts.append(f); ops=[A(f[0],f[1])]
    step('c%d'%k,*ops)
    ask('s%d'%k)
step('kill',*['(cyc-kill *%s*)'%v_ for v_,_ in terms])
creates=['(csetq *%s* (cyc-create-new-ephemeral "%s"))'%t for t in terms]
body=creates+steps
open(T+name+'-steps.txt','w').write('\n'.join(body)+'\n')
hdr=['(in-package :clyc)',';; The same steps as %s-server.subl, both made from %s-steps.txt (gen/mkfuzz22.py %d). Compare the (:TAG ...) lines.'%(name,name,seed),
'(setf *inference-debug?* nil *print-circle* nil *print-pretty* nil *read-default-float-format* (quote double-float))',
"(defmacro pr (form) `(handler-case (print ,form) (error (e) (print (list :error ',(second form) (remove #\\Newline (princ-to-string e)))))))",
' '.join('(defvar *%s* nil)'%v for v,_ in terms)+' (defvar *n0* 0) (defvar *a0* 0)',
"(defun callf (f args) (if (fboundp f) (multiple-value-bind (v e) (ignore-errors (apply f args)) (if (and (null v) (typep e 'condition)) :error (if (listp v) (sort (mapcar (function prin1-to-string) v) (function string<)) (if (or (numberp v) (eq v t)) v (prin1-to-string v))))) :undefined))"]
sub=["(define callf (f args) (clet ((msg nil) (v nil)) (pif (fboundp f) (progn (catch-error-message (msg) (csetq v (apply f args))) (ret (fif msg :error (fif (listp v) (sort (mapcar (function prin1-to-string) v) (function string<)) (fif (cor (numberp v) (eq v t)) v (prin1-to-string v)))))) (ret :undefined))))"]
open(T+name+'-clyc.lisp','w').write('\n'.join(hdr+body)+'\n')
def srv(l):
    if not l.startswith('(pr '): return l
    inner=l[4:-1]; tg=inner.split()[1]
    return '(print (clet ((msg nil) (v nil)) (catch-error-message (msg) (csetq v %s)) (fif msg (list :error %s) v)))'%(inner,tg)
open(T+name+'-server.subl','w').write('\n'.join(sub)+'\n'+'\n'.join(srv(l) for l in body)+'\n(halt-cyc-image)\n')

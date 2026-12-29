import re,sys
# cachefam: the collections and predicates whose instances and specs the SBHL
# caches hold (#$Microtheory, #$ReflexiveBinaryPredicate, #$CommutativeRelation,
# #$conceptuallyRelated and the like), changed and asked step by step. Made for
# the day Clyc began to use those caches (2026-12-28).
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='cachefam'
terms=[('m','ClycCaMt'),('m2','ClycCaLowMt'),('c1','ClycCaMtKind'),('c2','ClycCaMtSubKind'),('x1','ClycCaNewMt'),('x2','ClycCaKindMt'),('x3','ClycCaThingA'),('x4','ClycCaThingB'),
('p1','clycCaRefl'),('p2','clycCaSymm'),('p3','clycCaSpec'),('p4','clycCaSpecSpec'),('k1','ClycCaColType'),('k2','ClycCaCol'),('q1','clycCaCrSpec'),('q2','clycCaCrInv'),('kk','ClycCaCrCol'),('ks','ClycCaCrSub'),('ki','ClycCaCrInst'),('v1','ClycCaCrValA'),('v2','ClycCaCrValB'),('v3','ClycCaCrValC'),('s1','clycCaIsaSpec'),('s2','clycCaEqSpec'),('s3','clycCaStrSpec'),('s4','clycCaIsaInv'),('e1','ClycCaEqA'),('e2','ClycCaEqB'),('e3','ClycCaEqC')]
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
    if x.startswith('?') or x.startswith(':'): return '(quote %s)'%x if x.startswith('?') else x
    if x.startswith('#$') or x.startswith('"') or re.match(r'^-?\d',x): return x
    return '*%s*'%x
def S(s): return emit(parse(tok(s)))
def A(s,mt='m',props=''): return '(cyc-assert %s %s%s)'%(S(s),emit(mt), ' (quote %s)'%props if props else '')
def U(s,mt='m'): return '(cyc-unassert %s %s)'%(S(s),emit(mt))
def Q(s,mt='m',props=''): return '(length (new-cyc-query %s %s%s))'%(S(s),emit(mt),' (quote %s)'%props if props else '')
def F(fn,*args): return '(%s %s)'%(fn,' '.join(emit(a) for a in args))
def FL(fn,*args): return '(length (%s %s))'%(fn,' '.join(emit(a) for a in args))
steps=[]
def step(tag,*forms): steps.append('(pr (list :%s %s))'%(tag,' '.join(forms)))
UV='#$UniversalVocabularyMt'; BK='#$BaseKB'; PSC='#$EverythingPSC'; MT='#$Microtheory'
D1='(:max-transformation-depth 1)'

step('setup',A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa m2 #$Microtheory)',UV),A('(#$genlMt m2 m)',UV),
     *[A('(#$isa %s #$Collection)'%c,UV) for c in 'c1 c2 k2'.split()],A('(#$isa x3 #$Individual)',UV),A('(#$isa x4 #$Individual)',UV),
     *[A('(#$isa %s #$BinaryPredicate)'%p,UV) for p in 'p1 p2 p3 p4'.split()],
     *[A('(#$arg%dIsa %s #$Thing)'%(n,p),UV) for p in 'p1 p2 p3 p4'.split() for n in (1,2)])
# a new microtheory: known as one at once, facts can go into it
step('newmt-before',F('isa?','x1',MT),Q('(#$isa x1 #$Microtheory)',BK),A('(#$isa x3 #$Dog)','x1'))
step('newmt',A('(#$isa x1 #$Microtheory)',UV),F('isa?','x1',MT),F('isa?','x1',MT,'m'),Q('(#$isa x1 #$Microtheory)',BK),Q('(#$isa x1 ?C)',BK),A('(#$isa x3 #$Dog)','x1'),Q('(#$isa x3 #$Dog)','x1'),Q('(#$isa x3 #$Dog)',BK),Q('(#$isa x3 #$Dog)',PSC))
step('newmt-genl',A('(#$genlMt x1 m)',UV),F('genl-mt?','x1','m'),F('genl-mt?','x1',BK),F('genl-mt?','m','x1'),A('(#$isa x4 #$Cat)','m'),Q('(#$isa x4 #$Cat)','x1'),Q('(#$isa x3 #$Dog)','m'),Q('(#$genlMt x1 ?X)',BK),Q('(#$genlMt ?X m)',BK))
# a microtheory through a spec of #$Microtheory that is stated in one microtheory only
step('kind',A('(#$genls c1 #$Microtheory)','m'),A('(#$genls c2 c1)',UV),A('(#$isa x2 c2)',UV),F('isa?','x2',MT),F('isa?','x2',MT,'m'),F('isa?','x2',MT,'m2'),F('isa?','x2',MT,PSC),
     Q('(#$isa x2 #$Microtheory)',BK),Q('(#$isa x2 #$Microtheory)','m'),Q('(#$isa x2 #$Microtheory)','m2'),Q('(#$isa ?X c1)','m'),F('genl?','c2',MT),F('genl?','c2',MT,'m'),Q('(#$genls c2 #$Microtheory)',BK),Q('(#$genls c2 #$Microtheory)','m2'))
step('kind-use',A('(#$isa x3 #$Person)','x2'),Q('(#$isa x3 #$Person)','x2'),A('(#$genlMt x2 #$BaseKB)',UV),A('(#$isa x3 #$Person)','x2'),Q('(#$isa x3 #$Person)','x2'),Q('(#$isa x3 #$Person)',PSC))
step('kind-off',U('(#$genls c1 #$Microtheory)','m'),F('isa?','x2',MT,'m'),F('isa?','x2',MT,PSC),Q('(#$isa x2 #$Microtheory)','m'),F('genl?','c2',MT,'m'),Q('(#$isa x3 #$Person)','x2'),Q('(#$isa x3 #$Person)',PSC),A('(#$isa x4 #$Person)','x2'),Q('(#$isa x4 #$Person)',PSC))
step('kind-on',A('(#$genls c1 #$Microtheory)',UV),F('isa?','x2',MT),F('isa?','x2',MT,'m'),Q('(#$isa x2 #$Microtheory)',BK),A('(#$isa x4 #$Person)','x2'),Q('(#$isa x4 #$Person)','x2'))
# a reflexive predicate, stated in one microtheory
step('refl',Q('(p1 x3 x3)','m'),A('(#$isa p1 #$ReflexiveBinaryPredicate)','m'),F('isa?','p1','#$ReflexiveBinaryPredicate'),F('isa?','p1','#$ReflexiveBinaryPredicate','m'),F('isa?','p1','#$ReflexiveBinaryPredicate','m2'),
     Q('(p1 x3 x3)','m'),Q('(p1 x3 x3)','m2'),Q('(p1 x3 x3)',BK),Q('(p1 x3 x4)','m'),Q('(#$isa p1 #$ReflexiveBinaryPredicate)','m2'),Q('(#$isa p1 #$ReflexiveBinaryPredicate)',BK))
step('refl-off',U('(#$isa p1 #$ReflexiveBinaryPredicate)','m'),F('isa?','p1','#$ReflexiveBinaryPredicate','m'),Q('(p1 x3 x3)','m'),Q('(p1 x3 x3)','m2'),Q('(#$isa p1 #$ReflexiveBinaryPredicate)','m'))
# a symmetric predicate (#$CommutativeRelation is cached)
step('symm',A('(#$isa p2 #$SymmetricBinaryPredicate)','m'),A('(p2 x3 x4)','m2'),F('isa?','p2','#$CommutativeRelation'),F('isa?','p2','#$CommutativeRelation','m'),Q('(p2 x4 x3)','m2'),Q('(p2 x4 x3)','m'),Q('(p2 x4 ?X)','m2'),Q('(p2 ?X ?Y)','m2'),Q('(#$isa p2 #$CommutativeRelation)','m2'),Q('(#$isa p2 ?C)','m2'))
# (the server's answer to (p2 x4 x3) after this varies from run to run, so it is not asked)
step('symm-off',U('(#$isa p2 #$SymmetricBinaryPredicate)','m'),F('isa?','p2','#$CommutativeRelation','m'),Q('(p2 ?X ?Y)','m2'),Q('(#$isa p2 #$CommutativeRelation)','m2'))
# spec predicates of a cached predicate
step('spec',A('(#$genlPreds p3 #$conceptuallyRelated)','m'),A('(#$genlPreds p4 p3)',UV),A('(p4 x3 x4)','m2'),F('genl-predicate?','p4','#$conceptuallyRelated'),F('genl-predicate?','p4','#$conceptuallyRelated','m'),F('genl-predicate?','p4','#$conceptuallyRelated','m2'),
     Q('(#$conceptuallyRelated x3 x4)','m2'),Q('(#$conceptuallyRelated x3 x4)','m'),Q('(#$conceptuallyRelated x3 ?X)','m2'),Q('(p3 x3 x4)','m2'),Q('(#$genlPreds p4 #$conceptuallyRelated)','m2'),Q('(#$genlPreds p4 #$conceptuallyRelated)',BK),Q('(#$genlPreds p4 ?P)','m2'))
step('spec-inverse',A('(#$genlInverse p1 p3)','m'),A('(p1 x4 x3)','m2'),F('genl-inverse?','p1','#$conceptuallyRelated','m'),Q('(p3 x3 x4)','m2'),Q('(p3 ?X ?Y)','m2'),Q('(#$conceptuallyRelated ?X x3)','m2'),Q('(#$genlInverse p1 #$conceptuallyRelated)','m2'))
step('spec-off',U('(#$genlPreds p3 #$conceptuallyRelated)','m'),F('genl-predicate?','p4','#$conceptuallyRelated','m'),F('genl-inverse?','p1','#$conceptuallyRelated','m'),Q('(#$conceptuallyRelated x3 x4)','m2'),Q('(#$conceptuallyRelated ?X x3)','m2'),Q('(p3 ?X ?Y)','m2'),Q('(#$genlPreds p4 #$conceptuallyRelated)','m2'))
# #$conceptuallyRelated through its spec predicates and spec inverses: which
# facts count, for the term, for its instances and specs, and read backwards
step('cr-setup',*[A('(#$isa %s #$BinaryPredicate)'%q,UV) for q in ('q1','q2')],*[A('(#$arg%dIsa %s #$Thing)'%(n,q),UV) for q in ('q1','q2') for n in (1,2)],
     A('(#$genlPreds q1 #$conceptuallyRelated)',UV),A('(#$genlInverse q2 #$conceptuallyRelated)',UV),A('(#$isa kk #$Collection)',UV),A('(#$isa ks #$Collection)',UV),A('(#$genls ks kk)',UV),A('(#$isa ki kk)',UV),
     *[A('(#$isa %s #$Individual)'%v,UV) for v in ('v1','v2','v3')],A('(q1 kk v1)','m'),A('(q2 v2 kk)','m'),A('(#$conceptuallyRelated kk v3)','m'))
step('cr-term',Q('(#$conceptuallyRelated kk ?V)','m'),Q('(#$conceptuallyRelated kk v1)','m'),Q('(#$conceptuallyRelated kk v2)','m'),Q('(#$conceptuallyRelated kk v3)','m'),Q('(#$conceptuallyRelated kk v1)',BK),Q('(#$conceptuallyRelated kk ?V)','m2'))
step('cr-below',Q('(#$conceptuallyRelated ki ?V)','m'),Q('(#$conceptuallyRelated ki v1)','m'),Q('(#$conceptuallyRelated ki v2)','m'),Q('(#$conceptuallyRelated ki v3)','m'),Q('(#$conceptuallyRelated ks ?V)','m'),Q('(#$conceptuallyRelated ks v1)','m'),Q('(#$conceptuallyRelated ks v2)','m'),Q('(#$conceptuallyRelated ks v3)','m'))
step('cr-back',Q('(#$conceptuallyRelated ?X v1)','m'),Q('(#$conceptuallyRelated ?X v2)','m'),Q('(#$conceptuallyRelated ?X v3)','m'),Q('(#$conceptuallyRelated v1 kk)','m'),Q('(#$conceptuallyRelated v2 kk)','m'),Q('(#$conceptuallyRelated v2 ?X)','m'),Q('(#$conceptuallyRelated ?X ?Y)','m','(:max-number 5)'))
step('cr-preds',Q('(q1 kk ?V)','m'),Q('(q1 ki ?V)','m'),Q('(q2 ?V kk)','m'),Q('(q1 ?X ?Y)','m'),Q('(#$genlPreds q1 ?P)','m'),Q('(#$genlInverse q2 ?P)','m'))
step('cr-off',U('(#$genlPreds q1 #$conceptuallyRelated)',UV),Q('(#$conceptuallyRelated kk ?V)','m'),Q('(#$conceptuallyRelated ki ?V)','m'),U('(q2 v2 kk)','m'),Q('(#$conceptuallyRelated kk ?V)','m'),U('(#$conceptuallyRelated kk v3)','m'),Q('(#$conceptuallyRelated kk ?V)','m'),Q('(#$conceptuallyRelated ki ?V)','m'))
# the other predicates whose spec predicates the server caches: #$isa, #$equals, #$termStrings
step('sp-setup',*[A('(#$isa %s #$BinaryPredicate)'%q,UV) for q in ('s1','s2','s3','s4')],*[A('(#$arg%dIsa %s #$Thing)'%(n,q),UV) for q in ('s1','s2','s3','s4') for n in (1,2)],
     *[A('(#$isa %s #$Individual)'%v,UV) for v in ('e1','e2','e3')],
     A('(#$genlPreds s1 #$isa)',UV),A('(#$genlInverse s4 #$isa)',UV),A('(#$genlPreds s2 #$equals)',UV),A('(#$genlPreds s3 #$termStrings)',UV))
step('sp-isa',A('(s1 e1 k2)','m'),A('(s4 k2 e2)','m'),F('isa?','e1','k2','m'),F('isa?','e2','k2','m'),Q('(#$isa e1 k2)','m'),Q('(#$isa e2 k2)','m'),Q('(#$isa ?X k2)','m'),Q('(#$isa e1 ?C)','m'),Q('(s1 e1 ?C)','m'),Q('(#$isa e1 k2)',BK),FL('all-isa','e1','m'),FL('all-instances','k2','m'))
step('sp-equals',A('(s2 e1 e3)','m'),Q('(#$equals e1 e3)','m'),Q('(#$equals e3 e1)','m'),Q('(#$equals e1 ?X)','m'),Q('(#$equals ?X e3)','m'),Q('(#$isa e3 k2)','m'),Q('(#$equals e1 e2)','m'),Q('(s2 e1 ?X)','m'),Q('(#$different e1 e3)','m'))
step('sp-strings',A('(s3 e1 "clyc cache string")','m'),A('(#$nameString e2 "clyc cache name")','m'),Q('(#$termStrings e1 ?S)','m'),Q('(#$termStrings e1 "clyc cache string")','m'),Q('(#$termStrings ?X "clyc cache string")','m'),Q('(#$termStrings e2 ?S)','m'),Q('(#$termStrings ?X "clyc cache name")','m'),Q('(s3 e1 ?S)','m'))
step('sp-off',U('(#$genlPreds s1 #$isa)',UV),F('isa?','e1','k2','m'),Q('(#$isa e1 k2)','m'),Q('(#$isa ?X k2)','m'),U('(#$genlPreds s2 #$equals)',UV),Q('(#$equals e1 e3)','m'),U('(#$genlPreds s3 #$termStrings)',UV),Q('(#$termStrings e1 ?S)','m'))
# a collection of collections: #$Collection and the order collections are cached
step('coltype',A('(#$isa k1 #$SecondOrderCollection)',UV),A('(#$isa k2 k1)','m'),F('isa?','k1','#$Collection'),F('isa?','k2','#$Collection'),F('isa?','k2','#$Collection','m'),F('isa?','k2','k1','m'),Q('(#$isa k2 k1)','m2'),Q('(#$isa k1 ?C)','m'),A('(#$isa x3 k2)','m'),Q('(#$isa x3 k2)','m2'),Q('(#$isa ?X k1)','m'))
# quoted instances (cached on the server for six collections)
step('quoted',A('(#$quotedIsa x3 #$IndeterminateTerm)','m'),F('quoted-isa?','x3','#$IndeterminateTerm'),F('quoted-isa?','x3','#$IndeterminateTerm','m'),Q('(#$quotedIsa x3 #$IndeterminateTerm)','m2'),Q('(#$quotedIsa x3 #$IndeterminateTerm)',BK),
     U('(#$quotedIsa x3 #$IndeterminateTerm)','m'),F('quoted-isa?','x3','#$IndeterminateTerm','m'),Q('(#$quotedIsa x3 #$IndeterminateTerm)','m2'))
# kills
step('kill-kind','(cyc-kill *c1*)',F('isa?','x2',MT),F('isa?','x2',MT,'m'),Q('(#$isa x2 #$Microtheory)',BK),Q('(#$isa x2 ?C)',BK),Q('(#$isa x4 #$Person)',PSC),F('genl?','c2',MT))
step('kill-mt','(cyc-kill *x1*)',Q('(#$isa x3 #$Dog)',PSC),Q('(#$genlMt ?X m)',BK),F('isa?','m',MT),Q('(#$isa x4 #$Cat)','m2'))
step('kill',*['(cyc-kill *%s*)'%v_ for v_,_ in terms if v_ not in ('c1','x1')])
creates=['(csetq *%s* (cyc-create-new-ephemeral "%s"))'%t for t in terms]
body=creates+steps
open(T+name+'-steps.txt','w').write('\n'.join(body)+'\n')
hdr=['(in-package :clyc)',';; The same steps as %s-server.subl, both made from %s-steps.txt. Compare the (:TAG ...) lines.'%(name,name),
'(setf *inference-debug?* nil *print-circle* nil *print-pretty* nil)',
"(defmacro pr (form) `(handler-case (print ,form) (error (e) (print (list :error ',(second form) (remove #\\Newline (princ-to-string e)))))))",
' '.join('(defvar *%s* nil)'%v for v,_ in terms)]
open(T+name+'-clyc.lisp','w').write('\n'.join(hdr+body)+'\n')
open(T+name+'-server.subl','w').write('\n'.join(l.replace('(pr ','(print ',1) if l.startswith('(pr ') else l for l in body)+'\n(halt-cyc-image)\n')

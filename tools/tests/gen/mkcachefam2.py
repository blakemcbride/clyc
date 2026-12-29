import re,sys
# cachefam2: the collections that the OpenCyc 4.0 server caches the instances
# of beyond the list of the LarKC code (#$DisjointCollectionType,
# #$DefaultMonotonicPredicate, #$CollectionDenotingFunction, the order
# collections, #$PartiallyCommutativePredicate, #$UnitOfMeasure): what being an
# instance of each does, on both systems.
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='cachefam2'
terms=[('m','ClycCbMt'),('t1','ClycCbDisjType'),('a','ClycCbColA'),('b','ClycCbColB'),('c','ClycCbColC'),('x','ClycCbThingX'),('y','ClycCbThingY'),('z','ClycCbThingZ'),
('p','clycCbMono'),('q','clycCbPlain'),('f','ClycCbColFn'),('k','ClycCbFirstOrder'),('k2','ClycCbSecondOrder'),('p3','clycCbPartComm'),('u','ClycCbUnit'),('g','ClycCbPlainFn')]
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


def ST(s,mt='m'): return '(assertion-strength (find-gaf %s %s))'%(S(s),emit(mt))
step('setup',A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),*[A('(#$isa %s #$Collection)'%c,UV) for c in 'a b c'.split()],*[A('(#$isa %s #$Individual)'%v,UV) for v in 'x y z'.split()],
     *[A('(#$isa %s #$BinaryPredicate)'%q,UV) for q in ('p','q')],*[A('(#$arg%dIsa %s #$Thing)'%(n,q),UV) for q in ('p','q') for n in (1,2)])
# a type whose instances are disjoint collections
step('disjtype',A('(#$isa t1 #$Collection)',UV),A('(#$genls t1 #$Collection)',UV),A('(#$isa a t1)',UV),A('(#$isa b t1)',UV),Q('(#$disjointWith a b)'),A('(#$isa t1 #$DisjointCollectionType)',UV),
     F('isa?','t1','#$DisjointCollectionType'),Q('(#$disjointWith a b)'),Q('(#$disjointWith b a)'),F('disjoint-with?','a','b'),F('disjoint-with?','a','b','m'),Q('(#$disjointWith a ?X)'),Q('(#$disjointWith a c)'))
step('disjtype-use',A('(#$isa x a)'),Q('(#$not (#$isa x b))'),Q('(#$isa x b)'),A('(#$isa x b)'),Q('(#$isa x ?C)'),A('(#$genls c a)',UV),Q('(#$disjointWith c b)'),A('(#$genls c b)',UV),Q('(#$genls c ?X)'))
step('disjtype-off',U('(#$isa t1 #$DisjointCollectionType)',UV),Q('(#$disjointWith a b)'),F('disjoint-with?','a','b','m'),A('(#$isa x b)'),A('(#$genls c b)',UV),Q('(#$not (#$isa x b))'))
# a predicate whose facts are monotonic by default
step('defmono',A('(#$isa p #$DefaultMonotonicPredicate)',UV),F('isa?','p','#$DefaultMonotonicPredicate'),A('(p x y)'),A('(q x y)'),ST('(p x y)'),ST('(q x y)'),A('(p y z)','m','(:strength :default)'),ST('(p y z)'),A('(q y z)','m','(:strength :monotonic)'),ST('(q y z)'),
     ST('(#$isa p #$DefaultMonotonicPredicate)',UV),ST('(#$isa x a)'),ST('(#$genls c a)',UV))
step('defmono-off',U('(#$isa p #$DefaultMonotonicPredicate)',UV),A('(p z x)'),ST('(p z x)'),ST('(p x y)'))
# a function whose values are collections
step('colfn',A('(#$isa f #$UnaryFunction)',UV),A('(#$arg1Isa f #$Thing)',UV),A('(#$isa g #$UnaryFunction)',UV),A('(#$arg1Isa g #$Thing)',UV),Q('(#$isa (f x) #$Collection)'),A('(#$isa f #$CollectionDenotingFunction)',UV),
     Q('(#$isa (f x) #$Collection)'),Q('(#$isa (g x) #$Collection)'),Q('(#$isa (f x) ?C)'),A('(#$isa y (f x))'),Q('(#$isa y (f x))'),Q('(#$isa ?W (f x))'),A('(#$isa y (g x))'),A('(#$genls (f x) a)',UV),Q('(#$isa y a)'),Q('(#$genls (f x) ?C)'))
# the order collections
step('orders',A('(#$isa k #$FirstOrderCollection)',UV),A('(#$isa k2 #$SecondOrderCollection)',UV),F('isa?','k','#$Collection'),F('isa?','k2','#$Collection'),A('(#$isa z k)'),A('(#$isa a k)'),A('(#$isa a k2)'),A('(#$isa z k2)'),A('(#$isa k k2)'),A('(#$isa k2 k)'),
     Q('(#$isa ?W k)'),Q('(#$isa ?W k2)'),Q('(#$isa k ?C)'),Q('(#$not (#$isa a k))'),Q('(#$not (#$isa z k2))'),Q('(#$disjointWith k k2)'),A('(#$genls k k2)',UV),A('(#$genls b k)',UV),A('(#$isa b k)',UV))
# a predicate commutative in some of its arguments
step('partcomm',A('(#$isa p3 #$TernaryPredicate)',UV),*[A('(#$arg%dIsa p3 #$Thing)'%n,UV) for n in (1,2,3)],A('(#$isa p3 #$PartiallyCommutativePredicate)',UV),A('(#$commutativeInArgs p3 1 2)',UV),A('(p3 x y z)'),
     Q('(p3 x y z)'),Q('(p3 y x z)'),Q('(p3 z y x)'),Q('(p3 y ?A ?B)'),Q('(p3 ?A ?B z)'),Q('(p3 ?A x z)'))
# (the fact is stored with its exchangeable arguments in an order that differs
# from run to run on both systems, so the two orders are asked and counted together)
def Q2(s1,s2): return '(+ %s %s)'%(Q(s1),Q(s2))
# (after a second (#$commutativeInArgs p3 2 3) the server no longer finds the
# stored fact in any order, where Clyc exchanges arguments 2 and 3; not asked)
step('partcomm-off',U('(#$commutativeInArgs p3 1 2)',UV),Q2('(p3 y x z)','(p3 x y z)'),Q('(p3 ?A ?B z)'),U('(#$isa p3 #$PartiallyCommutativePredicate)',UV),Q('(p3 x z y)'),Q2('(p3 y x z)','(p3 x y z)'))
# a unit of measure
step('unit',A('(#$isa u #$UnitOfMeasure)',UV),F('isa?','u','#$UnitOfMeasure'),Q('(#$isa u ?C)',BK),Q('(#$greaterThan (u 3) (u 2))'),Q('(#$greaterThan (u 2) (u 3))'),Q('(#$evaluate ?V (#$PlusFn (u 1) (u 2)))'),Q('(#$evaluate ?V (#$TimesFn (u 3) 2))'),Q('(#$isa (u 3) ?C)'),Q('(#$quantitySubsumes (u 1 5) (u 3))'),Q('(#$numericallyEquals (u 3) (u 3))'),Q('(#$equals (u 3) (u 3))'),Q('(#$different (u 3) (u 2))'))
step('kill',*['(cyc-kill *%s*)'%v_ for v_,_ in terms])
creates=['(csetq *%s* (cyc-create-new-ephemeral "%s"))'%t for t in terms]
body=creates+steps
open(T+name+'-steps.txt','w').write('\n'.join(body)+'\n')
hdr=['(in-package :clyc)',';; The same steps as %s-server.subl, both made from %s-steps.txt. Compare the (:TAG ...) lines.'%(name,name),
'(setf *inference-debug?* nil *print-circle* nil *print-pretty* nil)',
"(defmacro pr (form) `(handler-case (print ,form) (error (e) (print (list :error ',(second form) (remove #\\Newline (princ-to-string e)))))))",
' '.join('(defvar *%s* nil)'%v for v,_ in terms)]
open(T+name+'-clyc.lisp','w').write('\n'.join(hdr+body)+'\n')
open(T+name+'-server.subl','w').write('\n'.join(l.replace('(pr ','(print ',1) if l.startswith('(pr ') else l for l in body)+'\n(halt-cyc-image)\n')

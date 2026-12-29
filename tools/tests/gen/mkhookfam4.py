import re,sys
# hookfam4: the #$afterAdding and #$afterRemoving functions the OpenCyc 4.0
# server has and LarKC has not, that may have an effect a question shows:
# #$relationAllInstance, #$relationInstanceAll, #$transitiveViaArg and its
# inverse, #$ist, #$elementOf, #$negationPreds, #$disjointWith,
# #$preservesGenlsInArg, #$definingMt. After each step the number of
# assertions gained since the start is compared too.
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='hookfam4'
terms=[('m','ClycHkMt'),('m2','ClycHkMtTwo'),('c','ClycHkC'),('d','ClycHkD'),('c3','ClycHkCthree'),('d3','ClycHkDthree'),('p','clycHkP'),('q','clycHkQ'),('t1','clycHkTone'),('t2','clycHkTtwo'),('p2','clycHkPtwo'),('p3','clycHkPthree'),('f','ClycHkFn'),('s','ClycHkSet'),('a','ClycHkA'),('b','ClycHkB'),('x','ClycHkX'),('v','ClycHkV'),('t9','ClycHkTnine')]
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


def QA(s,mt='m',props=''): return '(names (new-cyc-query %s %s%s))'%(S(s),emit(mt),' (quote %s)'%props if props else '')
N='(- (assertion-count) *n0*)'
def qs(*l): return [Q(s,mt,pr) for s,mt,pr in l]
step('setup',A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa m2 #$Microtheory)',UV),A('(#$genlMt m2 #$BaseKB)',UV),
     *[A('(#$isa %s #$Collection)'%t,UV) for t in ('c','d','c3','d3')],A('(#$genls d c)',UV),
     *[A('(#$isa %s #$BinaryPredicate)'%t,UV) for t in ('p','q','t1','t2','p2','p3')],
     *[A('(#$isa %s #$Individual)'%t,UV) for t in ('a','b','x','v','t9')],
     A('(#$isa f #$UnaryFunction)',UV),A('(#$isa f #$ReifiableFunction)',UV),A('(#$isa f #$CollectionDenotingFunction)',UV),A('(#$arg1Isa f #$Collection)',UV),A('(#$resultIsa f #$Collection)',UV),
     A('(#$isa s #$Set-Mathematical)',UV),
     A('(#$isa a c)','m'),A('(#$isa b d)','m'),'(progn (csetq *n0* (assertion-count)) T)')
step('rai',A('(#$relationAllInstance p c v)','m'),Q('(p a v)'),Q('(p b v)'),Q('(p ?X v)'),Q('(p x v)'),Q('(#$ist-Asserted ?M (p ?X ?Y))',PSC),N)
step('raiun',U('(#$relationAllInstance p c v)','m'),Q('(p a v)'),Q('(p ?X v)'),N)
step('ria',A('(#$relationInstanceAll q v c)','m'),Q('(q v a)'),Q('(q v b)'),Q('(q v ?X)'),Q('(#$ist-Asserted ?M (q ?X ?Y))',PSC),N)
step('tva',A('(t1 x d)','m'),A('(#$transitiveViaArg t1 #$genls 2)',UV),Q('(t1 x c)'),Q('(t1 x ?Y)'),Q('(#$ist-Asserted ?M (t1 ?X ?Y))',PSC),N)
step('tvai',A('(t2 x c)','m'),A('(#$transitiveViaArgInverse t2 #$genls 2)',UV),Q('(t2 x d)'),Q('(t2 x ?Y)'),Q('(#$ist-Asserted ?M (t2 ?X ?Y))',PSC),N)
step('ist',A('(#$ist m2 (p a b))','m'),Q('(p a b)','m2'),Q('(p a b)','m'),Q('(#$ist-Asserted ?M (p a b))',PSC),Q('(#$ist m2 (p a b))','m'),Q('(#$ist-Asserted ?M (#$ist ?N (p a b)))',PSC),N)
step('istun',U('(#$ist m2 (p a b))','m'),Q('(p a b)','m2'),Q('(#$ist-Asserted ?M (p a b))',PSC),N)
step('elem',A('(#$elementOf a s)','m'),A('(#$elementOf b s)','m'),Q('(#$elementOf ?X s)'),Q('(#$elementOf a s)'),Q('(#$elementOf x s)'),Q('(#$not (#$elementOf x s))'),N)
step('negp',A('(p2 a b)','m'),A('(#$negationPreds p2 p3)',UV),Q('(#$not (p3 a b))'),A('(p3 a b)','m'),Q('(p3 a b)'),A('(p3 a x)','m'),A('(p2 a x)','m'),Q('(p2 a x)'),N)
step('negp2',A('(p x v)','m'),A('(q x v)','m'),A('(#$negationPreds p q)',UV),Q('(p x v)'),Q('(q x v)'),Q('(#$negationPreds p q)'),N)
step('mdw',A('(#$isa x c3)','m'),A('(#$isa x d3)','m'),A('(#$disjointWith c3 d3)','m'),Q('(#$disjointWith c3 d3)'),Q('(#$isa x c3)'),Q('(#$isa x d3)'),A('(#$isa v c3)','m'),A('(#$isa v d3)','m'),Q('(#$isa v d3)'),N)
step('pgia',A('(#$isa a (f d))','m'),A('(#$isa b (f c))','m'),Q('(#$genls (f d) (f c))'),A('(#$preservesGenlsInArg f 1)',UV),Q('(#$genls (f d) (f c))'),Q('(#$isa a (f c))'),Q('(#$genls (f d) ?X)'),Q('(#$ist-Asserted ?M (#$genls (f d) ?X))',PSC),N)
step('defmt',A('(#$definingMt t9 m2)',UV),Q('(#$definingMt t9 ?M)'),Q('(#$isa t9 ?X)'),U('(#$definingMt t9 m2)',UV),Q('(#$definingMt t9 ?M)'),Q('(#$isa t9 #$Individual)'),'(length (all-term-assertions *t9*))',N)
step('kill',*['(cyc-kill *%s*)'%v_ for v_,_ in terms],N)
creates=['(csetq *%s* (cyc-create-new-ephemeral "%s"))'%t for t in terms]
body=creates+steps
open(T+name+'-steps.txt','w').write('\n'.join(body)+'\n')
hdr=['(in-package :clyc)',';; The same steps as %s-server.subl, both made from %s-steps.txt. Compare the (:TAG ...) lines.'%(name,name),
'(setf *inference-debug?* nil *print-circle* nil *print-pretty* nil)',
"(defmacro pr (form) `(handler-case (print ,form) (error (e) (print (list :error ',(second form) (remove #\\Newline (princ-to-string e)))))))",
' '.join('(defvar *%s* nil)'%v for v,_ in terms)+' (defvar *n0* 0)'+' (defun clyc-tstr (x) (format nil "~S" (if (nart-p x) (nart-el-formula x) x))) (defun names (l) (sort (mapcar (function clyc-tstr) l) (function string<)))']
open(T+name+'-clyc.lisp','w').write('\n'.join(hdr+body)+'\n')
open(T+name+'-server.subl','w').write('(define clyc-tstr (x) (ret (format nil "~S" x)))\n(define names (l) (ret (sort (mapcar (function clyc-tstr) l) (function string<))))\n'+'\n'.join(l.replace('(pr ','(print ',1) if l.startswith('(pr ') else l for l in body)+'\n(halt-cyc-image)\n')

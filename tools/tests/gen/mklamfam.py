import re,sys
# lamfam: predicates and functions made on the spot: #$Kappa, #$Lambda,
# #$FunctionToArg, asked, used as arguments and asserted.
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='lamfam'
terms=[('m','ClycLmMt'),('q','clycLmQ'),('r','clycLmR'),('s','clycLmS'),('n','clycLmNum'),('a','ClycLmA'),('b','ClycLmB'),('c','ClycLmC'),('d','ClycLmD'),('col','ClycLmCol')]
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


FW='(:direction :forward)'
TD='(:max-transformation-depth 2)'
def QT(s,mt='m'): return Q(s,mt,TD)
def QA(s,mt='m'): return '(names (new-cyc-query %s %s))'%(S(s),emit(mt))
step('setup',A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),
     *[A('(#$isa %s #$BinaryPredicate)'%x,UV) for x in 'q s n'.split()],A('(#$isa r #$UnaryPredicate)',UV),
     *[A('(#$arg%dIsa %s #$Thing)'%(k,x),UV) for x in 'q s n'.split() for k in (1,2)],A('(#$arg1Isa r #$Thing)',UV),A('(#$isa col #$Collection)',UV),
     *[A('(#$isa %s #$Individual)'%x,UV) for x in 'a b c d'.split()],
     A('(q a b)'),A('(q a c)'),A('(q b c)'),A('(q d d)'),A('(r c)'),A('(r d)'),A('(n a 3)'),A('(n b 10)'),A('(isa a col)'.replace('isa','#$isa')),A('(#$isa b col)'))
# a predicate made with Kappa
step('kappa',Q('((#$Kappa (?X ?Y) (q ?Y ?X)) c ?W)'),QA('((#$Kappa (?X ?Y) (q ?Y ?X)) c ?W)'),Q('((#$Kappa (?X ?Y) (q ?Y ?X)) b a)'),Q('((#$Kappa (?X ?Y) (q ?Y ?X)) a b)'),
     Q('((#$Kappa (?X ?Y) (#$and (q ?X ?Y) (r ?Y))) ?U ?V)'),Q('((#$Kappa (?X) (q ?X ?X)) ?U)'),Q('((#$Kappa (?X) (#$thereExists ?Y (q ?X ?Y))) ?U)'),Q('(#$not ((#$Kappa (?X ?Y) (q ?Y ?X)) a a))'))
step('kappa-meta',Q('(#$isa (#$Kappa (?X ?Y) (q ?Y ?X)) #$BinaryPredicate)'),Q('(#$isa (#$Kappa (?X ?Y) (q ?Y ?X)) #$Predicate)'),QA('(#$arity (#$Kappa (?X ?Y) (q ?Y ?X)) ?N)'),Q('(#$isa (#$Kappa (?X) (r ?X)) ?C)'),
     Q('(#$genlPreds (#$Kappa (?X ?Y) (q ?X ?Y)) q)'),Q('(#$relationAllExists (#$Kappa (?X ?Y) (q ?X ?Y)) col #$Thing)'),Q('(#$relationInstanceExists (#$Kappa (?X ?Y) (q ?X ?Y)) a #$Thing)'))
step('kappa-assert',A('((#$Kappa (?X ?Y) (q ?Y ?X)) d a)'),Q('(q a d)'),A('(#$genlPreds s (#$Kappa (?X ?Y) (q ?Y ?X)))'),A('(s c c)'),Q('(q c c)'),A('(#$implies ((#$Kappa (?X) (q ?X ?X)) ?Z) (r ?Z))'),QT('(r ?Z)'),U('((#$Kappa (?X ?Y) (q ?Y ?X)) d a)'),Q('(q a d)'),A('(#$not ((#$Kappa (?X ?Y) (q ?Y ?X)) b d))'),Q('(#$not (q d b))'))
# a function made with Lambda
step('lambda',Q('(#$evaluate ?V ((#$Lambda (?X) (#$PlusFn ?X 1)) 3))'),QA('(#$evaluate ?V ((#$Lambda (?X) (#$PlusFn ?X 1)) 3))'),Q('(#$evaluate ?V ((#$Lambda (?X ?Y) (#$TimesFn ?X ?Y)) 3 4))'),QA('(#$and (n ?T ?K) (#$evaluate ?V ((#$Lambda (?X) (#$TimesFn ?X 2)) ?K)))'),
     Q('(#$equals ?V ((#$Lambda (?X) ?X) a))'),Q('(#$isa (#$Lambda (?X) (#$PlusFn ?X 1)) ?C)'),Q('(#$arity (#$Lambda (?X) (#$PlusFn ?X 1)) ?N)'),Q('(q a ((#$Lambda (?X) ?X) b))'))
# FunctionToArg
step('toarg',Q('(#$equals ?V ((#$FunctionToArg 2 q) b))'),QA('(#$equals ?V ((#$FunctionToArg 2 q) b))'),Q('(r ((#$FunctionToArg 2 q) b))'),Q('(#$equals ?V ((#$FunctionToArg 2 q) a))'),Q('(#$equals ?V ((#$FunctionToArg 1 q) c))'),
     Q('(#$isa (#$FunctionToArg 2 q) ?C)'),QA('(#$isa (#$FunctionToArg 2 q) ?C)'),Q('(#$isa (#$FunctionToArg 2 q) #$UnaryFunction)'),Q('(#$isa (#$FunctionToArg 2 q) #$BinaryFunction)'),QA('(#$arity (#$FunctionToArg 2 q) ?N)'),Q('(#$evaluate ?V (#$PlusFn ((#$FunctionToArg 2 n) a) 1))'),QA('(#$evaluate ?V (#$PlusFn ((#$FunctionToArg 2 n) a) 1))'),A('(r ((#$FunctionToArg 2 q) d))'),A('(s a ((#$FunctionToArg 2 n) b))'),QA('(s a ?W)'))
step('kill',*['(cyc-kill *%s*)'%v_ for v_,_ in terms])
creates=['(csetq *%s* (cyc-create-new-ephemeral "%s"))'%t for t in terms]
body=creates+steps
open(T+name+'-steps.txt','w').write('\n'.join(body)+'\n')
hdr=['(in-package :clyc)',';; The same steps as %s-server.subl, both made from %s-steps.txt. Compare the (:TAG ...) lines.'%(name,name),
'(setf *inference-debug?* nil *print-circle* nil *print-pretty* nil)',
"(defmacro pr (form) `(handler-case (print ,form) (error (e) (print (list :error ',(second form) (remove #\\Newline (princ-to-string e)))))))",
' '.join('(defvar *%s* nil)'%v for v,_ in terms)+' (defun clyc-tstr (x) (format nil "~S" (if (nart-p x) (nart-el-formula x) x))) (defun names (l) (sort (mapcar (function clyc-tstr) l) (function string<)))']
open(T+name+'-clyc.lisp','w').write('\n'.join(hdr+body)+'\n')
open(T+name+'-server.subl','w').write('(define clyc-tstr (x) (ret (format nil "~S" x)))\n(define names (l) (ret (sort (mapcar (function clyc-tstr) l) (function string<))))\n'+'\n'.join(l.replace('(pr ','(print ',1) if l.startswith('(pr ') else l for l in body)+'\n(halt-cyc-image)\n')

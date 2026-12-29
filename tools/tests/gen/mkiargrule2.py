import re,sys
# iargrule2: the other inter-argument predicates in facts and rules:
# #$interArgNotIsa1-2, #$interArgGenl1-2, #$interArgIsa (generic, five
# places), #$interArgDifferent and a function's #$interArg1ResultIsa.
# After iargrule: an inter-argument constraint ((#$interArgIsa1-2 P C D): when
# argument 1 is a C, argument 2 must be a D) inside rules, where the type of
# argument 1 is that of a variable, known from another literal of the rule
# or from an argument type, and argument 2 is closed or a variable too.
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='iargrule2'
terms=[('m','ClycIsMt'),('c','ClycIsC'),('d','ClycIsD'),('d2','ClycIsDtwo'),('p','clycIsP'),('p2','clycIsPtwo'),('p3','clycIsPthree'),('p4','clycIsPfour'),('p5','clycIsPfive'),('fn','ClycIsFn'),('k','ClycIsK'),('k2','ClycIsKtwo'),('g','ClycIsG'),('u','clycIsU'),('s','clycIsS'),('s2','clycIsStwo'),('t1','clycIsT'),('t2','clycIsTtwo'),('a','ClycIsA'),('b','ClycIsB'),('e1','ClycIsE'),('f','ClycIsF')]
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
preds='p p2 p3 p4 p5'.split()
step('setup',A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),*[A('(#$isa %s #$Collection)'%x,UV) for x in 'c d d2 k k2 g'.split()],A('(#$disjointWith d d2)',UV),A('(#$genls k d)',UV),A('(#$genls k2 d2)',UV),
     *[x for p in preds for x in (A('(#$isa %s #$BinaryPredicate)'%p,UV),A('(#$arg1Isa %s #$Thing)'%p,UV),A('(#$arg2Isa %s #$Thing)'%p,UV))],
     *[x for p in 's s2 t1 t2 u'.split() for x in (A('(#$isa %s #$UnaryPredicate)'%p,UV),)],A('(#$arg1Isa s c)',UV),A('(#$arg1Isa s2 #$Thing)',UV),A('(#$arg1Isa t1 d)',UV),A('(#$arg1Isa t2 d2)',UV),A('(#$arg1Isa u #$Thing)',UV),
     A('(#$isa fn #$UnaryFunction)',UV),A('(#$isa fn #$ReifiableFunction)',UV),A('(#$arg1Isa fn #$Thing)',UV),A('(#$resultIsa fn #$Thing)',UV),A('(#$interArg1ResultIsa fn c d)',UV),
     A('(#$interArgNotIsa1-2 p c d2)',UV),A('(#$interArgGenl1-2 p2 c d)',UV),A('(#$interArgIsa p3 1 c 2 d)',UV),A('(#$interArgDifferent p4 1 2)',UV),A('(#$interArgIsa2-1 p5 d c)',UV),
     A('(#$isa a c)',UV),A('(#$isa b d)',UV),A('(#$isa e1 d2)',UV),A('(#$isa f #$Individual)',UV))
step('facts',*[A(x) for x in ['(p a b)','(p a e1)','(p a f)','(p f e1)','(p a 5)','(p2 a k)','(p2 a k2)','(p2 a g)','(p2 a b)','(p2 f k2)','(p3 a b)','(p3 a e1)','(p3 a f)','(p3 a "x")','(p4 a b)','(p4 a a)','(p4 5 5)','(p5 a b)','(p5 e1 b)','(p5 5 b)','(p5 f b)']],*[QA('(%s ?X ?Y)'%p) for p in preds])
step('rules',*[A(x) for x in ['(#$implies (#$isa ?X c) (p ?X b))','(#$implies (#$isa ?X c) (p ?X e1))','(#$implies (s ?X) (p ?X e1))','(#$implies (#$and (s ?X) (t2 ?Y)) (p ?X ?Y))','(#$implies (#$and (s ?X) (t1 ?Y)) (p ?X ?Y))',
     '(#$implies (s ?X) (p2 ?X k))','(#$implies (s ?X) (p2 ?X k2))','(#$implies (s ?X) (p2 ?X g))','(#$implies (#$and (s ?X) (#$genls ?Y d2)) (p2 ?X ?Y))','(#$implies (#$and (s ?X) (#$genls ?Y d)) (p2 ?X ?Y))',
     '(#$implies (s ?X) (p3 ?X b))','(#$implies (s ?X) (p3 ?X e1))','(#$implies (#$and (s ?X) (t2 ?Y)) (p3 ?X ?Y))',
     '(#$implies (s ?X) (p4 ?X ?X))','(#$implies (s ?X) (p4 ?X a))','(#$implies (#$and (s ?X) (s ?Y)) (p4 ?X ?Y))',
     '(#$implies (t1 ?Y) (p5 a ?Y))','(#$implies (t1 ?Y) (p5 e1 ?Y))','(#$implies (#$and (t1 ?Y) (t2 ?X)) (p5 ?X ?Y))']])
step('function',*[A(x) for x in ['(u (fn a))','(t1 (fn a))','(t2 (fn a))','(t2 (fn f))','(#$implies (s ?X) (t1 (fn ?X)))','(#$implies (s ?X) (t2 (fn ?X)))','(#$implies (s2 ?X) (t2 (fn ?X)))']],Q('(#$isa (fn a) d)'),Q('(#$isa (fn f) d)'),QA('(t2 ?X)'))
step('kill',*['(cyc-kill *%s*)'%v_ for v_,_ in terms])
creates=['(csetq *%s* (cyc-create-new-ephemeral "%s"))'%t for t in terms]
body=creates+steps
open(T+name+'-steps.txt','w').write('\n'.join(body)+'\n')
hdr=['(in-package :clyc)',';; The same steps as %s-server.subl, both made from %s-steps.txt. Compare the (:TAG ...) lines.'%(name,name),
'(setf *inference-debug?* nil *print-circle* nil *print-pretty* nil)',
"(defmacro pr (form) `(handler-case (print ,form) (error (e1) (print (list :error ',(second form) (remove #\\Newline (princ-to-string e1)))))))",
' '.join('(defvar *%s* nil)'%v for v,_ in terms)+' (defun clyc-tstr (x) (format nil "~S" (if (nart-p x) (nart-el-formula x) x))) (defun names (l) (sort (mapcar (function clyc-tstr) l) (function string<)))']
open(T+name+'-clyc.lisp','w').write('\n'.join(hdr+body)+'\n')
open(T+name+'-server.subl','w').write('(define clyc-tstr (x) (ret (format nil "~S" x)))\n(define names (l) (ret (sort (mapcar (function clyc-tstr) l) (function string<))))\n'+'\n'.join(l.replace('(pr ','(print ',1) if l.startswith('(pr ') else l for l in body)+'\n(halt-cyc-image)\n')

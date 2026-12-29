import re,sys
# iargrule: an inter-argument constraint ((#$interArgIsa1-2 P C D): when
# argument 1 is a C, argument 2 must be a D) inside rules, where the type of
# argument 1 is that of a variable, known from another literal of the rule
# or from an argument type, and argument 2 is closed or a variable too.
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='iargrule'
terms=[('m','ClycIrMt'),('c','ClycIrC'),('d','ClycIrD'),('d2','ClycIrDtwo'),('p','clycIrP'),('p2','clycIrPtwo'),('s','clycIrS'),('s2','clycIrStwo'),('t1','clycIrT'),('t2','clycIrTtwo'),('a','ClycIrA'),('b','ClycIrB'),('e1','ClycIrE'),('f','ClycIrF')]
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
step('setup',A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),*[A('(#$isa %s #$Collection)'%x,UV) for x in 'c d d2'.split()],A('(#$disjointWith d d2)',UV),
     *[x for p in ('p','p2') for x in (A('(#$isa %s #$BinaryPredicate)'%p,UV),A('(#$arg1Isa %s #$Thing)'%p,UV),A('(#$arg2Isa %s #$Thing)'%p,UV))],
     *[x for p in 's s2 t1 t2'.split() for x in (A('(#$isa %s #$UnaryPredicate)'%p,UV),)],A('(#$arg1Isa s c)',UV),A('(#$arg1Isa s2 #$Thing)',UV),A('(#$arg1Isa t1 d)',UV),A('(#$arg1Isa t2 d2)',UV),
     A('(#$interArgIsa1-2 p c d)',UV),A('(#$interArgIsa2-1 p2 d2 c)',UV),
     A('(#$isa a c)',UV),A('(#$isa b d)',UV),A('(#$isa e1 d2)',UV),A('(#$isa f #$Individual)',UV))
step('facts',*[A(x) for x in ['(p a b)','(p a e1)','(p a f)','(p f e1)','(p a 5)','(p2 a e1)','(p2 b e1)','(p2 f e1)','(p2 b b)']],QA('(p ?X ?Y)'),QA('(p2 ?X ?Y)'))
step('rules-closed',*[A(x) for x in ['(#$implies (#$isa ?X c) (p ?X b))','(#$implies (#$isa ?X c) (p ?X e1))','(#$implies (#$isa ?X c) (p ?X f))','(#$implies (s ?X) (p ?X e1))','(#$implies (s ?X) (p ?X b))','(#$implies (s2 ?X) (p ?X e1))','(#$implies (#$isa ?X c) (p ?X 5))',
     '(#$implies (#$and (#$isa ?X c) (p ?X e1)) (s2 ?X))','(#$implies (#$and (s ?X) (p ?X e1)) (s2 ?X))','(#$implies (#$isa ?Y d2) (p2 b ?Y))','(#$implies (#$isa ?Y d2) (p2 a ?Y))','(#$implies (t2 ?Y) (p2 b ?Y))']])
step('rules-open',*[A(x) for x in ['(#$implies (#$and (s ?X) (t1 ?Y)) (p ?X ?Y))','(#$implies (#$and (s ?X) (t2 ?Y)) (p ?X ?Y))','(#$implies (#$and (#$isa ?X c) (#$isa ?Y d2)) (p ?X ?Y))','(#$implies (#$and (#$isa ?X c) (#$isa ?Y d)) (p ?X ?Y))','(#$implies (#$and (s ?X) (s2 ?Y)) (p ?X ?Y))',
     '(#$implies (#$and (t2 ?Y) (t1 ?X)) (p2 ?X ?Y))','(#$implies (#$and (t2 ?Y) (s ?X)) (p2 ?X ?Y))','(#$implies (s ?X) (p ?X ?X))','(#$implies (#$and (s ?X) (t2 ?X)) (s2 ?X))']])
step('queries',*[Q(x) for x in ['(p a e1)','(p a b)','(#$and (#$isa ?X c) (p ?X e1))','(#$and (s ?X) (p ?X ?Y) (t2 ?Y))']],QA('(p a ?Y)','m','(:max-transformation-depth 1)'))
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

import re,sys
# isabcscen: a scenario where membership is derived by rules and then used by
# other rules: a taxonomy of five collections, three predicates, rules that
# conclude #$isa (marked collections and unmarked ones), rules that use #$isa
# in the antecedent, joins, depths 1 to 3.
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='isabcscen'
terms=[('m','ClycIsMt'),('p','clycIsP'),('q','clycIsQ'),('r','clycIsR'),('t','clycIsT'),('c1','ClycIsColOne'),('c2','ClycIsColTwo'),('c3','ClycIsColThree'),('c4','ClycIsColFour'),('c5','ClycIsColFive'),
       ('a','ClycIsA'),('b','ClycIsB'),('d','ClycIsD'),('g','ClycIsG'),('h','ClycIsH')]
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
def P(d,extra=''): return '(:max-transformation-depth %d :max-time 30%s)'%(d,extra)
HLs=' :allow-hl-predicate-transformation? t'
def QD(s,*ds): return ' '.join(QA(s,'m',P(d)) for d in ds)
def QH(s,*ds): return ' '.join(QA(s,'m',P(d,HLs)) for d in ds)
step('setup',A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa p #$UnaryPredicate)',UV),A('(#$arg1Isa p #$Thing)',UV),
     *[A('(#$isa %s #$BinaryPredicate)'%x,UV) for x in 'q r t'.split()],*[A('(#$arg%dIsa %s #$Thing)'%(k,x),UV) for x in 'q r t'.split() for k in (1,2)],
     *[A('(#$isa %s #$Collection)'%x,UV) for x in 'c1 c2 c3 c4 c5'.split()],A('(#$genls c3 c2)',UV),A('(#$genls c2 c1)',UV),A('(#$genls c5 c4)',UV),
     *[A('(#$isa %s #$Individual)'%x,UV) for x in 'a b d g h'.split()],
     A('(p a)'),A('(p b)'),A('(q a g)'),A('(q b h)'),A('(q d g)'),A('(#$isa d c2)'),A('(t g h)'))
step('rules',A('(#$implies (p ?X) (#$isa ?X c3))'),A('(#$implies (#$and (#$isa ?X c1) (q ?X ?Y)) (r ?X ?Y))'),A('(#$implies (r ?X ?Y) (#$isa ?Y c5))'),A('(#$implies (#$and (#$isa ?X c4) (t ?X ?Y)) (#$isa ?Y c4))'))
step('unmarked',QD('(#$isa ?X c3)',1,2),QD('(r ?X ?Y)',1,2,3),QD('(#$isa ?X c5)',1,2),QD('(#$isa ?X c1)',1))
step('hl-closed',QH('(#$isa a c3)',1),QH('(#$isa a c1)',1),QH('(r a g)',1,2),QH('(r d g)',1),QH('(#$isa g c5)',1,2,3),QH('(#$isa g c4)',3),QH('(#$isa h c4)',3))
step('mark-c3',A('(#$collectionBackchainEncouraged c3)',UV),QD('(#$isa ?X c3)',1),QD('(#$isa a c3)',1),QD('(#$isa a c1)',1),QD('(r ?X ?Y)',1,2),QD('(r a g)',2))
step('mark-c1',A('(#$collectionBackchainEncouraged c1)',UV),QD('(#$isa ?X c1)',1),QD('(#$isa a c1)',1),QD('(r ?X ?Y)',1,2),QD('(r a g)',2),QD('(#$and (r ?X ?Y) (t ?Y ?Z))',2))
step('mark-c5',A('(#$collectionBackchainEncouraged c5)',UV),QD('(#$isa ?X c5)',1,2,3),QD('(#$isa g c5)',2,3),QD('(#$isa g c4)',3),QD('(#$isa ?X c4)',1,3))
step('mark-c4',A('(#$collectionBackchainEncouraged c4)',UV),QD('(#$isa ?X c4)',1,2,3),QD('(#$isa h c4)',1,2,3),QD('(#$isa g c4)',3))
step('retract',U('(p a)'),QD('(#$isa ?X c3)',1),QD('(#$isa ?X c1)',1),QD('(r ?X ?Y)',2),QD('(#$isa ?X c4)',3),A('(p d)'),QD('(#$isa ?X c3)',1),QD('(#$not (#$isa d c3))',1))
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

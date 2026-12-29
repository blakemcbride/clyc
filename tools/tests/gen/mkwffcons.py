import re,sys
# wffcons: argument constraints of the KB that no test used: the Not
# constraints (#$argsNotIsa, #$arg2NotIsa, #$arg1NotGenl, #$interArgNotIsa1-2),
# #$interArgReln1-2, #$interArgDisjoint, #$argElementOf, #$antiSymmetricInArgs,
# #$interArgFormat1-2. Each is put on a new predicate; then a fact that
# breaks it and one that keeps it are asserted.
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='wffcons'
terms=[('m','ClycWcMt'),('c1','ClycWcColOne'),('c2','ClycWcColTwo'),('k1','ClycWcSubOne'),('r','clycWcRel'),
       ('p1','clycWcPone'),('p2','clycWcPtwo'),('p3','clycWcPthree'),('p4','clycWcPfour'),('p5','clycWcPfive'),('p6','clycWcPsix'),('p7','clycWcPseven'),('p8','clycWcPeight'),('p9','clycWcPnine'),
       ('a','ClycWcA'),('b','ClycWcB'),('d','ClycWcD'),('e1','ClycWcE')]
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
def W(s,mt='m'): return '(fif (el-wff? %s %s) T NIL)'%(S(s),emit(mt))
preds='p1 p2 p3 p4 p5 p6 p7 p8 p9'.split()
step('setup',A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),*[A('(#$isa %s #$Collection)'%x,UV) for x in 'c1 c2 k1'.split()],A('(#$genls k1 c1)',UV),
     *[A('(#$isa %s #$BinaryPredicate)'%x,UV) for x in preds+['r']],*[A('(#$arg%dIsa %s #$Thing)'%(n,x),UV) for x in preds+['r'] for n in (1,2)],
     *[A('(#$isa %s #$Individual)'%x,UV) for x in 'a b d e1'.split()],A('(#$isa a c1)'),A('(#$isa b c2)'),A('(r a b)'))
step('argsnotisa',A('(#$argsNotIsa p1 c1)',UV),A('(p1 a d)'),A('(p1 d a)'),A('(p1 b d)'),W('(p1 a d)'),W('(p1 b d)'),Q('(p1 ?X ?Y)'))
step('arg2notisa',A('(#$arg2NotIsa p2 c1)',UV),A('(p2 d a)'),A('(p2 a d)'),A('(p2 d b)'),W('(p2 d a)'),Q('(p2 ?X ?Y)'))
step('arg1notgenl',A('(#$arg1NotGenl p3 c1)',UV),A('(p3 k1 d)'),A('(p3 c1 d)'),A('(p3 c2 d)'),A('(p3 a d)'),W('(p3 k1 d)'),Q('(p3 ?X ?Y)'))
step('interargnotisa',A('(#$interArgNotIsa1-2 p4 c1 c2)',UV),A('(p4 a b)'),A('(p4 a d)'),A('(p4 d b)'),A('(p4 b a)'),W('(p4 a b)'),Q('(p4 ?X ?Y)'))
step('interargreln',A('(#$interArgReln1-2 p5 r)',UV),A('(p5 a b)'),A('(p5 b a)'),A('(p5 a d)'),W('(p5 b a)'),W('(p5 a b)'),Q('(p5 ?X ?Y)'))
step('interargdisjoint',A('(#$interArgDisjoint p6 1 2)',UV),A('(#$disjointWith c1 c2)',UV),A('(p6 c1 c2)'),A('(p6 c1 k1)'),A('(p6 c1 c1)'),A('(p6 a b)'),W('(p6 c1 k1)'),Q('(p6 ?X ?Y)'))
step('argelementof',A('(#$argElementOf p7 1 (#$TheSet a b))',UV),A('(p7 a d)'),A('(p7 d a)'),A('(p7 b b)'),W('(p7 d a)'),Q('(p7 ?X ?Y)'),A('(#$argElementOf p7 2 c1)',UV),A('(p7 a a)'),A('(p7 a b)'),Q('(p7 ?X ?Y)'))
step('antisymmetric',A('(#$antiSymmetricInArgs p8 1 2)',UV),A('(p8 a b)'),A('(p8 b a)'),A('(p8 a a)'),Q('(p8 ?X ?Y)'),Q('(#$not (p8 b a))'),Q('(#$isa p8 #$AntiSymmetricBinaryPredicate)'))
step('interargformat',A('(#$interArgFormat1-2 p9 c1 #$SingleEntry)',UV),A('(p9 a b)'),A('(p9 a d)'),A('(p9 d a)'),A('(p9 d b)'),Q('(p9 a ?Y)'),Q('(p9 d ?Y)'))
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

import re,sys
# hlrules: backward rules that conclude other predicates the engine treats
# itself (#$genlPreds, #$disjointWith, #$equals, #$different, #$genlInverse,
# #$negationPreds, #$quotedIsa, #$admittedArgument), with and without
# :allow-hl-predicate-transformation?, and what follows from the conclusion.
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='hlrules'
terms=[('m','ClycHrMt'),('t','clycHrTrig'),('p','clycHrP'),('q','clycHrQ'),('r','clycHrR'),('c1','ClycHrColOne'),('c2','ClycHrColTwo'),('a','ClycHrA'),('b','ClycHrB'),('d','ClycHrD')]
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


def P(extra=''): return '(:max-transformation-depth 1 :max-time 20%s)'%extra
TD=P(); HL=P(' :allow-hl-predicate-transformation? t')
def Q3(s): return ' '.join([Q(s),Q(s,'m',TD),Q(s,'m',HL)])
step('setup',A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa t #$UnaryPredicate)',UV),A('(#$arg1Isa t #$Thing)',UV),
     *[A('(#$isa %s #$BinaryPredicate)'%x,UV) for x in 'p q r'.split()],*[A('(#$arg%dIsa %s #$Thing)'%(k,x),UV) for x in 'p q r'.split() for k in (1,2)],
     *[A('(#$isa %s #$Collection)'%x,UV) for x in 'c1 c2'.split()],*[A('(#$isa %s #$Individual)'%x,UV) for x in 'a b d'.split()],A('(t a)'),A('(p a b)'),A('(#$isa d c1)'))
step('genlpreds',A('(#$implies (t ?X) (#$genlPreds p q))'),Q3('(#$genlPreds p q)'),Q3('(#$genlPreds p ?Y)'),Q3('(q a b)'))
step('genlinverse',A('(#$implies (t ?X) (#$genlInverse p r))'),Q3('(#$genlInverse p r)'),Q3('(r b a)'))
step('disjoint',A('(#$implies (t ?X) (#$disjointWith c1 c2))'),Q3('(#$disjointWith c1 c2)'),Q3('(#$disjointWith c2 c1)'),Q3('(#$not (#$isa d c2))'))
step('equals',A('(#$implies (t ?X) (#$equals ?X b))'),Q3('(#$equals a b)'),Q3('(#$equals a ?Y)'),Q3('(#$equals b a)'))
step('different',A('(#$implies (p ?X ?Y) (#$different ?X d))'),Q3('(#$different a d)'),Q3('(#$different a a)'))
step('negpreds',A('(#$implies (t ?X) (#$negationPreds p r))'),Q3('(#$negationPreds p r)'),Q3('(#$not (r a b))'))
step('quotedisa',A('(#$implies (t ?X) (#$quotedIsa ?X c2))'),Q3('(#$quotedIsa a c2)'),Q3('(#$quotedIsa ?X c2)'))
step('arity',A('(#$implies (t ?X) (#$arg1Genl r c1))'),Q3('(#$arg1Genl r c1)'),Q3('(#$arg1Genl r ?C)'),Q3('(#$termOfUnit ?X (#$JuvenileFn c1))'))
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

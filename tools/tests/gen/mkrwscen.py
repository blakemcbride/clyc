import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='rwscen'
terms=[(n,'ClycRw'+n.capitalize()) for n in 'm k a b c d f g h i j'.split()]+[(n,'clycRw'+n.capitalize()) for n in 'r u r3'.split()]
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
def Q(s,mt='m',props=''): return '(length (new-cyc-query %s %s%s))'%(S(s),(S(mt) if mt.startswith('(') else emit(mt)),' (quote %s)'%props if props else '')
steps=[]
def step(tag,*forms): steps.append('(pr (list :%s %s))'%(tag,' '.join(forms)))
UV='#$UniversalVocabularyMt'
D1='(:max-transformation-depth 1)'
FW='(:direction :forward)'
def N(pred,mt='m'): return Q('(%s ?X ?Y)'%pred,mt)


# rewriteOf propagation: what is carried over, in which order, and what goes when a fact or the rewriteOf is removed
def qs(*l): return [Q(q) for q in l]
def pairs(): return '(clet ((r nil)) (cdolist (x (list *a* *b* *c* *d* *f* *g* *h* *i* *j*)) (cdolist (y (list *a* *b* *c* *d* *f* *g* *h* *i* *j*)) (pwhen (find-assertion-cycl (list *r* x y) *m*) (cpush (list x y) r)))) (nreverse r))'
def us(): return '(clet ((r nil)) (cdolist (x (list *a* *b* *c* *d* *f* *g* *h* *i* *j*)) (pwhen (find-assertion-cycl (list *u* x) *m*) (cpush x r)) (pwhen (find-assertion-cycl (list #$isa x *k*) *m*) (cpush (list x) r))) (nreverse r))'
step('setup',A('(#$isa r3 #$TernaryPredicate)',UV),A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa r #$BinaryPredicate)',UV),A('(#$isa u #$UnaryPredicate)',UV),A('(#$isa k #$Collection)',UV))
step('one',A('(r g d)'),A('(#$rewriteOf d g)'),*qs('(r d d)','(r d g)','(r g g)','(r ?X ?Y)'),pairs())
step('two',A('(#$rewriteOf c d)'),*qs('(r c c)','(r g c)','(r d c)','(r c d)','(r c g)','(r ?X ?Y)'),pairs())
step('add',A('(r g h)'),*qs('(r d h)','(r c h)','(r ?X ?Y)'),pairs())
step('add2',A('(r h g)'),*qs('(r h d)','(r h c)','(r ?X ?Y)'),pairs())
step('un',U('(r g h)'),*qs('(r d h)','(r c h)','(r ?X ?Y)'),pairs())
step('self',A('(r f f)'),A('(#$rewriteOf b f)'),*qs('(r b b)','(r b f)','(r f b)','(r ?X ?Y)'),pairs())
step('unary',A('(u g)'),A('(#$isa g k)'),*qs('(u d)','(u c)','(#$isa d k)','(#$isa c k)'),us())
step('after',A('(#$rewriteOf j i)'),A('(#$rewriteOf i a)'),A('(r a h)'),A('(u a)'),*qs('(r i h)','(r j h)','(u i)','(u j)'),pairs(),us())
step('neg',A('(#$not (u f))'),A('(#$not (r g a))'),*qs('(#$not (u b))','(#$not (r d a))','(#$not (u ?X))','(#$not (r ?X ?Y))'))
step('unrw',U('(#$rewriteOf d g)'),*qs('(r d d)','(r c c)','(r g c)','(r h d)','(r h c)','(u d)','(u c)','(r ?X ?Y)'),pairs(),us())
step('eq',A('(#$equals j h)'),A('(u h)'),A('(r3 a h g)'),A('(r3 h a g)'),A('(r3 a g h)'),*qs('(r a j)','(r j g)','(u j)','(r i j)','(r3 a j g)','(r3 j a g)','(r3 a g j)','(r ?X j)','(r j ?X)','(#$equals j ?X)'),pairs(),us())
step('eq2',A('(#$rewriteOf b h)'),*qs('(r a b)','(r b g)','(u b)','(r3 a b g)','(r3 b a g)','(r3 a g b)','(r a f)','(r3 a f g)','(r3 a g f)','(#$equals f ?X)','(#$different a b)','(#$different a g)'),pairs(),us())
step('kill',*['(cyc-kill *%s*)'%v_ for v_,_ in terms])
creates=['(csetq *%s* (cyc-create-new-ephemeral "%s"))'%t for t in terms]
body=creates+steps
open(T+name+'-steps.txt','w').write('\n'.join(body)+'\n')
hdr=['(in-package :clyc)',';; The same steps as %s-server.subl, both made from %s-steps.txt. Compare the (:TAG ...) lines.'%(name,name),
'(setf *inference-debug?* nil *print-circle* nil *print-pretty* nil *read-default-float-format* (quote double-float))',
"(defmacro pr (form) `(handler-case (print ,form) (error (e) (print (list :error ',(second form) (remove #\\Newline (princ-to-string e)))))))",
' '.join('(defvar *%s* nil)'%v for v,_ in terms)]
open(T+name+'-clyc.lisp','w').write('\n'.join(hdr+body)+'\n')
open(T+name+'-server.subl','w').write('\n'.join(l.replace('(pr ','(print ',1) if l.startswith('(pr ') else l for l in body)+'\n(halt-cyc-image)\n')

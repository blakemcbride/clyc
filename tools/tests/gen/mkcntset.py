import re,sys
# cntset: what #$assertionCountForTermsInSet counts: the count for a new term
# after each kind of assertion that mentions it (a fact, the same fact in a
# second microtheory, a comment, a backward fact, a rule, a function term, a
# deduced fact, a negated fact), asked with every microtheory in view and in
# two microtheories, beside the size of the term's index.
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='cntset'
terms=[('m','ClycCsMt'),('m2','ClycCsMtTwo'),('p','clycCsP'),('q','clycCsQ'),('f','ClycCsFn'),('a','ClycCsA'),('b','ClycCsB'),('d','ClycCsD'),('g','ClycCsG')]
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
def counts(tag):
    step(tag,*[QA('(#$assertionCountForTermsInSet ?N (#$TheSet a))',mt) for mt in (PSC,'m','m2',BK)],F('num-index','a'),
         QA('(#$assertionCountForTermsInSet ?N (#$TheSet a b))',PSC),QA('(#$assertionCountForTermsInSet ?N (#$TheSet b))',PSC),F('num-index','b'))
step('setup',A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa m2 #$Microtheory)',UV),A('(#$genlMt m2 #$BaseKB)',UV),
     *[A('(#$isa %s #$BinaryPredicate)'%x,UV) for x in 'pq'],*[A('(#$arg%dIsa %s #$Thing)'%(n,x),UV) for x in 'pq' for n in (1,2)],
     A('(#$isa f #$UnaryFunction)',UV),A('(#$isa f #$ReifiableFunction)',UV),A('(#$arg1Isa f #$Thing)',UV),A('(#$resultIsa f #$Individual)',UV),
     *[A('(#$isa %s #$Individual)'%x,UV) for x in 'b d g'.split()])
counts('none')
step('isa',A('(#$isa a #$Individual)',UV)); counts('c1')
step('fact',A('(p a b)')); counts('c2')
step('same-in-m2',A('(p a b)','m2')); counts('c3')
step('comment',A('(#$comment a "a new term")',UV)); counts('c4')
step('backward',A('(p a d)','m','(:direction :backward)')); counts('c5')
step('arg2',A('(p d a)')); counts('c6')
step('rule',A('(#$implies (p ?X a) (q a ?X))')); counts('c7')
step('nart',A('(p d (f a))')); counts('c8')
step('nart-arg1',A('(p (f a) g)')); counts('c9')
step('forward-rule',A('(#$implies (p ?X g) (q ?X g))','m','(:direction :forward)'),A('(p a g)')); counts('c10')
step('negated',A('(#$not (q a d))')); counts('c11')
step('monotonic',A('(q a b)','m','(:strength :monotonic)')); counts('c12')
step('quoted',A('(#$quotedIsa a #$CycLReifiableDenotationalTerm)',UV)); counts('c13')
step('gone',U('(p a b)'),U('(#$comment a "a new term")',UV)); counts('c14')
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

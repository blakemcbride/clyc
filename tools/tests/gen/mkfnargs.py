import re,sys
# fnargs: the arguments of a function term inside a fact or a rule held to
# the function's argument types: a right and a wrong individual, a string or
# a number where a collection instance is wanted, a variable whose type from
# the rule's other literals fits, does not fit or is disjoint, a function
# term inside a function term; for a reifiable and an unreifiable function.
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='fnargs'
terms=[('m','ClycFaMt'),('c','ClycFaC'),('c2','ClycFaCtwo'),('f','ClycFaFn'),('fu','ClycFaUFn'),('g','ClycFaGFn'),('p','clycFaP'),('p2','clycFaPtwo'),('q','clycFaQ'),('n','clycFaN'),('a','ClycFaA'),('b','ClycFaB'),('d','ClycFaD')]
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
step('setup',A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa c #$Collection)',UV),A('(#$isa c2 #$Collection)',UV),A('(#$disjointWith c c2)',UV),
     *[x for fn,kind in (('f','#$ReifiableFunction'),('fu','#$UnreifiableFunction')) for x in (A('(#$isa %s #$BinaryFunction)'%fn,UV),A('(#$isa %s %s)'%(fn,kind),UV),A('(#$arg1Isa %s c)'%fn,UV),A('(#$arg2Isa %s #$Integer)'%fn,UV),A('(#$resultIsa %s c)'%fn,UV))],
     A('(#$isa g #$UnaryFunction)',UV),A('(#$isa g #$ReifiableFunction)',UV),A('(#$arg1Isa g c2)',UV),A('(#$resultIsa g c2)',UV),
     *[A('(#$isa %s #$UnaryPredicate)'%x,UV) for x in 'p p2 q'.split()],A('(#$arg1Isa p c)',UV),A('(#$arg1Isa p2 c2)',UV),A('(#$arg1Isa q #$Thing)',UV),
     A('(#$isa n #$BinaryPredicate)',UV),A('(#$arg1Isa n #$Thing)',UV),A('(#$arg2Isa n #$Integer)',UV),
     A('(#$isa a c)',UV),A('(#$isa b c2)',UV),A('(#$isa d #$Individual)',UV))
for fn in ('f','fu'):
    step('facts-'+fn,*[A('(q (%s %s))'%(fn,args)) for args in ['a 5','b 5','d 5','a "x"','a 5.5','a d','a -3','"s" 5','#$Dog 5','(%s a 1) 2'%fn,'(g b) 2','(g a) 2','a (#$PlusFn 1 2)','a']],QA('(q ?X)'))
    step('rules-'+fn,*[A(r) for r in ['(#$implies (p ?X) (q (%s ?X 5)))'%fn,'(#$implies (p2 ?X) (q (%s ?X 6)))'%fn,'(#$implies (q ?X) (q (%s ?X 7)))'%fn,'(#$implies (n ?X ?K) (q (%s a ?K)))'%fn,'(#$implies (p ?K) (q (%s a ?K)))'%fn,
        '(#$implies (p ?X) (q (%s a "y")))'%fn,'(#$implies (p ?X) (q (%s b 8)))'%fn,'(#$implies (q (%s ?X 9)) (p ?X))'%fn,'(#$implies (q (%s ?X 9)) (p2 ?X))'%fn,'(#$implies (#$and (p ?X) (n ?X ?K)) (q (%s (%s ?X ?K) ?K)))'%(fn,fn)]])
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

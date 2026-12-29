import re,sys
# selfinv: a predicate that is its own #$genlInverse, and a rule that concludes it.
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='selfinv'
terms=[('m','ClycSvMt'),('r','clycSvR'),('r2','clycSvRtwo'),('p','clycSvP'),('a','ClycSvA'),('b','ClycSvB'),('d','ClycSvD')]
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
def QA(s,mt='m',props=''): return '(names (new-cyc-query %s %s%s))'%(S(s),emit(mt),' (quote %s)'%props if props else '')
TD='(:max-transformation-depth 1 :max-time 20)'
step('setup',A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),*[A('(#$isa %s #$BinaryPredicate)'%x,UV) for x in 'r r2'.split()],*[A('(#$arg%dIsa %s #$Thing)'%(n,x),UV) for x in 'r r2'.split() for n in (1,2)],
     A('(#$isa p #$UnaryPredicate)',UV),A('(#$arg1Isa p #$Thing)',UV),*[A('(#$isa %s #$Individual)'%x,UV) for x in 'a b d'.split()],A('(p a)'),A('(r b d)'))
step('before',A('(#$implies (p ?X) (r ?X b))'),A('(#$implies (p ?X) (r2 ?X d))'),QA('(r ?X ?Y)'),QA('(r ?X ?Y)','m',TD),QA('(r2 ?X ?Y)','m',TD))
step('selfinverse',A('(#$genlInverse r r)',UV),QA('(r ?X ?Y)'),QA('(r ?X ?Y)','m',TD),Q('(r b a)','m',TD),Q('(r d b)'),QA('(r b ?Y)','m',TD))
step('otherinverse',A('(#$genlInverse r2 r)',UV),QA('(r ?X ?Y)','m',TD),Q('(r d a)','m',TD),QA('(r d ?Y)','m',TD))
step('exists',A('(#$implies (p ?X) (#$thereExists ?Y (r2 ?X ?Y)))'),Q('(r2 ?X ?Y)','m',TD),Q('(r ?X ?Y)','m',TD),Q('(r ?X a)','m',TD),Q('(r2 a ?Y)','m',TD))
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

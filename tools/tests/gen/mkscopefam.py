import re,sys
# scopefam: the scoping relations few tests use: #$thereExistRange with a
# range, #$TheOneOf as a term, beside the three counted quantifiers on the
# same facts.
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='scopefam'
terms=[('m','ClycSfMt'),('p','clycSfP'),('q','clycSfQ'),('a','ClycSfA'),('b','ClycSfB'),('c','ClycSfC')]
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
step('setup',A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa p #$UnaryPredicate)',UV),A('(#$arg1Isa p #$Thing)',UV),A('(#$isa q #$BinaryPredicate)',UV),A('(#$arg1Isa q #$Thing)',UV),A('(#$arg2Isa q #$Thing)',UV),
     *[A('(#$isa %s #$Individual)'%x,UV) for x in 'a b c'.split()],A('(p a)'),A('(p b)'),A('(q a b)'))
step('counted',Q('(#$thereExistExactly 2 ?X (p ?X))'),Q('(#$thereExistExactly 3 ?X (p ?X))'),Q('(#$thereExistAtLeast 2 ?X (p ?X))'),Q('(#$thereExistAtLeast 3 ?X (p ?X))'),Q('(#$thereExistAtMost 2 ?X (p ?X))'),Q('(#$thereExistAtMost 1 ?X (p ?X))'))
step('range',W('(#$thereExistRange #$Many-Quant ?X (p ?X))'),Q('(#$thereExistRange #$Many-Quant ?X (p ?X))'),W('(#$thereExistRange 2 ?X (p ?X))'),Q('(#$thereExistRange 2 ?X (p ?X))'),W('(#$thereExistRange (#$Unity 1 3) ?X (p ?X))'),Q('(#$thereExistRange (#$Unity 1 3) ?X (p ?X))'),Q('(#$thereExistRange (#$Unity 3 5) ?X (p ?X))'),Q('(#$isa #$Many-Quant #$NonNegativeIntegerRange)'),Q('(#$isa 2 #$NonNegativeIntegerRange)'),Q('(#$isa (#$Unity 1 3) #$NonNegativeIntegerRange)'))
step('range-assert',A('(#$thereExistRange #$Many-Quant ?X (q b ?X))'),Q('(#$thereExistRange #$Many-Quant ?X (q b ?X))'),Q('(q b ?X)'),A('(#$thereExistRange 2 ?X (q c ?X))'),Q('(q c ?X)'),Q('(#$thereExistRange 2 ?X (q c ?X))'))
step('theoneof',W('(q (#$TheOneOf ?X (p ?X)) b)'),Q('(q (#$TheOneOf ?X (q ?X b)) b)'),Q('(#$isa (#$TheOneOf ?X (p ?X)) #$Individual)'),Q('(#$isa (#$TheOneOf ?X (p ?X)) ?C)'),Q('(#$equals ?Y (#$TheOneOf ?X (q ?X b)))'),A('(q (#$TheOneOf ?X (q ?X b)) c)'),Q('(q ?W c)'),Q('(q a c)'))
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

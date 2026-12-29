import re,sys
# rulesel: :allowed-rules and :forbidden-rules with lists of rules (the
# proof-checker mode), on two rules for one predicate and a chain of two.
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='rulesel'
terms=[('m','ClycRsMt'),('p','clycRsP'),('a1','clycRsAone'),('a2','clycRsAtwo'),('b1','clycRsBone'),('x','ClycRsX'),('y','ClycRsY'),('z','ClycRsZ')]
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


R1='(#$implies (a1 ?X) (p ?X))'
R2='(#$implies (a2 ?X) (p ?X))'
R3='(#$implies (b1 ?X) (a1 ?X))'
def RA(r): return '(find-assertion-cycl %s %s)'%(S(r),emit('m'))
def QP(s,depth,key=None,rules=None):
    props='(list :max-transformation-depth %d'%depth
    if key: props+=' %s (list %s)'%(key,' '.join(RA(r) for r in rules))
    props+=')'
    return '(names (new-cyc-query %s %s %s))'%(S(s),emit('m'),props)
def QL(s,depth,extra): return '(length (new-cyc-query %s %s (quote (:max-transformation-depth %d %s))))'%(S(s),emit('m'),depth,extra)
step('setup',A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),*[A('(#$isa %s #$UnaryPredicate)'%x,UV) for x in 'p a1 a2 b1'.split()],*[A('(#$arg1Isa %s #$Thing)'%x,UV) for x in 'p a1 a2 b1'.split()],
     *[A('(#$isa %s #$Individual)'%x,UV) for x in 'x y z'.split()],A(R1),A(R2),A(R3),A('(a1 x)'),A('(a2 y)'),A('(b1 z)'),'(fif (assertion-p %s) T NIL)'%RA(R1))
step('plain',QP('(p ?X)',1),QP('(p ?X)',2))
step('allowed',QP('(p ?X)',1,':allowed-rules',[R1]),QP('(p ?X)',1,':allowed-rules',[R2]),QP('(p ?X)',1,':allowed-rules',[R1,R2]),QP('(p ?X)',2,':allowed-rules',[R1]),QP('(p ?X)',2,':allowed-rules',[R1,R3]),QP('(p ?X)',2,':allowed-rules',[R3]),QP('(p ?X)',2,':allowed-rules',[R2,R3]))
step('forbidden',QP('(p ?X)',1,':forbidden-rules',[R1]),QP('(p ?X)',1,':forbidden-rules',[R2]),QP('(p ?X)',1,':forbidden-rules',[R1,R2]),QP('(p ?X)',2,':forbidden-rules',[R1]),QP('(p ?X)',2,':forbidden-rules',[R3]),QP('(p ?X)',2,':forbidden-rules',[R2,R3]))
step('keywords',QL('(p ?X)',2,':allowed-rules :all'),QL('(p ?X)',2,':allowed-rules nil'),QL('(p ?X)',2,':forbidden-rules :none'),QL('(p ?X)',2,':forbidden-rules nil'))
step('closed',QP('(p x)',1,':allowed-rules',[R2]),QP('(p x)',1,':allowed-rules',[R1]),QP('(p z)',2,':forbidden-rules',[R3]),QP('(p z)',2,':allowed-rules',[R1,R3]),QP('(a1 ?X)',1,':allowed-rules',[R1]),QP('(a1 ?X)',1,':forbidden-rules',[R3]))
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

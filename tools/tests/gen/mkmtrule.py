import re,sys
# mtrule: rules that conclude #$genlMt, and what follows from the link.
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='mtrule'
terms=[('m1','ClycMrMtOne'),('m2','ClycMrMtTwo'),('m3','ClycMrMtThree'),('m4','ClycMrMtFour'),('p','clycMrP'),('q','clycMrQ'),('a','ClycMrA')]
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


def P(extra): return '(:max-transformation-depth 1 :max-time 20%s)'%extra
TD=P(''); HL=P(' :allow-hl-predicate-transformation? t')
def Q3(s,mt): return ' '.join([Q(s,mt),Q(s,mt,TD),Q(s,mt,HL)])
step('setup',*[A('(#$isa %s #$Microtheory)'%x,UV) for x in 'm1 m2 m3 m4'.split()],*[A('(#$genlMt %s #$BaseKB)'%x,UV) for x in 'm1 m2 m3 m4'.split()],A('(#$genlMt m2 m3)',UV),
     *[A('(#$isa %s #$UnaryPredicate)'%x,UV) for x in 'p q'.split()],*[A('(#$arg1Isa %s #$Thing)'%x,UV) for x in 'p q'.split()],A('(#$isa a #$Individual)',UV),A('(p m1)',UV),A('(q a)','m2'),A('(#$not (p m4))',UV))
step('concl',A('(#$implies (p ?M) (#$genlMt ?M m2))',UV),Q3('(#$genlMt m1 m2)',UV),Q3('(#$genlMt m1 m3)',UV),Q3('(#$genlMt ?M m2)',UV),Q3('(#$genlMt m4 m2)',UV),Q3('(q a)','m1'),Q('(#$ist m1 (q a))',UV,HL))
step('neg',Q3('(#$not (#$genlMt m4 m2))',UV),Q3('(#$not (#$genlMt m1 m2))',UV),A('(#$implies (p ?M) (#$not (#$genlMt ?M m4)))',UV),Q3('(#$not (#$genlMt m1 m4))',UV))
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

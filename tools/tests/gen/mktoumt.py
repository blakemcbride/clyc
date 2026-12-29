import re,sys
# toumt: where a conclusion drawn from a function term's #$termOfUnit fact is
# put, when the term's argument has the required type only in a lower
# microtheory (m below BaseKB, m2 below m, m3 a sibling of m), and the result
# types the term gets there.
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='toumt'
terms=[('m','ClycTmMt'),('m2','ClycTmMtTwo'),('m3','ClycTmMtThree'),('f','ClycTmFn'),('g','ClycTmTwoFn'),('u','clycTmU'),('u2','clycTmU2'),('col','ClycTmCol'),('col2','ClycTmColTwo'),('res','ClycTmRes'),('a','ClycTmA'),('b','ClycTmB'),('c','ClycTmC'),('d','ClycTmD'),('e1','ClycTmE')]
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
BK='#$BaseKB'
FW='(:direction :forward)'
ALL=[BK,'m','m2','m3']
step('setup',*[A('(#$isa %s #$Microtheory)'%x,UV) for x in ('m','m2','m3')],A('(#$genlMt m #$BaseKB)',UV),A('(#$genlMt m2 m)',UV),A('(#$genlMt m3 #$BaseKB)',UV),
     *[A('(#$isa %s #$Collection)'%x,UV) for x in ('col','col2','res')],*[A('(#$isa %s #$Individual)'%x,UV) for x in 'a b c d e1'.split()],
     *[x for p in ('u','u2') for x in (A('(#$isa %s #$UnaryPredicate)'%p,UV),A('(#$arg1Isa %s #$Thing)'%p,UV))],
     A('(#$isa f #$UnaryFunction)',UV),A('(#$isa f #$ReifiableFunction)',UV),A('(#$arg1Isa f col)',UV),A('(#$resultIsa f res)',UV),
     A('(#$isa g #$BinaryFunction)',UV),A('(#$isa g #$ReifiableFunction)',UV),A('(#$arg1Isa g col)',UV),A('(#$arg2Isa g col2)',UV),A('(#$resultIsa g res)',UV),
     A('(#$isa a col)',UV),A('(#$isa b col)','m'),A('(#$isa c col)','m2'),A('(#$isa d col)','m3'),A('(#$isa a col2)','m3'),A('(#$isa b col2)','m2'),A('(#$isa e1 col)','m'),A('(#$isa e1 col)','m3'),
     A('(#$implies (#$termOfUnit ?N ?FORMULA) (u2 ?N))',UV,FW))
step('terms',*[A('(u (f %s))'%x,'m2') for x in 'a b c d e1'.split()],*[QA('(u2 (f ?X))',mt) for mt in ALL],*[QA('(#$isa (f ?X) res)',mt) for mt in ALL])
step('binary',*[A('(u (g %s))'%x,'m2') for x in ['a a','b b','b a','a b','e1 a']],*[QA('(u2 (g ?X ?Y))',mt) for mt in ALL],*[QA('(#$isa (g ?X ?Y) res)',mt) for mt in ALL])
step('later',A('(#$isa d col)',UV),QA('(u2 (f ?X))',BK),A('(u (f d))','m3'),QA('(u2 (f ?X))',BK),U('(#$isa b col)','m'),QA('(u2 (f ?X))','m'),QA('(#$isa (f ?X) res)','m'))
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

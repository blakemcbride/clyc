import re,sys
# mtspec: a predicate below #$genlMt: does a fact of it link the
# microtheories (own predicate, and #$genlMtForMetaphorInterpretation whose
# after-adding hook is propagate-to-genlmt).
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='mtspec'
terms=[('m1','ClycMsMtOne'),('m2','ClycMsMtTwo'),('m3','ClycMsMtThree'),('m4','ClycMsMtFour'),('g','clycMsGenlMt'),('q','clycMsQ'),('a','ClycMsA'),('b','ClycMsB')]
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


def FG(s,mt='m'): return '(fif (find-gaf %s %s) T NIL)'%(S(s),emit(mt))
TD='(:max-transformation-depth 1 :max-time 20)'
step('setup',*[A('(#$isa %s #$Microtheory)'%x,UV) for x in 'm1 m2 m3 m4'.split()],*[A('(#$genlMt %s #$BaseKB)'%x,UV) for x in 'm1 m2 m3 m4'.split()],
     A('(#$isa g #$BinaryPredicate)',UV),A('(#$arg1Isa g #$Microtheory)',UV),A('(#$arg2Isa g #$Microtheory)',UV),A('(#$genlPreds g #$genlMt)',UV),
     A('(#$isa q #$UnaryPredicate)',UV),A('(#$arg1Isa q #$Thing)',UV),A('(#$isa a #$Individual)',UV),A('(#$isa b #$Individual)',UV),A('(q a)','m2'),A('(q b)','m4'))
step('own',A('(g m1 m2)',UV),Q('(#$genlMt m1 m2)',UV),Q('(#$genlMt m1 ?M)',UV),Q('(q a)','m1'),Q('(q ?X)','m1'),Q('(q ?X)','m1',TD),'(fif (genl-mt? *m1* *m2*) T NIL)',FG('(#$genlMt m1 m2)',UV))
step('own-gone',U('(g m1 m2)',UV),Q('(#$genlMt m1 m2)',UV),Q('(q a)','m1'),'(fif (genl-mt? *m1* *m2*) T NIL)')
step('metaphor',A('(#$isa m3 #$ApplicationContext)',UV),A('(#$isa m4 #$ApplicationContext)',UV),A('(#$genlMtForMetaphorInterpretation m3 m4)',UV),Q('(#$genlMt m3 m4)',UV),Q('(q b)','m3'),Q('(q ?X)','m3'),'(fif (genl-mt? *m3* *m4*) T NIL)',FG('(#$genlMt m3 m4)',UV),FG('(#$genlMt m3 m4)','#$BaseKB'))
step('metaphor-gone',U('(#$genlMtForMetaphorInterpretation m3 m4)',UV),Q('(#$genlMt m3 m4)',UV),Q('(q b)','m3'),'(fif (genl-mt? *m3* *m4*) T NIL)',FG('(#$genlMt m3 m4)',UV))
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

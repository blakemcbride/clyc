import re,sys
# mtforms3: #$genlMt between microtheories with a time. Links asserted from
# and to a microtheory at a time, in four spellings; then what is seen from
# the lower microtheory, plain and at times, of facts in the upper one.
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='mtforms3'
terms=[('m','ClycMhMt'),('m2','ClycMhMtTwo'),('m3','ClycMhMtThree'),('m4','ClycMhMtFour'),('m5','ClycMhMtFive'),('p','clycMhP')]+[(x,'ClycMh'+x.upper()) for x in 'a b c d e1 g'.split()]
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


def P(x): return parse(tok(x))
def QA(s,mt='m',props=''): return '(names (new-cyc-query %s %s%s))'%(S(s),emit(mt),' (quote %s)'%props if props else '')
Y='(#$YearFn 2000)'; Y1='(#$YearFn 2001)'; MAY='(#$MonthFn #$May (#$YearFn 2000))'
def TD(t,mt='m'): return '(#$MtSpace %s (#$MtTimeDimFn %s))'%(mt,t)
def TG(t,mt='m'): return '(#$MtSpace %s (#$MtTimeWithGranularityDimFn %s #$TimePoint))'%(mt,t)
step('setup',*[A('(#$isa %s #$Microtheory)'%x,UV) for x in 'm m2 m3 m4 m5'.split()],A('(#$genlMt m #$BaseKB)',UV),A('(#$isa p #$UnaryPredicate)',UV),A('(#$arg1Isa p #$Thing)',UV),*[A('(#$isa %s #$Individual)'%x,UV) for x in 'a b c d e1 g'.split()],
     A('(p a)','m'),A('(p b)',P(TD(Y))),A('(p c)',P(TG(Y))),A('(p d)',P(TD(Y1))),A('(p e1)',P(TG(Y1))))
step('links',A('(#$genlMt m2 m)',UV),A('(#$genlMt m3 %s)'%TD(Y),UV),A('(#$genlMt %s m)'%TD(Y,'m4'),UV),A('(#$genlMt %s %s)'%(TD(Y,'m5'),TD(Y)),UV),
     QA('(#$genlMt m3 ?X)',PSC),QA('(#$genlMt ?X m)',PSC),QA('(#$genlMt m4 ?X)',PSC),QA('(#$genlMt m5 ?X)',PSC),QA('(#$genlMt %s ?X)'%TD(Y,'m5'),PSC))
for mt in ['m2','m3','m4','m5']:
    step('from-'+mt,*[QA('(p ?X)',P(q)) for q in [mt,TD(Y,mt),TG(Y,mt),TD(MAY,mt),TD(Y1,mt)]])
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

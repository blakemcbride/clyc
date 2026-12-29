import re,sys
# mtforms: the ways a microtheory at a time can be written, what each is
# stored as and what sees what: the parts in another order, #$MtSpace with one
# part, a time dimension alone, two granularities, #$Null-TimeParameter, a
# time dimension given twice, one #$MtSpace inside another; each also as the
# microtheory of a question. (No #$MtUnionFn: the order of its members follows
# the new constants' random ids on both systems.)
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='mtforms'
terms=[('m','ClycMfMt'),('m2','ClycMfMtTwo'),('p','clycMfP')]+[(x,'ClycMf'+x.upper()) for x in 'a b c d e1 g h i1 j k'.split()]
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
Y='(#$YearFn 2000)'
forms=[('a','(#$MtSpace m (#$MtTimeDimFn %s))'%Y),('b','(#$MtSpace (#$MtTimeDimFn %s) m)'%Y),('c','(#$MtSpace m)'),('d','(#$MtTimeDimFn %s)'%Y),
       ('e1','(#$MtSpace m (#$MtTimeWithGranularityDimFn %s #$Null-TimeParameter))'%Y),('g','(#$MtSpace m (#$MtTimeWithGranularityDimFn %s #$CalendarDay))'%Y),
       ('h','(#$MtSpace m (#$MtTimeWithGranularityDimFn %s #$TimePoint))'%Y),('i1','(#$MtSpace m (#$MtTimeDimFn %s) (#$MtTimeDimFn %s))'%(Y,Y)),
       ('k','(#$MtSpace (#$MtSpace m (#$MtTimeDimFn %s)))'%Y)]
step('setup',A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa m2 #$Microtheory)',UV),A('(#$genlMt m2 #$BaseKB)',UV),A('(#$isa p #$UnaryPredicate)',UV),A('(#$arg1Isa p #$Thing)',UV),*[A('(#$isa %s #$Individual)'%x,UV) for x in 'a b c d e1 g h i1 j k'.split()])
for x,f in forms: step('assert-'+x,A('(p %s)'%x,P(f)),QA('(#$ist-Asserted ?M (p %s))'%x,PSC))
step('where',QA('(#$ist-Asserted ?M (p ?X))',PSC))
for n,(x,f) in enumerate(forms): step('ask-%s'%x,QA('(p ?X)',P(f)))
step('ask-others',QA('(p ?X)','m'),QA('(p ?X)','m2'),QA('(p ?X)',P('(#$MtSpace m (#$MtTimeDimFn (#$MonthFn #$May %s)))'%Y)),QA('(p ?X)',P('(#$MtSpace m (#$MtTimeWithGranularityDimFn (#$MonthFn #$May %s) #$CalendarDay))'%Y)),QA('(p ?X)',P('(#$MtSpace m (#$MtTimeWithGranularityDimFn (#$MonthFn #$May %s) #$CalendarYear))'%Y)),QA('(p ?X)',PSC))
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

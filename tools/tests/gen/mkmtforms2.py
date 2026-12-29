import re,sys
# mtforms2: granularities. Facts at the year 2000 given with #$CalendarDay,
# #$CalendarMonth, #$CalendarYear, #$TimePoint and with none, asked from May
# 2000, a day and the year itself with each granularity; then where a forward
# conclusion is put when its two facts have different granularities.
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='mtforms2'
terms=[('m','ClycMgMt'),('p','clycMgP'),('q','clycMgQ'),('s1','clycMgS')]+[(x,'ClycMg'+x.upper()) for x in 'a b c d e1 g h i1 j k l n'.split()]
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
FW='(:direction :forward)'
Y='(#$YearFn 2000)'; MAY='(#$MonthFn #$May (#$YearFn 2000))'; DAY='(#$DayFn 5 (#$MonthFn #$May (#$YearFn 2000)))'; SP='(#$TimeIntervalInclusiveFn (#$YearFn 1999) (#$YearFn 2001))'
def TD(t): return '(#$MtSpace m (#$MtTimeDimFn %s))'%t
def TG(t,g): return '(#$MtSpace m (#$MtTimeWithGranularityDimFn %s #$%s))'%(t,g)
facts=[('a',TG(Y,'CalendarDay')),('b',TG(Y,'CalendarMonth')),('c',TG(Y,'CalendarYear')),('d',TG(Y,'TimePoint')),('e1',TD(Y)),('g',TG(SP,'CalendarMonth'))]
asks=[TD(MAY)]+[TG(MAY,g) for g in ['TimePoint','CalendarSecond','CalendarDay','CalendarMonth','CalendarYear']]+[TD(Y)]+[TG(Y,g) for g in ['TimePoint','CalendarDay','CalendarMonth','CalendarYear']]+[TD(DAY),TG(DAY,'CalendarDay'),TG(DAY,'TimePoint'),TD(SP),TG(SP,'CalendarMonth')]
step('setup',A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),*[A('(#$isa %s #$UnaryPredicate)'%x,UV) for x in 'p q s1'.split()],*[A('(#$arg1Isa %s #$Thing)'%x,UV) for x in 'p q s1'.split()],*[A('(#$isa %s #$Individual)'%x,UV) for x in 'a b c d e1 g h i1 j k l n'.split()])
step('facts',*[A('(p %s)'%x,P(f)) for x,f in facts],QA('(#$ist-Asserted ?M (p ?X))',PSC))
for n,f in enumerate(asks): step('ask%02d'%n,QA('(p ?X)',P(f)))
step('forward',A('(#$implies (#$and (p ?X) (q ?X)) (s1 ?X))','m',FW),
     A('(p h)',P(TG(Y,'CalendarDay'))),A('(q h)',P(TG(Y,'TimePoint'))),A('(p i1)',P(TG(Y,'CalendarDay'))),A('(q i1)',P(TG(MAY,'CalendarDay'))),
     A('(p j)',P(TG(Y,'CalendarDay'))),A('(q j)',P(TG(Y,'CalendarMonth'))),A('(p k)',P(TG(Y,'CalendarDay'))),A('(q k)',P(TD(Y))),
     A('(p l)',P(TG(Y,'CalendarMonth'))),A('(q l)',P(TG(MAY,'TimePoint'))),A('(p n)',P(TG(Y,'CalendarYear'))),A('(q n)',P(TD(MAY))),QA('(#$ist-Asserted ?M (s1 ?X))',PSC))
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

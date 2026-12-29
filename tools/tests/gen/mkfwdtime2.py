import re,sys
# fwdtime2 (the same with times given with the granularity #$TimePoint, and mixed):
# fwdtime: where a forward conclusion is put when the rule and the facts are
# at different times: the rule over a span of years and the fact in a year
# inside it, outside it, in a span that overlaps, in a month inside, in a
# span around it, in the plain microtheory; a rule in the plain microtheory
# with two facts at different times; then the facts taken away again.
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='fwdtime2'
terms=[('m','ClycFuMt'),('r','clycFuR'),('p','clycFuP'),('r2','clycFuRtwo'),('q2','clycFuQtwo'),('p2','clycFuPtwo')]+[(x,'ClycFu'+x.upper()) for x in 'a b c d e1 g h i1 j k'.split()]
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


FW='(:direction :forward)'
def TM(t): return parse(tok('(#$MtSpace m (#$MtTimeDimFn %s))'%t))
Y=lambda n: '(#$YearFn %d)'%n
SP=lambda a,b: '(#$TimeIntervalInclusiveFn (#$YearFn %d) (#$YearFn %d))'%(a,b)
def QA(s,mt='m',props=''): return '(names (new-cyc-query %s %s%s))'%(S(s),emit(mt),' (quote %s)'%props if props else '')
def WHERE(pred): return QA('(#$ist-Asserted ?M (%s ?X))'%pred,PSC)
bins='r r2'.split(); uns='p q2 p2'.split()
step('setup',A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),*[A('(#$isa %s #$UnaryPredicate)'%x,UV) for x in uns],*[A('(#$arg1Isa %s #$Thing)'%x,UV) for x in uns],
     *[A('(#$isa %s #$BinaryPredicate)'%x,UV) for x in bins],*[A('(#$arg%dIsa %s #$Thing)'%(n,x),UV) for x in bins for n in (1,2)],*[A('(#$isa %s #$Individual)'%x,UV) for x in 'a b c d e1 g h i1 j k'.split()])
def TG(t): return parse(tok('(#$MtSpace m (#$MtTimeWithGranularityDimFn %s #$TimePoint))'%t))
def AT(pred): return ' '.join(Q('(%s ?X)'%pred,mt) for mt in ['m',TM(Y(1999)),TM(Y(2000)),TM(Y(2001)),TG(Y(2001)),TM(Y(2002)),TG(Y(2003)),TM(Y(2004)),TM('(#$MonthFn #$March (#$YearFn 2001))'),TG(SP(2000,2003)),TM(SP(2000,2003)),TG(SP(2002,2003)),PSC])
step('rule-in-span',A('(#$implies (r ?X ?Y) (p ?Y))',TG(SP(2000,2003)),FW),AT('p'))
step('fact-inside',A('(r a b)',TG(Y(2000))),WHERE('p'),AT('p'))
step('fact-outside',A('(r a c)',TG(Y(1999))),WHERE('p'),AT('p'))
step('fact-overlap',A('(r a d)',TG(SP(2002,2005))),WHERE('p'),AT('p'))
step('fact-month',A('(r a e1)',TG('(#$MonthFn #$March (#$YearFn 2001))')),WHERE('p'),AT('p'))
step('fact-plain',A('(r a g)','m'),WHERE('p'),AT('p'))
step('fact-around',A('(r a h)',TG(SP(1990,2010))),WHERE('p'),AT('p'))
step('fact-same',A('(r a i1)',TG(SP(2000,2003))),WHERE('p'),AT('p'))
step('fact-no-granularity',A('(r a j)',TM(Y(2001))),A('(r a k)',TM(SP(2000,2003))),WHERE('p'),AT('p'))
step('plain-rule-two-times',A('(#$implies (#$and (r2 ?X ?Y) (q2 ?Y)) (p2 ?Y))','m',FW),A('(r2 a b)',TG(Y(2000))),A('(q2 b)',TG(SP(2000,2003))),A('(r2 a c)',TG(Y(2000))),A('(q2 c)',TG(Y(2001))),
     A('(r2 a d)',TG(SP(2000,2002))),A('(q2 d)',TG(SP(2001,2003))),A('(r2 a j)','m'),A('(q2 j)',TG(Y(2001))),A('(r2 a k)',TM(Y(2001))),A('(q2 k)',TG(SP(2000,2003))),A('(r2 a h)',TG(Y(2001))),A('(q2 h)',TM(SP(2000,2003))),WHERE('p2'),AT('p2'))
step('retract',U('(r a b)',TG(Y(2000))),U('(r a d)',TG(SP(2002,2005))),U('(q2 b)',TG(SP(2000,2003))),WHERE('p'),WHERE('p2'),AT('p'),AT('p2'))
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

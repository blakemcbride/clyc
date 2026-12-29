import re,sys
# timevis: from which times a fact at a time with a granularity is seen, for
# times of many kinds (a year, a month, a quarter, a decade, a century, a
# span, an interval open at its start or its end, #$Always-TimeInterval,
# #$Now), and where a forward conclusion is put for such times. No fact at a
# quarter: the server refuses to assert at a #$QuarterFn time, as at a day.
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='timevis'
terms=[('m','ClycTvMt'),('p','clycTvP'),('r','clycTvR'),('s1','clycTvS')]+[(x,'ClycTv'+x.upper()) for x in 'a b c d e1 g h i1 j k'.split()]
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


def TM(t,mt='m'): return parse(tok('(#$MtSpace %s (#$MtTimeDimFn %s))'%(mt,t)))
def TG(t,mt='m'): return parse(tok('(#$MtSpace %s (#$MtTimeWithGranularityDimFn %s #$TimePoint))'%(mt,t)))
Y=lambda n: '(#$YearFn %d)'%n
MAR='(#$MonthFn #$March (#$YearFn 2000))'
SP=lambda a,b: '(#$TimeIntervalInclusiveFn (#$YearFn %d) (#$YearFn %d))'%(a,b)
def QA(s,mt='m',props=''): return '(names (new-cyc-query %s %s%s))'%(S(s),emit(mt),' (quote %s)'%props if props else '')
FW='(:direction :forward)'
times=[('a',Y(2000)),('b',MAR),('d','(#$DecadeFn 200)'),('e1','(#$CenturyFn 20)'),('g',SP(1999,2001)),('h','(#$IntervalEndedByFn (#$YearFn 2000))'),('i1','(#$IntervalStartedByFn (#$YearFn 1999))'),('j','#$Always-TimeInterval'),('k','(#$CenturyFn 21)')]
asks=[TM(Y(2000)),TM(MAR),TG(MAR),TM('(#$DayFn 5 (#$MonthFn #$March (#$YearFn 2000)))'),TM(Y(1999)),TM(Y(2005)),TM('(#$QuarterFn 1 (#$YearFn 2000))'),TM('(#$DecadeFn 200)'),TM('(#$CenturyFn 20)'),TM('(#$CenturyFn 21)'),TM('#$Now'),TM('#$Always-TimeInterval'),TM('(#$IntervalStartedByFn (#$YearFn 2000))'),TM(SP(2000,2000)),'m',PSC]
step('setup',A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),*[A('(#$isa %s #$UnaryPredicate)'%x,UV) for x in 'p s1'.split()],*[A('(#$arg1Isa %s #$Thing)'%x,UV) for x in 'p s1'.split()],
     A('(#$isa r #$BinaryPredicate)',UV),A('(#$arg1Isa r #$Thing)',UV),A('(#$arg2Isa r #$Thing)',UV),*[A('(#$isa %s #$Individual)'%x,UV) for x in 'a b c d e1 g h i1 j k'.split()])
step('facts',*[A('(p %s)'%x,TG(t)) for x,t in times])
for n,mt in enumerate(asks): step('ask%02d'%n,QA('(p ?X)',mt))
step('plain-facts',*[A('(r %s %s)'%(x,x),TM(t)) for x,t in times],*[Q('(r ?X ?Y)',mt) for mt in asks])
step('forward',A('(#$implies (#$and (p ?X) (r ?X ?Y)) (s1 ?X))','m',FW),QA('(#$ist-Asserted ?M (s1 ?X))',PSC))
step('forward2',A('(#$implies (p ?X) (s1 ?X))',TG(Y(2000)),FW),QA('(#$ist-Asserted ?M (s1 ?X))',PSC))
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

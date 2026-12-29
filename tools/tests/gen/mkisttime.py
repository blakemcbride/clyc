import re,sys
# isttime: #$ist and its relatives with microtheories at times: a closed
# sentence in a given time, the microtheory open, the time written as a
# variable inside the microtheory term, #$ist-Asserted, inside conjunctions,
# from the plain microtheory, from a time and from #$EverythingPSC; rules
# whose antecedent is an #$ist at a time.
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='isttime'
terms=[('m','ClycItMt'),('m2','ClycItMtTwo'),('p','clycItP'),('q','clycItQ'),('s1','clycItS1'),('s2','clycItS2'),('r','clycItR')]+[(x,'ClycIt'+x.upper()) for x in 'a b c d'.split()]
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
def TS(t,mt='m'): return '(#$MtSpace %s (#$MtTimeDimFn %s))'%(mt,t)
def GS(t,mt='m'): return '(#$MtSpace %s (#$MtTimeWithGranularityDimFn %s #$TimePoint))'%(mt,t)
Y=lambda n: '(#$YearFn %d)'%n
SP=lambda a,b: '(#$TimeIntervalInclusiveFn (#$YearFn %d) (#$YearFn %d))'%(a,b)
def QA(s,mt='m',props=''): return '(names (new-cyc-query %s %s%s))'%(S(s),emit(mt),' (quote %s)'%props if props else '')
D1='(:max-transformation-depth 1 :max-time 20)'
uns='p q s1 s2'.split()
step('setup',A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa m2 #$Microtheory)',UV),A('(#$genlMt m2 m)',UV),*[A('(#$isa %s #$UnaryPredicate)'%x,UV) for x in uns],*[A('(#$arg1Isa %s #$Thing)'%x,UV) for x in uns],
     A('(#$isa r #$BinaryPredicate)',UV),A('(#$arg1Isa r #$Thing)',UV),A('(#$arg2Isa r #$Thing)',UV),*[A('(#$isa %s #$Individual)'%x,UV) for x in 'a b c d'.split()])
step('facts',A('(p a)',TM(Y(2000))),A('(p b)',TG(Y(2001))),A('(p c)',TG(SP(2000,2003))),A('(p d)','m'),A('(q a)',TG(SP(1990,2010))),A('(q b)',TM(Y(2001))),A('(r a b)',TG(Y(2002),'m2')))
step('closed',*[Q('(#$ist %s (p %s))'%(mt,x),ask) for ask in ('m',PSC) for mt,x in [(TS(Y(2000)),'a'),(GS(Y(2000)),'a'),(TS(Y(2001)),'b'),(GS(Y(2001)),'b'),(TS(Y(2001)),'c'),(GS(Y(2002)),'c'),(TS('(#$MonthFn #$May (#$YearFn 2001))'),'b'),(TS(Y(2000)),'d'),('m','a'),('m','d')]])
step('open-mt',QA('(#$ist ?M (p a))',PSC),QA('(#$ist ?M (p b))',PSC),QA('(#$ist ?M (p c))',PSC),QA('(#$ist ?M (p ?X))',PSC),QA('(#$ist ?M (p ?X))','m'),QA('(#$ist ?M (p ?X))',TM(Y(2001))),QA('(#$ist-Asserted ?M (p ?X))',PSC),QA('(#$ist-Asserted ?M (p ?X))','m'))
step('open-sentence',*[QA('(#$ist %s (p ?X))'%mt,ask) for ask in ('m',PSC) for mt in [TS(Y(2000)),TS(Y(2001)),GS(Y(2001)),GS(Y(2002)),TS(SP(2000,2003)),GS(SP(2001,2002)),'m']])
step('time-variable',QA('(#$ist (#$MtSpace m (#$MtTimeDimFn ?T)) (p ?X))',PSC),QA('(#$ist (#$MtSpace m (#$MtTimeWithGranularityDimFn ?T #$TimePoint)) (p ?X))',PSC),QA('(#$ist (#$MtSpace ?M (#$MtTimeDimFn (#$YearFn 2000))) (p ?X))',PSC),QA('(#$ist (#$MtSpace m (#$MtTimeWithGranularityDimFn ?T ?G)) (p b))',PSC))
step('joins',QA('(#$and (#$ist %s (p ?X)) (#$ist %s (q ?X)))'%(GS(Y(2001)),GS(Y(2001))),PSC),QA('(#$and (p ?X) (q ?X))',TM(Y(2001))),QA('(#$and (p ?X) (q ?X))',TG(Y(2001))),QA('(#$and (p ?X) (q ?X))',TM(Y(2000))),QA('(#$and (p ?X) (#$ist %s (q ?X)))'%TS(Y(2001)),TM(Y(2000))),QA('(r ?X ?Y)',TG(Y(2002),'m2')),QA('(r ?X ?Y)',TG(Y(2002))),QA('(#$and (r ?X ?Y) (p ?Y))',TG(Y(2002),'m2')),QA('(#$and (r ?X ?Y) (p ?X))',TM(Y(2002),'m2')))
step('rules',A('(#$implies (#$ist %s (p ?X)) (s1 ?X))'%TS(Y(2000))),A('(#$implies (#$and (q ?X) (#$ist %s (p ?X))) (s2 ?X))'%GS(Y(2001)),TG(Y(2001))),
     QA('(s1 ?X)','m',D1),QA('(s1 ?X)',TM(Y(2000)),D1),QA('(s1 ?X)',TM(Y(2005)),D1),QA('(s2 ?X)','m',D1),QA('(s2 ?X)',TG(Y(2001)),D1),QA('(s2 ?X)',TM(Y(2001)),D1),QA('(s2 ?X)',PSC,D1))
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

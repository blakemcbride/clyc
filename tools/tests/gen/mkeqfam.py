import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='eqfam'
terms=[('c%d'%k,'ClycEqKind%d'%k) for k in range(1,3)]+[('i%d'%k,'ClycEqItem%d'%k) for k in range(1,7)]+[('m','ClycEqMt'),('p1','clycEqA'),('p2','clycEqB')]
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
def Q(s,mt='m',props=''): return '(length (new-cyc-query %s %s%s))'%(S(s),(S(mt) if mt.startswith('(') else emit(mt)),' (quote %s)'%props if props else '')
steps=[]
def step(tag,*forms): steps.append('(pr (list :%s %s))'%(tag,' '.join(forms)))
UV='#$UniversalVocabularyMt'
D1='(:max-transformation-depth 1)'
FW='(:direction :forward)'
def N(pred,mt='m'): return Q('(%s ?X ?Y)'%pred,mt)


setup=[A('(#$isa c%d #$Collection)'%k,UV) for k in range(1,3)]+[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV)]
setup+=[A('(#$isa i%d #$Individual)'%k,UV) for k in range(1,7)]
for b_ in 'p1 p2'.split():
    setup+= [A('(#$isa %s #$BinaryPredicate)'%b_,UV),A('(#$arg1Isa %s #$Thing)'%b_,UV),A('(#$arg2Isa %s #$Thing)'%b_,UV)]
step('setup',*setup)
step('rewrite',A('(p1 i2 i3)'),A('(#$isa i2 c1)'),A('(#$rewriteOf i1 i2)','#$BaseKB'),A('(p1 i2 i4)'),Q('(p1 i1 ?X)'),Q('(p1 i2 ?X)'),Q('(#$isa i1 c1)'),Q('(#$isa ?X c1)'),Q('(#$equals i1 ?X)'),Q('(#$equals i2 ?X)'),Q('(#$equals i1 i2)'),Q('(#$different i1 i2)'),Q('(#$not (#$equals i1 i2))'),Q('(#$rewriteOf ?X i2)'),Q('(#$rewriteOf i1 ?X)'),A('(p1 i1 i5)'),Q('(p1 i2 ?X)'),U('(p1 i2 i3)'),Q('(p1 i1 ?X)'),U('(#$rewriteOf i1 i2)','#$BaseKB'),Q('(p1 i1 ?X)'),Q('(#$equals i1 ?X)'),Q('(#$isa i1 c1)'))
step('equals',A('(#$equals i3 i4)'),A('(p1 i3 i6)'),Q('(#$equals i3 ?X)'),Q('(#$equals i3 i4)'),Q('(#$equals i4 i3)'),Q('(p1 i4 ?X)'),Q('(#$different i3 i4)'),Q('(#$not (#$equals i3 i4))'),A('(#$different i5 i6)'),Q('(#$different i5 i6)'),A('(#$not (#$equals i5 i6))'),Q('(#$equals i5 i6)'),Q('(#$not (#$equals i5 i6))'),A('(#$equals i5 i5)'),A('(#$different i5 i5)'),A('(#$equals 1 2)'),A('(#$equals i5 "abc")'),U('(#$equals i3 i4)'),Q('(#$equals i3 ?X)'))
step('numbers',A('(p2 i1 5)'),A('(p2 i2 5.0)'),A('(p2 i3 7)'),A('(p2 i4 -2)'),A('(p2 i5 1/2)'),Q('(p2 ?X 5)'),Q('(p2 ?X 5.0)'),Q('(p2 ?X ?N)'),Q('(#$and (p2 ?X ?N) (#$greaterThan ?N 4))'),Q('(#$and (p2 ?X ?N) (#$lessThan ?N 5.5))'),Q('(#$and (p2 ?X ?N) (#$numericallyEquals ?N 5))'),Q('(#$and (p2 ?X ?N) (#$evaluate ?S (#$PlusFn ?N 1)))'),Q('(#$and (p2 ?X ?N) (#$evaluate 6 (#$PlusFn ?N 1)))'),Q('(#$and (p2 ?X ?N) (p2 ?Y ?N) (#$different ?X ?Y))'),Q('(#$and (p2 ?X ?N) (p2 ?Y ?K) (#$greaterThan ?N ?K))'),Q('(#$and (p2 ?X ?N) (#$integerBetween 4 ?N 8))'),Q('(#$and (p2 ?X ?N) (#$isa ?N #$Integer))'),Q('(#$and (p2 ?X ?N) (#$isa ?N #$PositiveInteger))'),Q('(#$and (p2 ?X ?N) (#$equals ?N 5))'),Q('(#$not (p2 i1 6))'),Q('(#$thereExists ?N (#$and (p2 i1 ?N) (#$greaterThan ?N 4)))'))
step('quantities',*[U('(p2 i%d %s)'%(k,v)) for k,v in ((1,'5'),(2,'5.0'),(3,'7'),(4,'-2'))],A('(p2 i1 (#$Meter 5))'),A('(p2 i2 (#$Kilometer 1))'),A('(p2 i3 (#$Meter 5 7))'),A('(p2 i4 (#$Kilogram 5))'),Q('(p2 ?X (#$Meter 5))'),Q('(p2 ?X (#$Meter 5.0))'),Q('(p2 ?X (#$Meter ?N))'),Q('(#$and (p2 ?X ?Q) (#$greaterThan ?Q (#$Meter 3)))'),Q('(#$and (p2 ?X ?Q) (#$greaterThan ?Q (#$Meter 6)))'),Q('(#$and (p2 ?X ?Q) (#$lessThan ?Q (#$Kilometer 2)))'),Q('(#$and (p2 ?X ?Q) (#$isa ?Q #$Distance))'),Q('(#$and (p2 ?X ?Q) (#$isa ?Q #$Mass))'),Q('(#$and (p2 ?X ?Q) (#$evaluate ?S (#$PlusFn ?Q (#$Meter 1))))'),Q('(#$and (p2 ?X ?Q) (#$evaluate ?S (#$TimesFn ?Q 2)))'),Q('(#$and (p2 ?X ?Q) (#$evaluate ?S (#$QuantityConversionFn #$Meter ?Q)))'),Q('(#$and (p2 ?X ?Q) (#$numericallyEquals ?Q (#$Meter 1000)))'),Q('(#$and (p2 ?X ?Q) (#$quantitySubsumes (#$Meter 0 10) ?Q))'))
step('dates',A('(p1 i1 (#$YearFn 2000))'),A('(p1 i2 (#$MonthFn #$May (#$YearFn 2000)))'),A('(p1 i3 (#$YearFn 1990))'),Q('(p1 ?X (#$YearFn 2000))'),Q('(p1 ?X (#$YearFn ?Y))'),Q('(#$and (p1 ?X ?D) (#$isa ?D #$CalendarYear))'),Q('(#$and (p1 ?X ?D) (#$temporallySubsumes (#$YearFn 2000) ?D))'),Q('(#$and (p1 ?X ?D) (#$startsAfterEndingOf ?D (#$YearFn 1995)))'),Q('(#$and (p1 ?X ?D) (#$laterThan ?D (#$YearFn 1995)))'),Q('(#$and (p1 ?X ?D) (p1 ?Y ?E) (#$temporallySubsumes ?D ?E) (#$different ?X ?Y))'),Q('(#$and (p1 ?X ?D) (#$evaluate ?Y (#$YearOfDateFn ?D)))'),Q('(#$and (p1 ?X ?D) (#$isa ?D #$Date))'))
step('kill',*['(cyc-kill *%s*)'%v_ for v_,_ in terms])
creates=['(csetq *%s* (cyc-create-new-ephemeral "%s"))'%t for t in terms]
body=creates+steps
open(T+name+'-steps.txt','w').write('\n'.join(body)+'\n')
hdr=['(in-package :clyc)',';; The same steps as %s-server.subl, both made from %s-steps.txt. Compare the (:TAG ...) lines.'%(name,name),
'(setf *inference-debug?* nil *print-circle* nil *print-pretty* nil)',
"(defmacro pr (form) `(handler-case (print ,form) (error (e) (print (list :error ',(second form) (remove #\\Newline (princ-to-string e)))))))",
' '.join('(defvar *%s* nil)'%v for v,_ in terms)]
open(T+name+'-clyc.lisp','w').write('\n'.join(hdr+body)+'\n')
open(T+name+'-server.subl','w').write('\n'.join(l.replace('(pr ','(print ',1) if l.startswith('(pr ') else l for l in body)+'\n(halt-cyc-image)\n')

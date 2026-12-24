import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='strfam'
terms=[('c1', 'ClycStKind'), ('i1', 'ClycStItemA'), ('i2', 'ClycStItemB'), ('i3', 'ClycStItemC'), ('m', 'ClycStMt'), ('age', 'clycStAge'), ('nm', 'clycStName'), ('born', 'clycStBorn'), ('len', 'clycStLength'), ('old', 'clycStOlder'), ('tag', 'clycStTag')]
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


setup=[A('(#$isa c1 #$Collection)',UV),A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV)]
for b_,t2 in (('age','#$Integer'),('nm','#$CharacterString'),('born','#$Date'),('len','#$Distance'),('old','#$Thing'),('tag','#$Thing')):
    setup+= [A('(#$isa %s #$BinaryPredicate)'%b_,UV),A('(#$arg1Isa %s #$Thing)'%b_,UV),A('(#$arg2Isa %s %s)'%(b_,t2),UV)]
setup+=[A('(#$isa i%d c1)'%k) for k in (1,2,3)]
step('setup',*setup)
step('num',A('(age i1 30)'),A('(age i2 45)'),A('(age i3 30)'),A('(age i1 30.5)'),A('(age i1 "x")'),Q('(age ?X 30)'),Q('(age ?X ?N)'),Q('(#$and (age ?X ?N) (#$greaterThan ?N 40))'),Q('(#$and (age ?X ?N) (#$lessThan ?N 40))'),Q('(#$and (age ?X ?N) (age ?Y ?N) (#$different ?X ?Y))'),Q('(#$and (age ?X ?N) (#$evaluate ?M (#$PlusFn ?N 1)) (age ?Y ?M))'),Q('(#$and (age i1 ?N) (age i2 ?M) (#$evaluate ?S (#$PlusFn ?N ?M)))'),Q('(#$and (age ?X ?N) (#$integerBetween 40 ?N 50))'),Q('(#$and (age ?X ?N) (#$greaterThanOrEqualTo ?N 30))'),Q('(age i1 30.0)'),Q('(#$not (age i1 31))'),Q('(#$and (age ?X ?N) (#$numericallyEquals ?N 30))'))
step('str',A('(nm i1 "Alpha")'),A('(nm i2 "beta")'),A('(nm i3 "Alpha")'),A('(nm i1 5)'),Q('(nm ?X "Alpha")'),Q('(nm ?X "alpha")'),Q('(nm i2 ?S)'),Q('(#$and (nm ?X ?S) (nm ?Y ?S) (#$different ?X ?Y))'),Q('(#$and (nm ?X ?S) (#$equals ?S "beta"))'),Q('(#$and (nm ?X ?S) (#$different ?S "beta"))'),Q('(#$and (nm ?X ?S) (#$equalStrings-CaseInsensitive ?S "ALPHA"))'),Q('(#$and (nm i1 ?S) (#$evaluate ?T (#$ConcatenateStringsFn ?S "x")))'),Q('(#$and (nm ?X ?S) (#$substring-CaseInsensitive "ET" ?S))'))
step('date',A('(born i1 (#$YearFn 1990))'),A('(born i2 (#$MonthFn #$July (#$YearFn 1976)))'),A('(born i3 (#$MonthFn #$May (#$YearFn 1990)))'),A('(born i1 5)'),Q('(born ?X ?D)'),Q('(born ?X (#$YearFn 1990))'),Q('(#$and (born ?X ?D) (#$temporallySubsumes (#$YearFn 1990) ?D))'),Q('(#$and (born ?X ?D) (born ?Y ?E) (#$startsAfterEndingOf ?D ?E))'),Q('(#$and (born i2 ?D) (#$evaluate ?Y (#$YearOfDateFn ?D)))'),Q('(#$and (born ?X ?D) (#$laterThan ?D (#$YearFn 1980)))'),Q('(born i2 (#$MonthFn #$July (#$YearFn ?Y)))'))
step('qty',A('(len i1 (#$Meter 5))'),A('(len i2 (#$Kilometer 0.0025))'),A('(len i3 (#$Meter 2 3))'),A('(len i1 (#$Kilogram 5))'),A('(len i2 7)'),Q('(len ?X ?L)'),Q('(len ?X (#$Meter 5))'),Q('(#$and (len ?X ?L) (#$greaterThan ?L (#$Meter 3)))'),Q('(#$and (len ?X ?L) (#$greaterThan ?L (#$Meter 2.4)))'),Q('(#$and (len i1 ?L) (len i2 ?K) (#$evaluate ?S (#$PlusFn ?L ?K)))'),Q('(#$and (len i1 ?L) (#$evaluate ?S (#$TimesFn ?L 2)))'),Q('(len ?X (#$Meter ?N))'),Q('(#$and (len ?X ?L) (#$lessThan ?L (#$Meter 2.6)))'))
step('rule',A('(#$implies (#$and (age ?X ?A) (age ?Y ?B) (#$greaterThan ?A ?B)) (old ?X ?Y))'),Q('(old ?X ?Y)','m',D1),Q('(old i2 ?Y)','m',D1),A('(#$implies (#$and (nm ?X ?S) (nm ?Y ?S) (#$different ?X ?Y)) (tag ?X ?Y))','m',FW),Q('(tag ?X ?Y)'),U('(nm i3 "Alpha")'),Q('(tag ?X ?Y)'),A('(#$implies (age ?X ?A) (tag ?X ?A))','m',FW),Q('(tag ?X ?Y)'),Q('(tag ?X 30)'))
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

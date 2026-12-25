import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='listscen'
terms=[(n,'ClycLs'+n.capitalize()) for n in 'm plan item p1 p2 p3 p4 p5 p6 xa xb xc xd xf red blue green fin'.split()]+[(n,'clycLs'+n.capitalize()) for n in 'stepsof revof extended tailof tagsof withred stepset firstof lastof hasitem tagged secondof lenof posa sharefirst common longplan isred noblue'.split()]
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


D2='(:max-transformation-depth 2)'
def NS(*qs,mt='m'): return [Q(q,mt) for q in qs]
setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa plan #$Collection)',UV),A('(#$genls plan #$Individual)',UV),A('(#$isa item #$Collection)',UV),A('(#$genls item #$Individual)',UV)]
def bp(p,a,b): return [A('(#$isa %s #$BinaryPredicate)'%p,UV),A('(#$arg1Isa %s %s)'%(p,a),UV),A('(#$arg2Isa %s %s)'%(p,b),UV)]
for p_ in 'stepsof revof extended tailof'.split(): setup+=bp(p_,'plan','#$List')
for p_ in 'tagsof withred stepset'.split(): setup+=bp(p_,'plan','#$Set-Mathematical')
for p_ in 'firstof lastof hasitem tagged secondof'.split(): setup+=bp(p_,'plan','item')
setup+=bp('lenof','plan','#$Integer')+bp('posa','plan','#$Integer')+bp('sharefirst','plan','plan')+bp('common','plan','plan')
for u_ in 'longplan isred noblue'.split(): setup+=[A('(#$isa %s #$UnaryPredicate)'%u_,UV),A('(#$arg1Isa %s plan)'%u_,UV)]
step('setup',*setup)
facts=[A('(#$isa p%d plan)'%k) for k in range(1,7)]+[A('(#$isa %s item)'%x) for x in 'xa xb xc xd xf red blue green fin'.split()]
facts+=[A('(stepsof p1 (#$TheList xa xb xc))'),A('(stepsof p2 (#$TheList xa xc xd xf))'),A('(stepsof p3 (#$TheList xb))'),A('(stepsof p4 (#$TheList))'),A('(stepsof p5 (#$TheList xa xb xc))'),A('(stepsof p6 (#$TheList xc xc xa))'),
 A('(tagsof p1 (#$TheSet red blue))'),A('(tagsof p2 (#$TheSet red))'),A('(tagsof p3 (#$TheSet))'),A('(tagsof p4 (#$TheSet blue green red))'),A('(tagsof p5 (#$TheSet blue red))'),A('(tagsof p6 (#$TheSet green green))')]
step('facts',*facts)
def ev(fn,out,v='?V'): return '(#$implies (#$and (stepsof ?P ?L) (#$evaluate %s %s)) (%s ?P %s))'%(v,fn,out,v)
RS=[ev('(#$FirstInListFn ?L)','firstof'),ev('(#$LastInListFn ?L)','lastof'),ev('(#$LengthOfListFn ?L)','lenof'),
'(#$implies (#$and (stepsof ?P ?L) (#$memberOfList ?X ?L)) (hasitem ?P ?X))',
'(#$implies (#$and (tagsof ?P ?S) (#$elementOf ?X ?S)) (tagged ?P ?X))',
ev('(#$ReverseListFn ?L)','revof'),
'(#$implies (#$and (lenof ?P ?N) (#$greaterThan ?N 3)) (longplan ?P))',
'(#$implies (#$and (firstof ?A ?X) (firstof ?B ?X) (#$different ?A ?B)) (sharefirst ?A ?B))',
'(#$implies (#$and (hasitem ?A ?X) (hasitem ?B ?X) (#$different ?A ?B)) (common ?A ?B))',
'(#$implies (#$and (tagsof ?P ?S) (#$evaluate ?U (#$SetOrCollectionUnionFn ?S (#$TheSet red)))) (withred ?P ?U))',
ev('(#$JoinListsFn ?L (#$TheList fin))','extended'),
ev('(#$PositionOfItemInListFn xa ?L)','posa'),
ev('(#$NthInListFn ?L 2)','secondof'),
ev('(#$RestOfListFn ?L)','tailof'),
'(#$implies (#$and (tagsof ?P ?S) (#$subsetOf (#$TheSet red) ?S)) (isred ?P))',
ev('(#$SetOfListMembersFn ?L)','stepset'),
'(#$implies (#$and (tagsof ?P ?S) (#$unknownSentence (#$elementOf blue ?S))) (noblue ?P))']
for i_,r_ in enumerate(RS): step('r%d'%i_,A(r_))
ALL=['(firstof ?P ?X)','(lastof ?P ?X)','(lenof ?P ?N)','(hasitem ?P ?X)','(tagged ?P ?X)','(revof ?P ?L)','(longplan ?P)','(sharefirst ?A ?B)','(common ?A ?B)','(withred ?P ?U)','(extended ?P ?L)','(posa ?P ?N)','(secondof ?P ?X)','(tailof ?P ?L)','(isred ?P)','(stepset ?P ?S)','(noblue ?P)']
def allq(mt='m',ds=(D1,D2)):
    fs=[]
    for q in ALL: fs+=[Q(q,mt,d) for d in ds]
    return fs
h=len(ALL)//2
step('all1',*allq()[:h*2])
step('all2',*allq()[h*2:])
CL=['(stepsof ?P (#$TheList xa xb xc))','(stepsof ?P (#$TheList xc xb xa))','(tagsof ?P (#$TheSet blue red))','(tagsof ?P (#$TheSet red blue))','(tagsof ?P (#$TheSet green))','(stepsof ?P (#$TheList))','(hasitem p6 ?X)','(hasitem p4 ?X)','(firstof p4 ?X)','(lenof p4 ?N)','(lenof p6 3)','(revof p1 (#$TheList xc xb xa))','(revof p6 ?L)','(tagged p6 ?X)','(tagged p3 ?X)','(withred p3 ?U)','(extended p4 (#$TheList fin))','(posa p6 ?N)','(posa p3 ?N)','(secondof p3 ?X)','(secondof p2 xc)','(tailof p3 ?L)','(tailof p4 ?L)','(stepset p6 ?S)','(isred p3)','(noblue p3)','(common p1 p3)','(common p3 p2)','(sharefirst p1 p6)']
step('closed',*[Q(q,'m',D2) for q in CL])
EV=['(#$evaluate ?X (#$LengthOfListFn (#$TheList 1 2 3)))','(#$evaluate ?X (#$LengthOfListFn (#$TheList)))','(#$evaluate ?X (#$FirstInListFn (#$TheList)))','(#$evaluate ?X (#$SecondInListFn (#$TheList 1 2 3)))','(#$evaluate ?X (#$ThirdInListFn (#$TheList 1 2)))','(#$evaluate ?X (#$NthInListFn (#$TheList 5 6 7) 0))','(#$evaluate ?X (#$NthInListFn (#$TheList 5 6 7) 3))','(#$evaluate ?X (#$NthInListFn (#$TheList 5 6 7) 4))','(#$evaluate ?X (#$ReverseListFn (#$TheList 1 (#$TheList 2 3))))','(#$evaluate ?X (#$JoinListsFn (#$TheList 1) (#$TheList 2) (#$TheList 3)))','(#$evaluate ?X (#$RestOfListFn (#$TheList 1)))','(#$evaluate ?X (#$SublistFromToFn (#$TheList 1 2 3 4 5) 2 4))','(#$evaluate ?X (#$PositionOfItemInListFn 3 (#$TheList 1 3 3)))','(#$evaluate ?X (#$PositionOfItemInListFn 9 (#$TheList 1 3 3)))','(#$evaluate ?X (#$SetOfListMembersFn (#$TheList 1 3 3)))','(#$evaluate ?X (#$ListOfSetElementsFn (#$TheSet 1 3 3)))','(#$evaluate ?X (#$SetOrCollectionUnionFn (#$TheSet 1 2) (#$TheSet 2 3)))','(#$evaluate ?X (#$SetOrCollectionIntersection2Fn (#$TheSet 1 2) (#$TheSet 2 3)))','(#$evaluate ?X (#$SetOrCollectionDifferenceFn (#$TheSet 1 2) (#$TheSet 2 3)))','(#$evaluate ?X (#$SortFn (#$TheList 3 1 2) #$lessThan))','(#$evaluate ?X (#$SetExtentFn (#$TheSet 1 2)))',
 '(#$memberOfList 2 (#$TheList 1 2))','(#$memberOfList ?X (#$TheList 1 2 2))','(#$memberOfList 3 (#$TheList 1 2))','(#$not (#$memberOfList 3 (#$TheList 1 2)))','(#$elementOf 2 (#$TheSet 1 2))','(#$elementOf ?X (#$TheSet 1 2 2))','(#$not (#$elementOf 3 (#$TheSet 1 2)))','(#$subsetOf (#$TheSet 1) (#$TheSet 1 2))','(#$subsetOf (#$TheSet 1 3) (#$TheSet 1 2))','(#$subsetOf (#$TheSet) (#$TheSet 1 2))','(#$equals (#$TheSet 1 2) (#$TheSet 2 1))','(#$equals (#$TheList 1 2) (#$TheList 2 1))','(#$different (#$TheSet 1 2) (#$TheSet 2 1))','(#$equals (#$TheSet 1 1) (#$TheSet 1))','(#$subLists (#$TheList 2 3) (#$TheList 1 2 3 4))','(#$initialSublists (#$TheList 1 2) (#$TheList 1 2 3))','(#$isa (#$TheList 1 2) #$List)','(#$isa (#$TheSet 1 2) #$Set-Mathematical)','(#$isa (#$TheList 1 2) #$Set-Mathematical)','(#$elementOf ?X (#$TheSetOf ?Y (#$memberOfList ?Y (#$TheList 4 5))))']
h2=len(EV)//2
step('eval1',*NS(*EV[:h2]))
step('eval2',*NS(*EV[h2:]))
step('edit',U('(stepsof p3 (#$TheList xb))'),A('(stepsof p3 (#$TheList xb xa xd xf xc))'),U('(tagsof p2 (#$TheSet red))'),A('(tagsof p2 (#$TheSet green))'),A('(stepsof p4 (#$TheList xf))'),U('(tagsof p5 (#$TheSet red blue))'),*allq(ds=(D2,)))
step('bad',A('(stepsof p1 (#$TheSet xa))'),A('(tagsof p1 (#$TheList red))'),A('(stepsof p1 xa)'),A('(stepsof p1 (#$TheList xa p1 5 "s"))'),A('(firstof p1 (#$TheList xa))'),A('(lenof p1 (#$TheList))'),Q('(stepsof p1 ?L)','m',D1),Q('(tagsof p1 ?S)','m',D1))
step('killed','(cyc-kill *xa*)','(csetq *xa* (cyc-create-new-ephemeral "ClycLsXa"))',*allq(ds=(D2,)),Q('(stepsof ?P ?L)','m',D1),'(cyc-kill *red*)','(csetq *red* (cyc-create-new-ephemeral "ClycLsRed"))',*allq(ds=(D2,)),Q('(tagsof ?P ?S)','m',D1))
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

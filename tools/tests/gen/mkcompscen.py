import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='compscen'
terms=[(n,'ClycCo'+n.capitalize()) for n in 'm ca cb cc cd x y'.split()]+[(n,'ClycCo'+n[0].upper()+n[1:]) for n in 'fFn gFn'.split()]+[(n,'clycCo'+n[0].upper()+n[1:]) for n in 'pp pq pr ps'.split()]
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
    if x.startswith('`'): return '(quote %s)'%x[1:]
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
D0='(:max-transformation-depth 0)'
def props(t,d=0): return '(quote (:return (:template %s) :max-transformation-depth %d))'%(t,d)
def R(q,t='?X',d=0,mt='m'): return '(sort (mapcar (function prin1-to-string) (new-cyc-query %s %s %s)) (function string<))'%(S(q),emit(mt),props(t,d))



setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV)]+[A('(#$isa %s #$Collection)'%c,UV) for c in 'ca cb cc cd'.split()]
setup+=[A('(#$genls ca cb)',UV),A('(#$genls cb cc)',UV),A('(#$genls cd cc)',UV),A('(#$genls cc #$Individual)',UV),A('(#$isa x ca)',UV),A('(#$isa y cd)',UV),A('(#$isa x cd)',UV)]
for p_,a_,b_ in (('pp','cb','cc'),('pq','ca','cc'),('pr','ca','cb'),('ps','cc','cc')): setup+=[A('(#$isa %s #$BinaryPredicate)'%p_,UV),A('(#$arg1Isa %s %s)'%(p_,a_),UV),A('(#$arg2Isa %s %s)'%(p_,b_),UV)]
setup+=[A('(#$genlPreds pq pp)',UV),A('(#$genlPreds pr pq)',UV),A('(#$genlPreds pp ps)',UV),A('(#$arg1Isa pp cc)',UV)]
for f_ in ('fFn','gFn'): setup+=[A('(#$isa %s #$UnaryFunction)'%f_,UV),A('(#$isa %s #$ReifiableFunction)'%f_,UV),A('(#$arg1Isa %s cc)'%f_,UV),A('(#$resultIsa %s cc)'%f_,UV)]
setup+=[A('(#$inverseFunctions fFn gFn)',UV),A('(pr x x)')]
step('setup',*setup)
def askl(tag,qs,ds=(0,),mt='m'):
    for d in ds:
        fs=[R(q,t,d,mt) for q,t in qs]
        for k in range(0,len(fs),8): step('%s%d%d'%(tag,d,k//8),*fs[k:k+8])
QS=[('(#$nearestArgIsa pp 1 ?C)','?C'),('(#$nearestArg1Isa pp ?C)','?C'),('(#$nearestArg2Isa pp ?C)','?C'),('(#$nearestArg1Isa pr ?C)','?C'),('(#$nearestArgGenl pp 1 ?C)','?C'),('(#$nearestSpecs cc ?X)','?X'),('(#$nearestSpecs cb ?X)','?X'),('(#$nearestSpecPreds pp ?X)','?X'),
('(#$nearestSpecPreds ps ?X)','?X'),('(#$nearestGenlPreds pr ?X)','?X'),('(#$coGenlPreds pq pr)',':y'),('(#$coGenlPreds pq ?X)','?X'),('(#$commonGenlPreds pq ?X)','?X'),('(#$genlOrSpecPreds pp pq)',':y'),('(#$genlOrSpecPreds pq pp)',':y'),('(#$genlOrSpecPreds pp ?X)','?X'),
('(#$relationDomain pp ?C)','?C'),('(#$relationRange pp ?C)','?C'),('(#$resultArity fFn ?N)','?N'),('(#$isaBoth x ca cd)',':y'),('(#$isaBoth y ca cd)',':y'),('(#$isaBoth x ?A ?B)','(?A ?B)'),('(#$coextensionalSetOrCollections ca ca)',':y'),('(#$coextensionalSetOrCollections ca cb)',':y'),
('(#$collectionIntersection2 ?C ca cd)','?C'),('(#$collectionIntersection2 ca cb cc)',':y'),('(#$setOrCollectionIntersection2 ?C ca cd)','?C'),('(#$inverseFunctions fFn ?G)','?G'),('(#$inverseFunctions gFn ?G)','?G'),('(#$equals x (fFn (gFn x)))',':y'),('(#$equals ?X (fFn (gFn x)))','?X'),('(#$instancesOfDisjointCollections x y)',':y'),
('(#$argIsa pp 1 ?C)','?C'),('(#$argIsa pr ?N ?C)','(?N ?C)'),('(#$arg1Isa pr ?C)','?C'),('(#$argGenlPreds pp 1 ?X)','?X'),('(#$genlPreds pr ?X)','?X'),('(#$genlPreds ?X ps)','?X'),('(ps x x)',':y'),('(pp ?X ?Y)','(?X ?Y)'),
('(#$nearestIsa x ?C)','?C'),('(#$nearestGenls ca ?C)','?C'),('(#$nearestCommonGenls ca cd ?C)','?C'),('(#$nearestCommonIsa x y ?C)','?C'),('(#$nearestCommonSpecs cb cc ?C)','?C'),('(#$nearestDifferentIsa x y ?C)','?C'),('(#$nearestDifferentGenls ca cd ?C)','?C'),('(#$nearestCommonGenlMt m #$BaseKB ?M)','?M'),('(#$assertedSentence (#$genls cb ca))',':y'),('(#$assertedSentence (#$genls ca cb))',':y'),('(#$assertedSentence (#$isa ca x))',':y'),('(#$assertedSentence (pr x x))',':y'),('(#$coExtensional ca cb)',':y'),('(#$coExtensional ca ca)',':y'),('(#$assertedSentence (#$genlPreds pp pq))',':y'),('(#$assertedSentence (#$genlPreds pq pp))',':y')]
askl('q',QS,(0,1))

step('kill',*['(cyc-kill *%s*)'%v_ for v_,_ in terms])
creates=['(csetq *%s* (cyc-create-new-ephemeral "%s"))'%t for t in terms]
body=creates+steps
open(T+name+'-steps.txt','w').write('\n'.join(body)+'\n')
hdr=['(in-package :clyc)',';; The same steps as %s-server.subl, both made from %s-steps.txt. Compare the (:TAG ...) lines.'%(name,name),
'(setf *inference-debug?* nil *print-circle* nil *print-pretty* nil *read-default-float-format* (quote double-float))',
"(defmacro pr (form) `(handler-case (print ,form) (error (e) (print (list :error ',(second form) (remove #\\Newline (princ-to-string e)))))))",
' '.join('(defvar *%s* nil)'%v for v,_ in terms)]
open(T+name+'-clyc.lisp','w').write('\n'.join(hdr+body)+'\n')
open(T+name+'-server.subl','w').write('\n'.join(l.replace('(pr ','(print ',1) if l.startswith('(pr ') else l for l in body)+'\n(halt-cyc-image)\n')

import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='typscen'
terms=[(n,'ClycTy'+n.capitalize()) for n in 'm m2 dog pup thing2 breedtype sizetype poodle beagle husky akita newbreed small big mutt d1 d2 d3 d4 d5 d6 x1'.split()]+[(n,'clycTy'+n[0].upper()+n[1:]) for n in 'legs score temp tag delta ofbreed ratio favbreed purebred'.split()]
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
D0='(:max-transformation-depth 0)'
def props(t,d=0): return '(quote (:return (:template %s) :max-transformation-depth %d))'%(t,d)
def R(q,t='?X',d=0,mt='m'): return '(sort (mapcar (function prin1-to-string) (new-cyc-query %s %s %s)) (function string<))'%(S(q),emit(mt),props(t,d))
setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa m2 #$Microtheory)',UV),A('(#$genlMt m2 m)',UV)]
setup+=[A('(#$isa %s #$Collection)'%c,UV) for c in 'dog pup thing2'.split()]+[A('(#$genls dog #$Individual)',UV),A('(#$genls pup dog)',UV),A('(#$genls thing2 #$Individual)',UV)]
setup+=[A('(#$isa breedtype #$Collection)',UV),A('(#$genls breedtype #$Collection)',UV),A('(#$isa breedtype #$SecondOrderCollection)',UV),A('(#$typeGenls breedtype dog)',UV),A('(#$isa breedtype #$SiblingDisjointCollectionType)',UV)]
setup+=[A('(#$isa sizetype #$Collection)',UV),A('(#$genls sizetype #$Collection)',UV),A('(#$typeGenls sizetype dog)',UV)]
def bp(p,a,b): return [A('(#$isa %s #$BinaryPredicate)'%p,UV),A('(#$arg1Isa %s %s)'%(p,a),UV),A('(#$arg2Isa %s %s)'%(p,b),UV)]
setup+=bp('legs','dog','#$PositiveInteger')+bp('score','dog','#$NonNegativeInteger')+bp('temp','dog','#$RealNumber')+bp('tag','dog','#$CharacterString')+bp('delta','dog','#$Integer')+bp('ofbreed','dog','breedtype')+bp('ratio','dog','#$PositiveNumber')
setup+=[A('(#$isa favbreed #$BinaryPredicate)',UV),A('(#$arg1Isa favbreed thing2)',UV),A('(#$arg2Isa favbreed breedtype)',UV),A('(#$arg2Genl favbreed dog)',UV)]
for u_ in 'purebred'.split(): setup+=[A('(#$isa %s #$UnaryPredicate)'%u_,UV)]
step('setup',*setup)
step('types',A('(#$isa poodle breedtype)'),A('(#$isa beagle breedtype)'),A('(#$isa husky breedtype)'),A('(#$isa small sizetype)'),A('(#$isa big sizetype)'),A('(#$isa mutt #$Collection)'),A('(#$genls mutt dog)'),
  *[Q(q,'m',D0) for q in ['(#$genls poodle dog)','(#$genls small dog)','(#$isa poodle #$Collection)','(#$isa poodle #$FirstOrderCollection)','(#$disjointWith poodle beagle)','(#$disjointWith poodle small)','(#$disjointWith small big)','(#$disjointWith poodle mutt)','(#$disjointWith poodle poodle)','(#$genls poodle beagle)']],
  R('(#$isa ?X breedtype)'),R('(#$genls ?X dog)'),R('(#$disjointWith poodle ?X)'),R('(#$isa poodle ?X)'),R('(#$typeGenls ?X dog)'))
step('inst',A('(#$isa d1 poodle)'),A('(#$isa d2 beagle)'),A('(#$isa d3 small)'),A('(#$isa d3 husky)'),A('(#$isa d1 beagle)'),A('(#$isa d1 small)'),A('(#$isa d4 mutt)'),A('(#$isa d4 poodle)'),A('(#$isa d5 pup)'),A('(#$isa d5 poodle)'),A('(#$isa x1 thing2)'),A('(#$isa x1 poodle)'),A('(#$genls pup poodle)'),A('(#$genls pup beagle)'),
  R('(#$isa ?X poodle)'),R('(#$isa ?X dog)'),R('(#$isa d1 ?X)'),R('(#$isa d3 ?X)'),R('(#$and (#$isa ?X ?B) (#$isa ?B breedtype))','(?X ?B)'),R('(#$and (#$isa ?B breedtype) (#$isa ?S sizetype) (#$isa ?X ?B) (#$isa ?X ?S))','(?X ?B ?S)'))
NUM=['5','0','-3','2.5','1.0','7','8','"abc"','""','(#$PlusFn 2 3)','d1','100000000000']
COL=['#$PositiveInteger','#$NonNegativeInteger','#$NegativeInteger','#$Integer','#$RealNumber','#$PositiveNumber','#$EvenNumber','#$OddNumber','#$PrimeNumber','#$CharacterString','#$RationalNumber','#$Individual','#$Thing']
fs=[Q('(#$isa %s %s)'%(n,c),'m',D0) for n in NUM for c in COL]
for k in range(0,len(fs),39): step('n%d'%(k//39),*fs[k:k+39])
fs=[Q('(#$not (#$isa %s %s))'%(n,c),'m',D0) for n in NUM[:8] for c in COL[:10]]
for k in range(0,len(fs),40): step('nn%d'%(k//40),*fs[k:k+40])
step('nopen',R('(#$isa 5 ?C)'),R('(#$isa -3 ?C)'),R('(#$isa 2.5 ?C)'),R('(#$isa "abc" ?C)'),R('(#$isa 0 ?C)'),Q('(#$isa ?X #$PrimeNumber)','m',D0),Q('(#$and (#$elementOf ?X (#$TheSet 1 2 3 4 -5 2.5 "a")) (#$isa ?X #$PositiveInteger))','m',D0),Q('(#$and (#$elementOf ?X (#$TheSet 1 2 3 4 -5 2.5 "a")) (#$isa ?X #$EvenNumber))','m',D0),Q('(#$and (#$elementOf ?X (#$TheSet 1 2 3 4 -5 2.5 "a")) (#$not (#$isa ?X #$Integer)))','m',D0),
  Q('(#$genls #$PositiveInteger #$Integer)','m',D0),Q('(#$disjointWith #$PositiveInteger #$NegativeInteger)','m',D0),Q('(#$disjointWith #$EvenNumber #$OddNumber)','m',D0))
VALS=[('legs',['4','0','-1','2.5','"four"','d2','(#$PlusFn 2 2)']),('score',['4','0','-1','2.5']),('temp',['38.5','-4','7','"hot"']),('tag',['"rex"','7','d2','""']),('delta',['-4','0','2.5','9']),('ratio',['0.5','0','-2','3']),('ofbreed',['poodle','mutt','dog','d2','small','5'])]
step('args',*[A('(%s d2 %s)'%(p,v)) for p,vs in VALS for v in vs],*[Q('(%s d2 ?V)'%p,'m',D0) for p,_ in VALS])
step('fav',A('(favbreed x1 poodle)'),A('(favbreed x1 mutt)'),A('(favbreed x1 small)'),A('(favbreed x1 newbreed)'),Q('(#$isa newbreed ?C)','m',D0),Q('(#$genls newbreed dog)','m',D0),R('(favbreed x1 ?B)','?B'))
step('rule',A('(#$implies (#$and (#$isa ?X ?B) (#$isa ?B breedtype)) (purebred ?X))'),A('(#$implies (#$and (legs ?X ?N) (#$isa ?N #$EvenNumber)) (purebred ?X))'),*[R('(purebred ?X)','?X',d) for d in (0,1,2)],Q('(purebred d4)','m',D1),Q('(purebred d2)','m',D1))
step('c1',U('(#$isa poodle breedtype)'),U('(#$typeGenls breedtype dog)'),U('(#$isa breedtype #$SiblingDisjointCollectionType)'),
  *[Q(q,'m',D0) for q in ['(#$genls poodle dog)','(#$genls beagle dog)','(#$disjointWith poodle beagle)','(#$disjointWith husky beagle)','(#$isa d1 dog)','(#$isa d2 dog)']],A('(#$isa d2 husky)'),A('(#$isa akita breedtype)'),Q('(#$genls akita dog)','m',D0),*[R('(purebred ?X)','?X',d) for d in (1,)])
step('c2',A('(#$isa breedtype #$SiblingDisjointCollectionType)','m2'),A('(#$isa d6 beagle)','m2'),A('(#$isa d6 husky)','m2'),A('(#$isa d6 akita)'),Q('(#$disjointWith akita beagle)','m2',D0),Q('(#$disjointWith akita beagle)','m',D0),R('(#$isa d6 ?X)','?X',0,'m2'),'(cyc-kill *beagle*)',R('(#$isa ?X breedtype)'),R('(#$isa d2 ?X)'),'(cyc-kill *breedtype*)',R('(#$isa husky ?X)'),R('(ofbreed d2 ?X)'))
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

import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='colscen'
terms=[(n,'ClycCl'+n.capitalize()) for n in 'm m2 animal dog cat pet person vet d1 d2 d3 d4 c1 c2 c3 p1 p2 p3 p4 p5 v1 x1 x2'.split()]+[(n,'clycCl'+n.capitalize()) for n in 'owns treats fears dogowner p1dog lucky mixed'.split()]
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
D2='(:max-transformation-depth 2)'
def props(t,d=1): return '(quote (:return (:template %s) :max-transformation-depth %d))'%(t,d)
def R(q,t='?X',d=1,mt='m'): return '(sort (mapcar (function prin1-to-string) (new-cyc-query %s %s %s)) (function string<))'%(S(q),emit(mt),props(t,d))
setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa m2 #$Microtheory)',UV),A('(#$genlMt m2 m)',UV)]
setup+=[A('(#$isa %s #$Collection)'%c,UV) for c in 'animal dog cat pet person vet'.split()]+[A('(#$genls %s #$Individual)'%c,UV) for c in 'animal person'.split()]
setup+=[A('(#$genls dog animal)',UV),A('(#$genls cat animal)',UV),A('(#$genls pet animal)',UV),A('(#$genls vet person)',UV),A('(#$disjointWith dog cat)',UV)]
def bp(p,a,b): return [A('(#$isa %s #$BinaryPredicate)'%p,UV),A('(#$arg1Isa %s %s)'%(p,a),UV),A('(#$arg2Isa %s %s)'%(p,b),UV)]
setup+=bp('owns','person','animal')+bp('treats','vet','animal')+bp('fears','animal','animal')
for u_ in 'dogowner p1dog lucky mixed'.split(): setup+=[A('(#$isa %s #$UnaryPredicate)'%u_,UV)]
step('setup',*setup)
facts=[A('(#$isa d%d dog)'%k) for k in (1,2,3)]+[A('(#$isa c%d cat)'%k) for k in (1,2)]+[A('(#$isa p%d person)'%k) for k in (1,2,3)]+[A('(#$isa v1 vet)'),A('(#$isa d1 pet)'),A('(#$isa c1 pet)'),A('(#$isa d2 pet)')]
facts+=[A('(owns p1 d1)'),A('(owns p1 c1)'),A('(owns p2 d2)'),A('(owns p3 c2)'),A('(owns v1 d3)'),A('(treats v1 d1)'),A('(treats v1 c2)'),A('(fears c1 d1)'),A('(fears c2 d2)'),A('(fears d3 d1)')]
step('facts',*facts)
TO='#$SubcollectionOfWithRelationToFn'; FR='#$SubcollectionOfWithRelationFromFn'; TOT='#$SubcollectionOfWithRelationToTypeFn'; FRT='#$SubcollectionOfWithRelationFromTypeFn'
COLS=['(%s person owns d1)'%TO,'(%s animal owns p1)'%FR,'(%s dog owns p1)'%FR,'(%s person owns dog)'%TOT,'(%s person owns cat)'%TOT,'(%s animal owns vet)'%FRT,'(%s dog treats vet)'%FRT,'(%s animal fears dog)'%TOT,
'(#$CollectionIntersection2Fn dog pet)','(#$CollectionIntersectionFn (#$TheSet animal pet))','(#$CollectionUnionFn (#$TheSet dog cat))','(#$CollectionDifferenceFn animal dog)','(#$CollectionDifferenceFn pet cat)',
'(%s (%s person owns dog) owns cat)'%(TOT,TOT),'(#$CollectionIntersection2Fn (%s animal owns p1) pet)'%FR,'(%s person owns (#$CollectionIntersection2Fn dog pet))'%TOT]
RS=['(#$implies (#$isa ?X (%s person owns dog)) (dogowner ?X))'%TOT,
'(#$implies (#$isa ?X (%s dog owns p1)) (p1dog ?X))'%FR,
'(#$implies (#$and (#$isa ?X pet) (#$unknownSentence (#$isa ?X (%s animal fears dog)))) (lucky ?X))'%TOT,
'(#$implies (#$isa ?X (#$CollectionIntersection2Fn (%s person owns dog) (%s person owns cat))) (mixed ?X))'%(TOT,TOT)]
step('rules',*[A(r) for r in RS])
def ask(tag,mt='m'):
    fs=[R('(#$isa ?X %s)'%c,'?X',0,mt) for c in COLS]
    for k in range(0,len(fs),8): step('%si%d'%(tag,k//8),*fs[k:k+8])
    step(tag+'c',*[Q(q,mt,D0) for q in ['(#$isa p1 (%s person owns d1))'%TO,'(#$isa p2 (%s person owns d1))'%TO,'(#$isa d1 (%s dog owns p1))'%FR,'(#$isa c1 (%s dog owns p1))'%FR,'(#$isa v1 (%s person owns dog))'%TOT,'(#$isa p3 (%s person owns dog))'%TOT,
      '(#$isa d1 (#$CollectionIntersection2Fn dog pet))','(#$isa d3 (#$CollectionIntersection2Fn dog pet))','(#$isa c1 (#$CollectionUnionFn (#$TheSet dog cat)))','(#$isa c1 (#$CollectionDifferenceFn animal dog))','(#$isa d1 (#$CollectionDifferenceFn animal dog))',
      '(#$not (#$isa p2 (%s person owns d1)))'%TO,'(#$not (#$isa d1 (#$CollectionDifferenceFn animal dog)))']])
    step(tag+'g',*[R(q,t,0,mt) for q,t in [('(#$genls (%s dog owns p1) ?C)'%FR,'?C'),('(#$genls (#$CollectionIntersection2Fn dog pet) ?C)',':c'),('(#$genls (%s person owns dog) ?C)'%TOT,'?C'),('(#$genls (#$CollectionUnionFn (#$TheSet dog cat)) ?C)',':c'),('(#$genls (#$CollectionDifferenceFn animal dog) ?C)','?C')]],
      *[Q(q,mt,D0) for q in ['(#$genls (%s dog owns p1) animal)'%FR,'(#$genls (%s dog owns p1) (%s animal owns p1))'%(FR,FR),'(#$genls (#$CollectionIntersection2Fn dog pet) pet)','(#$genls dog (#$CollectionUnionFn (#$TheSet dog cat)))','(#$genls (%s vet owns dog) (%s person owns animal))'%(TOT,TOT),
        '(#$disjointWith (#$CollectionIntersection2Fn dog pet) cat)','(#$disjointWith (#$CollectionDifferenceFn animal dog) dog)','(#$extentCardinality (%s animal owns p1) ?N)'%FR,'(#$isa (%s dog owns p1) #$Collection)'%FR]])
    step(tag+'r',*[R(q,'?X',d,mt) for q in ['(dogowner ?X)','(p1dog ?X)','(lucky ?X)','(mixed ?X)'] for d in (0,1,2)])
    step(tag+'j',*[R(q,t,1,mt) for q,t in [('(#$and (#$isa ?X (%s person owns dog)) (owns ?X ?Y))'%TOT,'(?X ?Y)'),('(#$and (owns ?P ?A) (#$isa ?A (#$CollectionIntersection2Fn dog pet)))','(?P ?A)'),
      ('(#$and (#$isa ?P person) (#$isa ?A (%s animal owns ?P)) (#$isa ?A cat))'%FR,'(?P ?A)'),('(#$thereExists ?A (#$and (#$isa ?A (%s dog owns ?P)) (#$isa ?P vet)))'%FR,'?P'),
      ('(#$and (dogowner ?X) (#$unknownSentence (mixed ?X)))','?X')]])
ask('t')
step('c1',A('(#$isa d4 (%s dog owns p3))'%FR),A('(#$isa p4 (%s person owns d2))'%TO),A('(#$isa p5 (%s person owns cat))'%TOT),A('(#$isa c3 (#$CollectionIntersection2Fn cat pet))'),A('(#$isa x1 (#$CollectionUnionFn (#$TheSet dog cat)))'),A('(#$isa x2 (#$CollectionDifferenceFn animal dog))'),
  *[Q(q,'m',D0) for q in ['(owns p3 d4)','(#$isa d4 dog)','(owns p4 d2)','(#$isa p4 person)','(owns p5 ?C)','(#$isa p5 person)','(#$isa c3 cat)','(#$isa c3 pet)','(#$isa x1 animal)','(#$isa x1 dog)','(#$isa x2 animal)','(#$isa x2 dog)','(#$not (#$isa x2 dog))']])
ask('u')
step('c2',U('(owns p1 d1)'),A('(owns p2 c1)','m2'),A('(#$isa d3 pet)','m2'),A('(fears d2 d3)'))
ask('v','m2')
step('c3','(cyc-kill *d2*)','(cyc-kill *p1*)')
ask('x')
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

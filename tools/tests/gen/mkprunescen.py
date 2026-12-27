import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='prunescen'
terms=[(n,'ClycPr'+n.capitalize()) for n in 'm m2 vehicle car sportscar truck engine wheel driver fueltype c1 c2 c3 c4 s1 s2 k1 k2 d1 d2 d3 petrol diesel e1'.split()]+[(n,'clycPr'+n.capitalize()) for n in 'haspart fuel likes owns fan roadworthy pollutes fast'.split()]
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
terms+=[(n,'clycPr'+n.capitalize()) for n in 'foo bar sym'.split()]
steps=[]
def step(tag,*forms): steps.append('(pr (list :%s %s))'%(tag,' '.join(forms)))
UV='#$UniversalVocabularyMt'
D1='(:max-transformation-depth 1)'
FW='(:direction :forward)'
def N(pred,mt='m'): return Q('(%s ?X ?Y)'%pred,mt)


D2='(:max-transformation-depth 2)'
D0='(:max-transformation-depth 0)'
setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa m2 #$Microtheory)',UV),A('(#$genlMt m2 m)',UV)]
setup+=[A('(#$isa %s #$Collection)'%c,UV) for c in 'vehicle car sportscar truck engine wheel driver fueltype'.split()]+[A('(#$genls %s #$Individual)'%c,UV) for c in 'vehicle engine wheel driver fueltype'.split()]+[A('(#$genls car vehicle)',UV),A('(#$genls sportscar car)',UV),A('(#$genls truck vehicle)',UV),A('(#$disjointWith car truck)',UV)]
def bp(p,a,b): return [A('(#$isa %s #$BinaryPredicate)'%p,UV),A('(#$arg1Isa %s %s)'%(p,a),UV),A('(#$arg2Isa %s %s)'%(p,b),UV)]
setup+=bp('haspart','vehicle','#$Individual')+bp('fuel','vehicle','fueltype')+bp('likes','driver','vehicle')+bp('owns','driver','vehicle')+bp('fan','driver','vehicle')
for u_ in 'roadworthy pollutes fast'.split(): setup+=[A('(#$isa %s #$UnaryPredicate)'%u_,UV),A('(#$arg1Isa %s vehicle)'%u_,UV)]
step('setup',*setup)
facts=[A('(#$isa c1 car)'),A('(#$isa c2 car)'),A('(#$isa s1 sportscar)'),A('(#$isa k1 truck)'),A('(#$isa k2 truck)'),A('(#$isa d1 driver)'),A('(#$isa d2 driver)'),A('(#$isa petrol fueltype)'),A('(#$isa diesel fueltype)'),A('(#$isa e1 engine)'),A('(haspart k2 e1)'),A('(owns d2 k2)'),A('(likes d2 k1)')]
step('facts',*facts)
MS=['(#$relationAllExists haspart car engine)','(#$relationAllInstance fuel car petrol)','(#$relationInstanceAll likes d1 car)','(#$relationExistsAll owns driver car)','(#$relationAllExistsCount haspart car wheel 4)','(#$relationAll roadworthy car)','(#$relationInstanceExists haspart k1 engine)','(#$relationExistsInstance owns driver k1)','(#$relationAllExistsMin haspart truck wheel 6)','(#$relationAllInstance fuel truck diesel)','(#$relationAll fast sportscar)']
for i_,x_ in enumerate(MS): step('m%d'%i_,A(x_))
RS=['(#$implies (fuel ?X petrol) (pollutes ?X))','(#$implies (#$and (likes ?D ?X) (fast ?X)) (fan ?D ?X))']
step('rules',*[A(r_) for r_ in RS])

# What the planner must give up on (2026-12-27): an unconnected conjunction
# with a part that is false, an evaluated literal whose variable nothing
# binds, rules that would be applied to their own antecedents without end.
# Each question is asked for its number of answers and its halt reason, with
# a time limit, so that a search that runs away shows as a difference.
MT='(:max-time 20)'
def QH(s,d,secs=20): 
    p='(:max-transformation-depth %d :max-time %d)'%(d,secs)
    q='(new-cyc-query %s %s (quote %s))'%(S(s),emit('m'),p)
    return '(list (length %s) (second (multiple-value-list %s)))'%(q,q)
step('more',A('(#$isa foo #$UnaryPredicate)',UV),A('(#$arg1Isa foo #$Thing)',UV),A('(#$isa bar #$UnaryPredicate)',UV),A('(#$arg1Isa bar #$Thing)',UV),*bp('sym','#$Thing','#$Thing'),
     A('(foo 4)'),A('(sym 5 4)'),A('(sym 6 5)'),A('(bar 4)'),
     A('(#$implies (#$and (sym ?M ?N) (foo ?N)) (foo ?M))'),
     A('(#$implies (#$and (#$numericallyEquals ?M ?N) (bar ?N)) (bar ?M))'))
GROUPS=[('split',['(#$and (#$isa owns #$TransitiveBinaryPredicate) (#$relationExistsAll owns ?A ?B) (#$relationExistsAll owns ?B ?C))',
  '(#$and (#$isa owns #$BinaryPredicate) (#$relationExistsAll owns ?A ?B))',
  '(#$and (#$isa owns #$TransitiveBinaryPredicate) (#$relationExistsAll owns ?A ?B))',
  '(#$and (fuel k1 petrol) (#$relationExistsAll owns ?A ?B))',
  '(#$and (fuel c1 petrol) (#$relationExistsAll owns ?A ?B))',
  '(#$and (#$isa c1 truck) (fuel ?X ?F))',
  '(#$and (#$isa c1 car) (fuel ?X ?F))']),
 ('splitrule',['(#$and (pollutes c1) (#$relationExistsAll owns ?A ?B))',
  '(#$and (pollutes k1) (#$relationExistsAll owns ?A ?B))',
  '(#$and (pollutes c1) (pollutes ?X))',
  '(#$and (#$different c1 c2) (#$relationExistsAll owns ?A ?B))',
  '(#$and (#$different c1 c1) (#$relationExistsAll owns ?A ?B))',
  '(#$and (foo 6) (bar ?X))',
  '(#$and (foo 7) (bar ?X))']),
 ('eval',['(foo ?X)','(bar ?X)','(#$and (bar ?N) (#$numericallyEquals ?M ?N))','(#$and (foo ?N) (#$greaterThan ?M ?N))',
  '(#$and (foo ?N) (#$greaterThan ?N 4))','(#$and (foo ?N) (foo ?M) (#$greaterThan ?N ?M))',
  '(#$and (#$greaterThan ?N 0) (#$relationAllExistsCount haspart ?A ?B ?N))']),
 ('macros',['(#$relationExistsAll owns ?C ?V)','(#$relationAllExistsCount haspart ?C ?W ?N)','(#$relationAllExistsCount haspart car wheel ?N)',
  '(#$relationAllExistsCount haspart sportscar wheel ?N)','(#$relationAllExists haspart car ?W)','(#$relationAllExists ?P car ?W)','(#$relationAllExistsMin haspart ?C ?W ?N)'])]
for tag,qs in GROUPS:
    for d in (0,1,2): step('%s%d'%(tag,d),*[QH(q,d) for q in qs])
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

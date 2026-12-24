import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='famscen'
people='ann bob cal dee eve fay gus hal ivy'.split()
terms=[('per','ClycScPerson'),('mal','ClycScMale'),('fem','ClycScFemale')]+[(n,'ClycSc'+n.capitalize()) for n in people]+[('m','ClycScMt'),('mof','ClycScMotherFn')]+[(n,'clycSc'+n.capitalize()) for n in 'parent ancestor sibling age older mother uncle childless grand'.split()]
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


setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV)]+[A('(#$isa %s #$Collection)'%c,UV) for c in 'per mal fem'.split()]
setup+=[A('(#$genls mal per)',UV),A('(#$genls fem per)',UV),A('(#$disjointWith mal fem)',UV)]
for b_ in 'parent ancestor sibling older mother uncle grand'.split():
    setup+=[A('(#$isa %s #$BinaryPredicate)'%b_,UV),A('(#$arg1Isa %s per)'%b_,UV),A('(#$arg2Isa %s per)'%b_,UV)]
setup+=[A('(#$isa age #$BinaryPredicate)',UV),A('(#$arg1Isa age per)',UV),A('(#$arg2Isa age #$Integer)',UV),A('(#$isa childless #$UnaryPredicate)',UV),A('(#$arg1Isa childless per)',UV)]
setup+=[A('(#$isa mof #$UnaryFunction)',UV),A('(#$isa mof #$ReifiableFunction)',UV),A('(#$arg1Isa mof per)',UV),A('(#$resultIsa mof fem)',UV)]
step('setup',*setup)
facts=[A('(#$isa %s fem)'%n) for n in 'ann dee eve fay ivy'.split()]+[A('(#$isa %s mal)'%n) for n in 'bob cal gus hal'.split()]
for p_,c_ in [('ann','cal'),('bob','cal'),('ann','dee'),('bob','dee'),('cal','eve'),('fay','eve'),('cal','gus'),('fay','gus'),('dee','hal'),('eve','ivy')]:
    facts.append(A('(parent %s %s)'%(p_,c_)))
for n_,a_ in zip(people,[70,72,45,43,20,44,18,15,1]): facts.append(A('(age %s %d)'%(n_,a_)))
step('facts',*facts)
rules=[A('(#$implies (parent ?X ?Y) (ancestor ?X ?Y))'),A('(#$implies (#$and (parent ?X ?Y) (ancestor ?Y ?Z)) (ancestor ?X ?Z))'),
 A('(#$implies (#$and (parent ?P ?X) (parent ?P ?Y) (#$different ?X ?Y)) (sibling ?X ?Y))'),
 A('(#$implies (#$and (age ?X ?A) (age ?Y ?B) (#$greaterThan ?A ?B)) (older ?X ?Y))'),
 A('(#$implies (#$and (parent ?X ?Y) (#$isa ?X fem)) (mother ?X ?Y))'),
 A('(#$implies (#$and (sibling ?U ?P) (parent ?P ?X) (#$isa ?U mal)) (uncle ?U ?X))'),
 A('(#$implies (#$and (parent ?X ?Y) (parent ?Y ?Z)) (grand ?X ?Z))'),
 A('(#$implies (#$and (#$isa ?X per) (#$unknownSentence (#$thereExists ?Y (parent ?X ?Y)))) (childless ?X))'),
 A('(#$implies (mother ?X ?Y) (#$equals ?X (mof ?Y)))')]
step('rules',*rules)
D2='(:max-transformation-depth 2)'; D3='(:max-transformation-depth 3)'; D4='(:max-transformation-depth 4)'
def N(q,ds=(D1,D2,D3)): return [Q(q,'m')]+[Q(q,'m',d) for d in ds]
step('ancestors',*N('(ancestor ann ?X)',(D1,D2,D3,D4)),*N('(ancestor ?X ivy)',(D1,D2,D3,D4)),*N('(ancestor ann ivy)',(D2,D4)),*N('(ancestor ?X ?Y)',(D1,D2)),*N('(grand ?X ?Y)',(D1,)),*N('(grand ann ?Y)',(D1,)))
step('siblings',*N('(sibling cal ?X)',(D1,)),*N('(sibling ?X ?Y)',(D1,)),*N('(sibling eve eve)',(D1,)),*N('(uncle ?U ?X)',(D1,D2)),*N('(uncle cal hal)',(D2,)),*N('(#$and (sibling ?X ?Y) (#$isa ?X fem) (#$isa ?Y mal))',(D1,)))
step('ages',*N('(older ann ?X)',(D1,)),*N('(older ?X ann)',(D1,)),*N('(#$and (parent ?P ?C) (older ?C ?P))',(D1,)),*N('(#$and (parent ?P ?C) (age ?P ?A) (age ?C ?B) (#$evaluate ?D (#$DifferenceFn ?A ?B)) (#$greaterThan ?D 26))',()),*N('(#$and (mother ?M ?C) (age ?C ?B) (#$lessThan ?B 20))',(D1,)),*N('(#$thereExists ?C (#$and (parent ?X ?C) (age ?C 1)))',()))
step('negs',*N('(childless ?X)',(D1,)),*N('(childless ivy)',(D1,)),*N('(childless ann)',(D1,)),*N('(#$not (#$isa bob fem))',()),*N('(#$and (#$isa ?X per) (#$not (#$isa ?X fem)))',()),*N('(#$and (#$isa ?X per) (#$unknownSentence (parent ?X ?Y)))',()),*N('(#$and (ancestor ann ?X) (#$unknownSentence (parent ?X ?Z)))',(D2,D3)),*N('(#$not (sibling ann bob))',(D1,)),*N('(#$and (#$isa ?X mal) (#$unknownSentence (#$thereExists ?C (parent ?X ?C))))',()))
step('functions',*N('(#$equals ?X (mof eve))',(D1,)),*N('(#$equals fay (mof eve))',(D1,)),*N('(#$isa (mof eve) ?C)',()),*N('(#$isa (mof ?X) fem)',()),*N('(mother ?M eve)',(D1,)),A('(parent (mof ann) ann)'),*N('(ancestor ?X cal)',(D1,D2)),*N('(#$isa ?X fem)',()),*N('(grand ?X cal)',(D1,)))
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

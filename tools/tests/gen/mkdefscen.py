import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='defscen'
terms=[(n,'ClycDs'+n.capitalize()) for n in 'ani brd pen fsh veh twe opu nem rex car fea m m2 wingof'.split()]+[(n,'clycDs'+n.capitalize()) for n in 'flies swims walks haspart heavier weight'.split()]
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


setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa m2 #$Microtheory)',UV),A('(#$genlMt m2 m)',UV)]
setup+=[A('(#$isa %s #$Collection)'%c,UV) for c in 'ani brd pen fsh veh'.split()]+[A('(#$genls brd ani)',UV),A('(#$genls pen brd)',UV),A('(#$genls fsh ani)',UV),A('(#$disjointWith brd fsh)',UV),A('(#$disjointWith ani veh)',UV)]
for u_ in 'flies swims walks'.split(): setup+=[A('(#$isa %s #$UnaryPredicate)'%u_,UV),A('(#$arg1Isa %s #$Thing)'%u_,UV)]
for b_ in 'haspart heavier'.split(): setup+=[A('(#$isa %s #$BinaryPredicate)'%b_,UV),A('(#$arg1Isa %s #$Thing)'%b_,UV),A('(#$arg2Isa %s #$Thing)'%b_,UV)]
setup+=[A('(#$isa weight #$BinaryPredicate)',UV),A('(#$arg1Isa weight #$Thing)',UV),A('(#$arg2Isa weight #$Mass)',UV),A('(#$isa haspart #$TransitiveBinaryPredicate)',UV)]
setup+=[A('(#$isa wingof #$UnaryFunction)',UV),A('(#$isa wingof #$ReifiableFunction)',UV),A('(#$arg1Isa wingof ani)',UV),A('(#$resultIsa wingof #$Individual)',UV)]
step('setup',*setup)
facts=[A('(#$isa twe brd)'),A('(#$isa opu pen)'),A('(#$isa nem fsh)'),A('(#$isa rex ani)'),A('(#$isa car veh)'),
 A('(weight twe (#$Kilogram 0.1))'),A('(weight opu (#$Kilogram 30))'),A('(weight nem (#$Kilogram 0.2))'),A('(weight rex (#$Kilogram 5000))'),A('(weight car (#$Kilogram 1200))'),
 A('(haspart twe (wingof twe))'),A('(haspart opu (wingof opu))'),A('(weight (wingof opu) (#$Kilogram 2))'),A('(haspart (wingof opu) fea)'),A('(#$isa fea #$Individual)',UV)]
step('facts',*facts)
R1='(#$implies (#$isa ?X brd) (flies ?X))'
rules=[A(R1),A('(#$exceptWhen (#$isa ?X pen) %s)'%R1),A('(#$implies (#$isa ?X fsh) (swims ?X))'),A('(#$implies (#$isa ?X pen) (swims ?X))'),
 A('(#$implies (#$and (#$isa ?X ani) (#$unknownSentence (flies ?X)) (#$unknownSentence (swims ?X))) (walks ?X))'),
 A('(#$implies (#$and (weight ?X ?A) (weight ?Y ?B) (#$greaterThan ?A ?B)) (heavier ?X ?Y))'),
 A('(#$implies (#$isa ?X fsh) (#$not (flies ?X)))')]
step('rules',*rules)
D2='(:max-transformation-depth 2)'
def N(q,ds=(D1,D2),mt='m'): return [Q(q,mt)]+[Q(q,mt,d) for d in ds]
step('defaults',*N('(flies ?X)'),*N('(flies twe)'),*N('(flies opu)'),*N('(#$not (flies opu))'),*N('(#$not (flies nem))'),*N('(swims ?X)'),*N('(walks ?X)'),*N('(walks rex)'),*N('(walks opu)'),*N('(#$and (#$isa ?X brd) (#$unknownSentence (flies ?X)))',()),*N('(#$and (#$isa ?X ani) (swims ?X) (#$isa ?X brd))'))
step('override',A('(flies opu)','m2'),*N('(flies ?X)',(D1,),'m2'),*N('(flies ?X)',(D1,)),A('(#$not (flies twe))','m2'),*N('(flies twe)',(D1,),'m2'),*N('(#$not (flies twe))',(D1,),'m2'),*N('(flies ?X)',(D1,),'m2'),A('(#$isa twe pen)','m2'),*N('(swims ?X)',(D1,),'m2'),A('(#$isa nem brd)','m2'),A('(#$isa car ani)','m2'),A('(#$isa car brd)','m2'))
step('weights',*N('(heavier ?X car)',(D1,)),*N('(heavier car ?X)',(D1,)),*N('(#$and (#$isa ?X ani) (heavier ?X opu))',(D1,)),*N('(#$and (weight ?X ?W) (#$greaterThan ?W (#$Kilogram 1)) (#$lessThan ?W (#$Kilogram 2000)))',()),*N('(#$and (weight opu ?A) (weight (wingof opu) ?B) (#$evaluate ?C (#$DifferenceFn ?A ?B)))',()),*N('(#$and (weight ?X ?W) (#$evaluate ?G (#$QuantityConversionFn #$Gram ?W)) (#$lessThan ?G (#$Gram 500)))',()),*N('(#$and (weight ?X ?W) (#$unknownSentence (#$thereExists ?Y (heavier ?Y ?X))))',(D1,)))
step('parts',*N('(haspart opu ?X)',()),*N('(haspart ?X fea)',()),*N('(haspart twe ?X)',()),*N('(#$isa (wingof twe) ?X)',()),*N('(#$termOfUnit ?T (wingof ?X))',()),*N('(#$and (haspart ?A ?P) (weight ?P ?W))',()),*N('(#$and (#$isa ?X brd) (haspart ?X ?P) (#$natFunction ?P wingof))',()),A('(haspart car (wingof car))'),*N('(haspart car ?X)',()),'(cyc-kill *opu*)','(csetq *opu* (cyc-create-new-ephemeral "ClycDsOpu"))',*N('(haspart ?X fea)',()),*N('(#$termOfUnit ?T (wingof ?X))',()),*N('(swims ?X)',(D1,)))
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

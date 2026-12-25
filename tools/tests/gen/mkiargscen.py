import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='iargscen'
terms=[(n,'ClycIa'+n.capitalize()) for n in 'm animal cat dog food meat plant tool tom rex steak salad hammer'.split()]+[(n,'ClycIa'+n[0].upper()+n[1:]) for n in 'favFn mixFn'.split()]+[(n,'clycIa'+n[0].upper()+n[1:]) for n in 'eats kindEats uses holds'.split()]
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

setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV)]
setup+=[A('(#$isa %s #$Collection)'%c,UV) for c in 'animal cat dog food meat plant tool'.split()]
setup+=[A('(#$genls %s #$Individual)'%c,UV) for c in 'animal food tool'.split()]+[A('(#$genls cat animal)',UV),A('(#$genls dog animal)',UV),A('(#$genls meat food)',UV),A('(#$genls plant food)',UV),A('(#$disjointWith meat plant)',UV),A('(#$disjointWith food tool)',UV)]
def bp(p,a,b): return [A('(#$isa %s #$BinaryPredicate)'%p,UV),A('(#$arg1Isa %s %s)'%(p,a),UV),A('(#$arg2Isa %s %s)'%(p,b),UV)]
setup+=bp('eats','animal','food')+bp('kindEats','#$Collection','#$Collection')+bp('uses','animal','#$Individual')+bp('holds','animal','#$Thing')
setup+=[A('(#$isa favFn #$UnaryFunction)',UV),A('(#$isa favFn #$ReifiableFunction)',UV),A('(#$arg1Isa favFn animal)',UV),A('(#$resultIsa favFn #$Individual)',UV),
        A('(#$isa mixFn #$UnaryFunction)',UV),A('(#$isa mixFn #$ReifiableFunction)',UV),A('(#$isa mixFn #$CollectionDenotingFunction)',UV),A('(#$arg1Isa mixFn #$Collection)',UV),A('(#$resultIsa mixFn #$Collection)',UV)]
step('setup',*setup)
def askl(tag,qs,ds=(0,),mt='m'):
    for d in ds:
        fs=[R(q,t,d,mt) for q,t in qs]
        for k in range(0,len(fs),8): step('%s%d%d'%(tag,d,k//8),*fs[k:k+8])
step('facts',A('(#$isa tom cat)'),A('(#$isa rex dog)'),A('(#$isa steak meat)'),A('(#$isa salad plant)'),A('(#$isa hammer tool)'))
AD=[('(#$admittedSentence (eats tom salad))',':y'),('(#$admittedSentence (eats tom steak))',':y'),('(#$admittedSentence (eats rex salad))',':y'),('(#$admittedSentence (eats rex steak))',':y'),('(#$admittedSentence (kindEats cat meat))',':y'),('(#$admittedSentence (kindEats cat plant))',':y'),('(#$admittedSentence (kindEats dog plant))',':y'),('(#$admittedSentence (kindEats cat food))',':y'),
('(#$admittedSentence (uses tom hammer))',':y'),('(#$admittedSentence (uses tom steak))',':y'),('(#$admittedSentence (uses rex steak))',':y'),('(#$not (eats tom salad))',':y'),('(#$not (eats rex salad))',':y'),('(#$not (kindEats cat plant))',':y'),('(#$not (uses tom steak))',':y'),('(#$admittedArgument salad 2 eats)',':y')]
askl('a',AD)
step('decl',A('(#$interArgNotIsa1-2 eats cat plant)',UV),A('(#$interArgIsa1-2 eats dog meat)',UV),A('(#$interArgGenl1-2 kindEats cat meat)',UV),A('(#$interArgEqualsIsa1-2 uses tom tool)',UV))
askl('b',AD)
step('assert',A('(eats tom salad)'),A('(eats tom steak)'),A('(eats rex salad)'),A('(eats rex steak)'),A('(kindEats cat meat)'),A('(kindEats cat plant)'),A('(kindEats dog plant)'),A('(uses tom hammer)'),A('(uses tom steak)'),A('(uses rex steak)'))
askl('c',[('(eats ?X ?Y)','(?X ?Y)'),('(kindEats ?X ?Y)','(?X ?Y)'),('(uses ?X ?Y)','(?X ?Y)'),('(#$interArgNotIsa1-2 eats ?A ?B)','(?A ?B)'),('(#$interArgGenl1-2 kindEats ?A ?B)','(?A ?B)')])
FQ=[('(#$isa (favFn tom) ?C)','?C'),('(#$isa (favFn tom) meat)',':y'),('(#$isa (favFn tom) plant)',':y'),('(#$isa (favFn rex) ?C)','?C'),('(#$isa (favFn rex) plant)',':y'),('(#$isa (favFn rex) meat)',':y'),('(#$not (#$isa (favFn tom) tool))',':y'),('(#$not (#$isa (favFn tom) plant))',':y'),
('(#$genls (mixFn cat) ?C)','?C'),('(#$genls (mixFn cat) meat)',':y'),('(#$genls (mixFn dog) meat)',':y'),('(#$disjointWith (mixFn cat) tool)',':y'),('(#$disjointWith (mixFn cat) plant)',':y'),('(#$isa ?X meat)','?X'),('(#$admittedSentence (holds rex (favFn tom)))',':y'),('(#$admittedSentence (eats rex (favFn tom)))',':y'),
('(#$admittedSentence (uses rex (favFn tom)))',':y'),('(#$admittedSentence (#$isa (favFn tom) tool))',':y'),('(#$admittedSentence (#$isa (favFn rex) tool))',':y'),('(#$admittedSentence (#$genls (mixFn cat) tool))',':y')]
step('fdecl',A('(#$interArg1ResultIsa favFn cat meat)',UV),A('(#$resultIsaWhenArgIsa favFn plant 1 dog)',UV),A('(#$resultNotIsa favFn tool)',UV),A('(#$interArg1ResultGenls mixFn cat meat)',UV),A('(#$resultDisjointWith mixFn tool)',UV))
askl('f',FQ)
step('freify',A('(holds rex (favFn tom))'),A('(holds tom (favFn rex))'),A('(kindEats (mixFn cat) meat)'),A('(kindEats (mixFn dog) meat)'),A('(#$isa (favFn tom) tool)'),A('(#$isa (favFn rex) meat)'),A('(#$genls (mixFn cat) tool)'))
askl('g',FQ)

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

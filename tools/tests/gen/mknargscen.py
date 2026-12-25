import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='nargscen'
terms=[(n,'ClycNa'+n.capitalize()) for n in 'm animal cat dog food toy kindtype tom rex steak fish ball'.split()]+[(n,'ClycNa'+n[0].upper()+n[1:]) for n in 'petFn'.split()]+[(n,'clycNa'+n[0].upper()+n[1:]) for n in 'eats likes holds kinds kindsb vp sp'.split()]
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
setup+=[A('(#$isa %s #$Collection)'%c,UV) for c in 'animal cat dog food toy kindtype'.split()]
setup+=[A('(#$genls %s #$Individual)'%c,UV) for c in 'animal food toy'.split()]+[A('(#$genls cat animal)',UV),A('(#$genls dog animal)',UV),A('(#$genls kindtype #$Collection)',UV),A('(#$isa cat kindtype)',UV)]
def bp(p,a,b): return [A('(#$isa %s #$BinaryPredicate)'%p,UV),A('(#$arg1Isa %s %s)'%(p,a),UV),A('(#$arg2Isa %s %s)'%(p,b),UV)]
setup+=bp('eats','animal','food')+bp('likes','animal','#$Individual')+bp('holds','#$Individual','#$Individual')+bp('kinds','#$Collection','#$Collection')+bp('kindsb','#$Collection','#$Collection')+bp('sp','#$Individual','#$Individual')
setup+=[A('(#$isa vp #$Predicate)',UV),A('(#$isa vp #$VariableArityRelation)',UV),A('(#$arityMin vp 1)',UV),A('(#$argsIsa vp #$Thing)',UV)]
setup+=[A('(#$isa petFn #$UnaryFunction)',UV),A('(#$isa petFn #$ReifiableFunction)',UV),A('(#$arg1Isa petFn animal)',UV),A('(#$resultIsa petFn #$Individual)',UV)]
step('setup',*setup)
def askl(tag,qs,ds=(0,),mt='m'):
    for d in ds:
        fs=[R(q,t,d,mt) for q,t in qs]
        for k in range(0,len(fs),8): step('%s%d%d'%(tag,d,k//8),*fs[k:k+8])
step('facts',A('(#$isa tom cat)'),A('(#$isa rex dog)'),A('(#$isa steak food)'),A('(#$isa fish food)'),A('(#$isa ball toy)'))
CASES=['(likes tom ball)','(likes tom steak)','(holds tom steak)','(holds tom ball)','(holds steak tom)','(kinds dog cat)','(kinds cat dog)','(kinds animal cat)','(kindsb cat food)','(kindsb food cat)','(kindsb cat dog)','(vp tom ball)','(vp ball)','(vp tom rex steak)','(sp tom ball)','(sp tom rex)','(sp rex tom)']
AD=[('(#$admittedSentence %s)'%c,':y') for c in CASES]+[('(#$not %s)'%c,':y') for c in CASES]+[('(#$admittedArgument ball 2 likes)',':y'),('(#$admittedArgument steak 1 holds)',':y'),('(#$admittedArgument dog 1 kinds)',':y'),('(#$admittedArgument food 2 kindsb)',':y')]
askl('a',AD)
step('decl',A('(#$arg2NotIsa likes toy)',UV),A('(#$argsNotIsa holds food)',UV),A('(#$arg1NotGenl kinds dog)',UV),A('(#$argsNotGenl kindsb food)',UV),A('(#$argsNotIsa vp toy)',UV),A('(#$arg1SometimesIsa sp cat)',UV),A('(#$arg2SometimesIsa sp toy)',UV))
askl('b',AD)
step('assert',*[A(c) for c in CASES])
askl('c',[('(likes ?X ?Y)','(?X ?Y)'),('(holds ?X ?Y)','(?X ?Y)'),('(kinds ?X ?Y)','(?X ?Y)'),('(kindsb ?X ?Y)','(?X ?Y)'),('(vp ?X ?Y)','(?X ?Y)'),('(sp ?X ?Y)','(?X ?Y)'),('(#$arg2NotIsa likes ?C)','?C'),('(#$argsNotIsa ?P food)','?P')])
step('fmt',A('(#$interArgFormat1-2 eats cat #$SingleEntry)',UV),A('(eats tom steak)'),A('(eats tom fish)'),A('(eats rex steak)'),A('(eats rex fish)'),A('(#$resultIsaArgIsaType petFn 1 kindtype)',UV),A('(likes rex (petFn tom))'),A('(likes rex (petFn rex))'))
askl('d',[('(eats ?X ?Y)','(?X ?Y)'),('(#$not (eats tom fish))',':y'),('(#$not (eats rex fish))',':y'),('(#$admittedSentence (eats tom fish))',':y'),('(#$isa (petFn tom) ?C)','?C'),('(#$isa (petFn rex) ?C)','?C'),('(#$isa (petFn tom) cat)',':y'),('(#$isa (petFn tom) animal)',':y')])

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

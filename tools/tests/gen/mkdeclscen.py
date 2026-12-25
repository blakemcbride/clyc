import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='declscen'
terms=[(n,'ClycDc'+n.capitalize()) for n in 'm pos str nec animal cat dog fish pet toy ann bob cal rex tom nemo ball'.split()]+[(n,'ClycDc'+n[0].upper()+n[1:]) for n in 'sameFn kindFn subFn'.split()]+[(n,'clycDc'+n[0].upper()+n[1:]) for n in 'score label age parent chases kinds owner kp kq'.split()]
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
setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa m2 #$Microtheory)',UV),A('(#$genlMt m2 m)',UV)]

setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV)]
setup+=[A('(#$isa %s #$Collection)'%c,UV) for c in 'pos str nec animal cat dog fish pet toy'.split()]
setup+=[A('(#$genls %s #$Individual)'%c,UV) for c in 'animal toy'.split()]+[A('(#$genls %s animal)'%c,UV) for c in 'cat dog fish'.split()]+[A('(#$genls pet #$Individual)',UV)]
def bp(p,a,b): return [A('(#$isa %s #$BinaryPredicate)'%p,UV),A('(#$arg1Isa %s %s)'%(p,a),UV),A('(#$arg2Isa %s %s)'%(p,b),UV)]
setup+=bp('score','animal','pos')+bp('label','animal','str')+bp('age','animal','#$Integer')+bp('parent','animal','animal')+bp('chases','animal','animal')+bp('owner','animal','#$Thing')
setup+=[A('(#$isa kinds #$BinaryPredicate)',UV),A('(#$arg1Isa kinds animal)',UV),A('(#$arg2Isa kinds #$Collection)',UV)]
step('setup',*setup)
step('defns',A('(#$defnIff pos (#$SubLQuoteFn `cyc-positive-integer))',UV),A('(#$defnSufficient str (#$SubLQuoteFn `stringp))',UV),A('(#$defnNecessary nec (#$SubLQuoteFn `integerp))',UV))
step('facts',*([A('(#$isa %s cat)'%x) for x in 'tom'.split()]+[A('(#$isa rex dog)'),A('(#$isa nemo fish)'),A('(#$isa ball toy)'),A('(#$isa ann animal)'),A('(#$isa bob animal)'),A('(#$isa cal animal)')]))
DQ=[('(#$isa 5 pos)',':y'),('(#$isa -5 pos)',':y'),('(#$isa "abc" pos)',':y'),('(#$not (#$isa -5 pos))',':y'),('(#$not (#$isa 5 pos))',':y'),('(#$isa "abc" str)',':y'),('(#$isa 5 str)',':y'),('(#$not (#$isa 5 str))',':y'),
('(#$isa 5 nec)',':y'),('(#$not (#$isa "abc" nec))',':y'),('(#$isa 5 ?C)','?C'),('(#$isa "abc" ?C)','?C'),('(#$quotedIsa 5 pos)',':y'),('(#$admittedArgument 5 2 score)',':y'),('(#$admittedArgument -5 2 score)',':y'),('(#$admittedArgument "x" 2 label)',':y'),
('(#$admittedSentence (score tom 5))',':y'),('(#$admittedSentence (score tom -5))',':y'),('(#$admittedSentence (label tom 5))',':y'),('(#$defnIff pos ?F)','?F'),('(#$defnSufficient str ?F)','?F'),('(#$defnNecessary nec ?F)','?F')]
def askl(tag,qs,ds=(0,),mt='m'):
    for d in ds:
        fs=[R(q,t,d,mt) for q,t in qs]
        for k in range(0,len(fs),8): step('%s%d%d'%(tag,d,k//8),*fs[k:k+8])
askl('d',DQ)
step('dassert',A('(score tom 5)'),A('(score tom -5)'),A('(score tom "x")'),A('(label tom "x")'),A('(label tom 5)'),A('(#$isa 7 nec)'),A('(#$isa "q" nec)'),A('(#$isa ann nec)'),A('(#$isa 9 pos)'),A('(#$isa ann pos)'),A('(#$isa ann str)'))
askl('e',[('(score tom ?X)','?X'),('(label tom ?X)','?X'),('(#$isa ?X nec)','?X'),('(#$isa ?X pos)','?X'),('(#$isa ?X str)','?X'),('(#$isa ann ?C)','?C')])
step('part',A('(#$partitionedInto animal (#$ThePartition cat dog fish))',UV),A('(#$covering pet (#$TheCovering cat dog))',UV),A('(#$completelyAssertedCollection toy)',UV))
PQ=[('(#$disjointWith cat dog)',':y'),('(#$disjointWith cat ?C)','?C'),('(#$not (#$isa tom dog))',':y'),('(#$not (#$isa tom fish))',':y'),('(#$not (#$isa tom cat))',':y'),('(#$not (#$isa ann cat))',':y'),('(#$isa tom pet)',':y'),('(#$genls cat pet)',':y'),
('(#$genls ?C pet)','?C'),('(#$not (#$isa tom toy))',':y'),('(#$not (#$isa ball toy))',':y'),('(#$not (#$isa ?X toy))','?X'),('(#$isa ?X toy)','?X'),('(#$partitionedInto animal (#$ThePartition dog cat fish))',':y'),('(#$covering pet (#$TheCovering dog cat))',':y'),('(#$or (#$isa ann cat) (#$isa ann dog) (#$isa ann fish))',':y'),
('(#$completelyAssertedCollection ?C)','?C'),('(#$not (#$disjointWith cat fish))',':y'),('(#$disjointWith dog animal)',':y')]
askl('p',PQ,(0,1))
step('passert',A('(#$isa tom dog)'),A('(#$isa cal cat)'),A('(#$isa cal fish)'),A('(#$isa ann pet)'),A('(#$isa rex pet)'))
askl('q',[('(#$isa cal ?C)','?C'),('(#$isa tom ?C)','?C'),('(#$isa ?X pet)','?X'),('(#$isa ann ?C)','?C')])
step('fns',A('(#$isa sameFn #$UnaryFunction)',UV),A('(#$isa sameFn #$ReifiableFunction)',UV),A('(#$arg1Isa sameFn #$Collection)',UV),A('(#$resultIsaArg sameFn 1)',UV),
 A('(#$isa subFn #$UnaryFunction)',UV),A('(#$isa subFn #$ReifiableFunction)',UV),A('(#$isa subFn #$CollectionDenotingFunction)',UV),A('(#$arg1Isa subFn #$Collection)',UV),A('(#$resultIsa subFn #$Collection)',UV),A('(#$resultGenlArg subFn 1)',UV),
 A('(#$isa kindFn #$UnaryFunction)',UV),A('(#$isa kindFn #$ReifiableFunction)',UV),A('(#$arg1Isa kindFn animal)',UV),A('(#$resultIsaArgIsa kindFn 1)',UV),A('(owner tom (sameFn dog))'),A('(owner tom (kindFn rex))'),A('(kinds tom (subFn cat))'))
FQ=[('(#$isa (sameFn dog) dog)',':y'),('(#$isa (sameFn dog) animal)',':y'),('(#$isa (sameFn dog) cat)',':y'),('(#$isa (sameFn dog) ?C)','?C'),('(#$isa (sameFn cat) cat)',':y'),('(#$genls (subFn cat) cat)',':y'),('(#$genls (subFn cat) animal)',':y'),('(#$genls (subFn cat) ?C)','?C'),
('(#$genls (subFn fish) fish)',':y'),('(#$isa (kindFn rex) dog)',':y'),('(#$isa (kindFn rex) animal)',':y'),('(#$isa (kindFn rex) cat)',':y'),('(#$isa (kindFn rex) ?C)','?C'),('(#$isa (kindFn tom) cat)',':y'),('(#$isa ?X dog)','?X'),('(#$genls ?X cat)','?X'),
('(#$not (#$isa (sameFn dog) cat))',':y'),('(#$not (#$isa (kindFn rex) fish))',':y'),('(#$disjointWith (subFn cat) dog)',':y')]
askl('f',FQ)
step('slots',A('(#$isa age #$StrictlyFunctionalSlot)',UV),A('(#$isa parent #$AntiTransitiveBinaryPredicate)',UV),A('(#$isa chases #$AntiSymmetricBinaryPredicate)',UV),A('(#$argsGenl kinds animal)',UV),A('(#$interArgIsa1-2 owner cat toy)',UV),A('(#$requiredArg1Pred fish age)',UV),
 A('(age tom 3)'),A('(age tom 4)'),A('(age rex 3)'),A('(parent tom rex)'),A('(parent rex nemo)'),A('(parent tom nemo)'),A('(chases tom rex)'),A('(chases rex tom)'),A('(chases tom tom)'),A('(kinds rex dog)'),A('(kinds rex toy)'),A('(owner tom ball)'),A('(owner tom rex)'),A('(owner rex tom)'))
SQ=[('(age tom ?X)','?X'),('(#$not (age tom 4))',':y'),('(#$not (age tom 3))',':y'),('(#$not (age rex 9))',':y'),('(#$not (age nemo 9))',':y'),('(parent ?X ?Y)','(?X ?Y)'),('(#$not (parent tom nemo))',':y'),('(#$not (parent rex tom))',':y'),
('(chases ?X ?Y)','(?X ?Y)'),('(#$not (chases rex tom))',':y'),('(#$not (chases tom rex))',':y'),('(kinds rex ?X)','?X'),('(owner ?X ?Y)','(?X ?Y)'),('(#$admittedSentence (owner tom rex))',':y'),('(#$admittedSentence (kinds rex toy))',':y'),('(#$admittedSentence (age tom 9))',':y'),
('(#$admittedSentence (parent tom nemo))',':y'),('(age nemo ?X)','?X'),('(#$thereExists ?X (age nemo ?X))',':y'),('(#$requiredArg1Pred fish ?P)','?P'),('(#$isa age ?C)','?C')]
askl('s',SQ)
step('ag',A('(#$isa kp #$BinaryPredicate)',UV),A('(#$arg1Isa kp #$Collection)',UV),A('(#$arg2Isa kp #$Collection)',UV),A('(#$argsGenl kp animal)',UV),A('(#$isa kq #$BinaryPredicate)',UV),A('(#$arg1Isa kq #$Collection)',UV),A('(#$arg2Isa kq #$Collection)',UV),A('(#$arg1Genl kq animal)',UV),A('(#$arg2Genl kq animal)',UV))
askl('g',[('(#$admittedSentence (%s %s))'%(p_,a_),':y') for p_ in ('kp','kq') for a_ in ('cat dog','toy cat','cat toy','cat animal','pet cat')]+[('(#$admittedArgument toy 1 kp)',':y'),('(#$admittedArgument toy 1 kq)',':y'),('(#$admittedArgument cat 2 kp)',':y'),('(#$argsGenl kp ?C)','?C'),('(#$argGenl kp 1 ?C)','?C'),('(#$argGenl kq 1 ?C)','?C')])
step('gassert',*[A('(%s %s)'%(p_,a_)) for p_ in ('kp','kq') for a_ in ('cat dog','toy cat','cat toy','pet cat')])
askl('h',[('(kp ?X ?Y)','(?X ?Y)'),('(kq ?X ?Y)','(?X ?Y)')])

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

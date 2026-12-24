import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='excscen'
terms=[(n,'ClycEx'+n.capitalize()) for n in 'm m2 animal bird penguin bat fish robin tweety rob pingu pat polly batty nemo rex'.split()]+[(n,'clycEx'+n.capitalize()) for n in 'chases legs friend flies swims sings injured caged wild nests diver tame'.split()]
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
MONO='(:strength :monotonic)'
def N(q,ds=(D1,D2),mt='m'): return [Q(q,mt)]+[Q(q,mt,d) for d in ds]
def NS(*qs,mt='m'): return [Q(q,mt) for q in qs]
setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa m2 #$Microtheory)',UV),A('(#$genlMt m2 m)',UV)]
setup+=[A('(#$isa %s #$Collection)'%c,UV) for c in 'animal bird penguin bat fish robin'.split()]+[A('(#$genls bird animal)',UV),A('(#$genls penguin bird)',UV),A('(#$genls robin bird)',UV),A('(#$genls bat animal)',UV),A('(#$genls fish animal)',UV),A('(#$disjointWith bird bat)',UV),A('(#$disjointWith bird fish)',UV),A('(#$disjointWith penguin robin)',UV)]
def bp(p,a,b): return [A('(#$isa %s #$BinaryPredicate)'%p,UV),A('(#$arg1Isa %s %s)'%(p,a),UV),A('(#$arg2Isa %s %s)'%(p,b),UV)]
setup+=bp('chases','animal','animal')+bp('legs','animal','#$Integer')+bp('friend','animal','animal')
for u_ in 'flies swims sings injured caged wild nests diver tame'.split(): setup+=[A('(#$isa %s #$UnaryPredicate)'%u_,UV),A('(#$arg1Isa %s animal)'%u_,UV)]
setup+=[A('(#$arg2Format legs #$SingleEntry)',UV)]
step('setup',*setup)
facts=[A('(#$isa tweety robin)'),A('(#$isa rob robin)'),A('(#$isa pingu penguin)'),A('(#$isa pat penguin)'),A('(#$isa polly bird)'),A('(#$isa batty bat)'),A('(#$isa nemo fish)'),A('(#$isa rex animal)'),
 A('(injured rob)'),A('(caged polly)'),A('(wild tweety)'),A('(wild pingu)'),A('(chases rex tweety)'),A('(chases rex nemo)'),A('(friend pingu nemo)')]
step('facts',*facts)
R1='(#$implies (#$isa ?X bird) (flies ?X))'
R2='(#$implies (#$isa ?X bird) (legs ?X 2))'
R3='(#$implies (#$isa ?X bird) (sings ?X))'
R4='(#$implies (#$isa ?X fish) (swims ?X))'
R5='(#$implies (#$isa ?X penguin) (swims ?X))'
R6='(#$implies (#$and (flies ?X) (wild ?X)) (nests ?X))'
R7='(#$implies (#$and (swims ?X) (#$isa ?X bird)) (diver ?X))'
R8='(#$implies (chases ?A ?B) (#$not (friend ?A ?B)))'
R9='(#$implies (#$isa ?X bat) (flies ?X))'
R10='(#$implies (#$and (#$isa ?X animal) (#$unknownSentence (wild ?X))) (tame ?X))'
def s(tag,*f): step(tag,*f)
s('rules',A(R1),A(R2),A(R3),A(R4),A(R5),A(R6),A(R7),A(R8),A(R9),A(R10))
ALL=['(flies ?X)','(legs ?X ?N)','(sings ?X)','(swims ?X)','(nests ?X)','(diver ?X)','(tame ?X)','(#$not (flies ?X))','(#$not (friend ?A ?B))']
def allq(mt='m'):
    fs=[]
    for q in ALL: fs+=[Q(q,mt,D1),Q(q,mt,D2)]
    return fs
s('base',*allq())
s('x1',A('(#$exceptFor pingu %s)'%R1),*allq())
s('x2',A('(#$exceptWhen (injured ?X) %s)'%R1),*allq())
s('x3',A('(#$exceptWhen (#$isa ?X penguin) %s)'%R1),*allq())
s('x4',A('(#$exceptWhen (caged ?X) %s)'%R3),A('(#$exceptFor nemo %s)'%R4),A('(#$exceptWhen (#$and (#$isa ?X penguin) (injured ?X)) %s)'%R5),*allq())
s('neg',A('(#$not (flies polly))'),A('(#$not (sings tweety))'),A('(flies pat)'),A('(#$not (swims pat))'),A('(legs rob 1)'),*allq(),*NS('(flies polly)','(#$not (flies polly))','(flies pat)','(sings tweety)','(swims pat)','(legs rob ?N)'),Q('(legs rob ?N)','m',D1),Q('(flies pat)','m',D1),Q('(swims pat)','m',D1),Q('(#$not (swims pat))','m',D1))
s('mono',A('(#$implies (#$isa ?X robin) (flies ?X))','m',MONO),A('(#$implies (#$isa ?X penguin) (#$not (flies ?X)))','m',MONO),*allq(),Q('(flies rob)','m',D1),Q('(#$not (flies pat))','m',D1),Q('(#$not (flies pingu))','m',D1),Q('(flies pat)','m',D1))
s('local',A('(#$exceptFor tweety %s)'%R1,'m2'),A('(injured pingu)','m2'),A('(#$exceptWhen (wild ?X) %s)'%R2,'m2'),*allq('m2'),*allq())
s('undo',U('(#$exceptFor pingu %s)'%R1),U('(#$exceptWhen (injured ?X) %s)'%R1),U('(#$exceptWhen (#$isa ?X penguin) %s)'%R1),*allq(),U('(injured rob)'),U('(caged polly)'),*allq(),U(R1),*allq(),A(R1),*allq())
s('killed','(cyc-kill *penguin*)','(csetq *penguin* (cyc-create-new-ephemeral "ClycExPenguin"))',*allq(),'(cyc-kill *injured*)','(csetq *injured* (cyc-create-new-ephemeral "clycExInjured"))',*allq(),*allq('m2'))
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

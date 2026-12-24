import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='typefam2'
terms=[('c1','ClycTyKind'),('c2','ClycTySubKind'),('c3','ClycTyOtherKind'),('c4','ClycTyKindType'),('i1','ClycTyItemA'),('i2','ClycTyItemB'),('i3','ClycTyItemC'),('j1','ClycTyOtherA'),
('m','ClycTyMt'),('pa','clycTyA'),('pb','clycTyB'),('pc','clycTyC'),('pd','clycTyD'),('pe','clycTyE'),('pg','clycTyG'),('ph','clycTyH'),('pk','clycTyK'),('pv','clycTyV'),('pt','clycTyT'),('pn','clycTyN'),('fn','ClycTyFn'),('z','ClycTyUntyped'),('c5','ClycTyC5'),('c6','ClycTyC6'),('c7','ClycTyC7')]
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


setup=[A('(#$isa %s #$Collection)'%c,UV) for c in 'c1 c2 c3 c4 c5 c6 c7'.split()]+[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$genls c2 c1)',UV),A('(#$disjointWith c1 c3)',UV),A('(#$genls c4 #$Collection)',UV)]
for b_ in 'pa pb pc pd pe pg ph pk pn'.split():
    setup+= [A('(#$isa %s #$BinaryPredicate)'%b_,UV)]
setup+=[A('(#$isa i1 c2)'),A('(#$isa i2 c1)'),A('(#$isa i3 c1)'),A('(#$isa j1 c3)')]
step('setup',*setup)
AA=lambda s:Q('(#$admittedSentence %s)'%s)
AG=lambda t,n,p:Q('(#$admittedArgument %s %s %s)'%(t,n,p))
step('u',A('(#$arg1Isa pa c1)',UV),A('(#$arg2Isa pa c3)',UV),AG('z',1,'pa'),AG('z',2,'pa'),AA('(pa z j1)'),AA('(pa z z)'),A('(pa z j1)'),AG('i2',1,'pa'),AG('i1',1,'pa'),AG('i1',2,'pa'),AG('5',1,'pa'),AG('"s"',1,'pa'),AG('c1',1,'pa'),AA('(pa c1 j1)'),A('(pa c1 j1)'),AG('#$Thing',1,'pa'),AG('#$PlanetMars',1,'pa'),AA('(pa #$PlanetMars j1)'),A('(pa #$PlanetMars j1)'))
step('g',A('(#$arg1Genl pb c1)',UV),A('(#$arg2Isa pb c4)',UV),AA('(pb c2 c1)'),AA('(pb c3 c1)'),AA('(pb i1 c1)'),AA('(pb z c1)'),AG('c2',1,'pb'),AG('z',1,'pb'),AG('c6',1,'pb'),A('(pb c3 c1)'),A('(#$genls c5 c3)',UV),A('(pb c5 c1)'),A('(#$genls c7 c6)',UV),A('(pb c7 c1)'),A('(pb c6 c1)'),A('(pb j1 c1)'),A('(pb z c1)'),A('(pb #$Planet c1)'),A('(#$genls c3 c6)',UV),A('(pb c3 c2)'),Q('(pb ?X ?Y)'))
step('t',A('(#$isa pt #$TernaryPredicate)',UV),A('(#$arg1Isa pt c1)',UV),A('(#$arg2Isa pt #$Integer)',UV),A('(#$arg3Isa pt #$CharacterString)',UV),A('(#$arg1Isa pc #$Thing)',UV),A('(#$arg2Isa pc #$Thing)',UV),A('(#$arg1Isa pn #$Thing)',UV),A('(#$arg2Isa pn #$ScalarInterval)',UV),
 A('(pt i2 (#$PlusFn 1 2) "three")'),A('(pc i1 (#$PlusFn 1 2))'),A('(pn i1 (#$PlusFn 1 2))'),A('(pt i2 (#$TimesFn 2 2) "four")'),Q('(pt ?X ?Y ?Z)'),Q('(pc ?X ?Y)'),Q('(pn ?X ?Y)'),AA('(pt i1 5 "x")'),AA('(pt i1 5.5 "x")'),AA('(pt i2 (#$PlusFn 1 2) "x")'),AG('(#$PlusFn 1 2)',2,'pt'),AG('i1',2,'pt'),AG('5',2,'pt'),AG('(#$PlusFn 1 2)',2,'pn'),AG('(#$PlusFn 1 2)',2,'pc'))
step('f',A('(#$isa fn #$UnaryFunction)',UV),A('(#$isa fn #$ReifiableFunction)',UV),A('(#$arg1Isa fn c1)',UV),A('(#$resultIsa fn c3)',UV),A('(pa i1 (fn z))'),A('(pa i1 (fn j1))'),AA('(pa i1 (fn j1))'),AA('(pa i1 (fn i2))'),AA('(pa i1 (fn z))'),Q('(#$isa (fn j1) ?C)'),A('(pc i1 (fn j1))'),A('(pc i1 (fn i3))'),A('(pc i1 (fn (fn i3)))'),Q('(pc ?X ?Y)'),Q('(#$isa ?X c3)'),AG('(fn j1)',2,'pc'),AG('(fn i3)',2,'pc'),AG('(fn i3)',2,'pa'),AG('(fn z)',2,'pa'))
step('neg',A('(#$arg1Isa pd #$Thing)',UV),A('(#$arg2Isa pd #$Thing)',UV),A('(#$arg2Format pd #$SingleEntry)',UV),A('(pd i1 i2)'),Q('(#$not (pd i1 i3))'),Q('(#$not (pd i1 ?X))'),Q('(#$not (pd i2 i3))'),Q('(#$not (pd i1 i2))'),
 A('(#$arg1Isa pe #$Thing)',UV),A('(#$arg2Isa pe #$Thing)',UV),A('(#$arg1Format pe #$SingleEntry)',UV),A('(pe i1 i2)'),A('(pe i3 i2)'),A('(pe i1 i3)'),Q('(#$not (pe i3 i2))'),Q('(#$not (pe i1 j1))'),Q('(pe ?X ?Y)'),
 Q('(#$not (#$admittedSentence (pa j1 i1)))'),Q('(#$not (#$admittedSentence (pa i1 j1)))'),Q('(#$not (#$admittedSentence (pa z j1)))'),Q('(#$not (#$admittedArgument j1 1 pa))'),Q('(#$not (#$admittedArgument z 1 pa))'),Q('(#$not (#$admittedArgument i1 1 pa))'),Q('(#$not (#$admittedSentence (pd i1 i3)))'))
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

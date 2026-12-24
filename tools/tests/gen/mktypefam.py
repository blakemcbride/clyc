import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='typefam'
terms=[('c1','ClycTyKind'),('c2','ClycTySubKind'),('c3','ClycTyOtherKind'),('c4','ClycTyKindType'),('i1','ClycTyItemA'),('i2','ClycTyItemB'),('i3','ClycTyItemC'),('j1','ClycTyOtherA'),
('m','ClycTyMt'),('pa','clycTyA'),('pb','clycTyB'),('pc','clycTyC'),('pd','clycTyD'),('pe','clycTyE'),('pg','clycTyG'),('ph','clycTyH'),('pk','clycTyK'),('pv','clycTyV'),('pt','clycTyT'),('pn','clycTyN'),('fn','ClycTyFn')]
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

setup=[A('(#$isa %s #$Collection)'%c,UV) for c in 'c1 c2 c3 c4'.split()]+[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$genls c2 c1)',UV),A('(#$disjointWith c1 c3)',UV),A('(#$genls c4 #$Collection)',UV)]
for b_ in 'pa pb pc pd pe pg ph pk pn'.split():
    setup+= [A('(#$isa %s #$BinaryPredicate)'%b_,UV)]
setup+=[A('(#$isa i1 c2)'),A('(#$isa i2 c1)'),A('(#$isa i3 c1)'),A('(#$isa j1 c3)')]
step('setup',*setup)
AA=lambda s:Q('(#$admittedSentence %s)'%s)
step('isa',A('(#$arg1Isa pa c1)',UV),A('(#$arg2Isa pa c3)',UV),A('(pa i1 j1)'),A('(pa j1 i1)'),A('(pa i1 i2)'),A('(pa i1 5)'),A('(pa i1 "x")'),A('(pa i1 c3)'),A('(pa i1 j1 j1)'),A('(pa i1)'),
 Q('(pa ?X ?Y)'),Q('(#$admittedArgument i1 1 pa)'),Q('(#$admittedArgument j1 1 pa)'),Q('(#$admittedArgument ?X 2 pa)'),Q('(#$admittedArgument i1 ?N pa)'),AA('(pa i1 j1)'),AA('(pa j1 i1)'),AA('(pa i1 i2 i3)'),Q('(#$not (pa j1 i1))'),Q('(#$not (#$admittedSentence (pa j1 i1)))'),Q('(#$not (#$admittedArgument j1 1 pa))'))
step('genl',A('(#$arg1Genl pb c1)',UV),A('(#$arg2Isa pb c4)',UV),A('(pb c2 c1)'),A('(pb c3 c1)'),A('(pb i1 c1)'),A('(#$isa c2 c4)',UV),A('(pb c2 c2)'),A('(pb c1 c2)'),Q('(pb ?X ?Y)'),Q('(#$admittedArgument c2 1 pb)'),Q('(#$admittedArgument c3 1 pb)'),Q('(#$admittedArgument i1 1 pb)'),Q('(#$admittedArgument c2 2 pb)'),Q('(#$admittedArgument c1 2 pb)'),AA('(pb c2 c2)'),AA('(pb c3 c2)'))
step('inter',A('(#$arg1Isa pc #$Thing)',UV),A('(#$arg2Isa pc #$Thing)',UV),A('(#$interArgIsa1-2 pc c2 c3)',UV),A('(pc i1 j1)'),A('(pc i1 i2)'),A('(pc i2 i3)'),A('(pc i2 j1)'),Q('(pc ?X ?Y)'),AA('(pc i1 i2)'),AA('(pc i1 j1)'),AA('(pc i2 i2)'))
step('format',A('(#$arg1Isa pd #$Thing)',UV),A('(#$arg2Isa pd #$Thing)',UV),A('(#$arg2Format pd #$SingleEntry)',UV),A('(pd i1 i2)'),A('(pd i1 i3)'),A('(pd i2 i3)'),A('(pd i1 i2)'),Q('(pd ?X ?Y)'),Q('(pd i1 ?Y)'),Q('(#$not (pd i1 i3))'),Q('(#$not (pd i1 j1))'),Q('(#$not (pd i3 j1))'),AA('(pd i1 i3)'),U('(pd i1 i2)'),A('(pd i1 i3)'),Q('(pd i1 ?Y)'))
step('funct',A('(#$arg1Isa pe #$Thing)',UV),A('(#$arg2Isa pe #$Thing)',UV),A('(#$strictlyFunctionalInArgs pe 2)',UV),A('(pe i1 i2)'),A('(pe i1 i3)'),A('(pe i2 i3)'),Q('(pe ?X ?Y)'),Q('(#$not (pe i1 i3))'),Q('(#$not (pe i3 i1))'),
 A('(#$arg1Isa pn #$Thing)',UV),A('(#$arg2Isa pn #$Thing)',UV),A('(#$functionalInArgs pn 2)',UV),A('(pn i1 i2)'),A('(pn i1 i3)'),Q('(pn ?X ?Y)'),Q('(#$not (pn i1 j1))'))
step('kinds',A('(#$isa pg #$IrreflexiveBinaryPredicate)',UV),A('(#$isa pg #$AsymmetricBinaryPredicate)',UV),A('(#$arg1Isa pg #$Thing)',UV),A('(#$arg2Isa pg #$Thing)',UV),A('(pg i1 i1)'),A('(pg i1 i2)'),A('(pg i2 i1)'),A('(pg i2 i3)'),Q('(pg ?X ?Y)'),AA('(pg i3 i3)'),AA('(pg i2 i1)'),Q('(#$not (pg i2 i1))'),Q('(#$not (pg i3 i3))'),Q('(#$not (pg i3 i1))'))
step('negpred',A('(#$arg1Isa ph #$Thing)',UV),A('(#$arg2Isa ph #$Thing)',UV),A('(#$arg1Isa pk #$Thing)',UV),A('(#$arg2Isa pk #$Thing)',UV),A('(#$negationPreds ph pk)',UV),A('(ph i1 i2)'),A('(pk i1 i2)'),A('(pk i2 i3)'),A('(ph i2 i3)'),A('(#$not (ph i1 i2))'),Q('(ph ?X ?Y)'),Q('(pk ?X ?Y)'),Q('(#$not (pk ?X ?Y))'),Q('(#$not (ph ?X ?Y))'),AA('(pk i1 i2)'))
step('var',A('(#$isa pv #$VariableArityRelation)',UV),A('(#$isa pv #$Predicate)',UV),A('(#$arityMin pv 2)',UV),A('(#$arityMax pv 3)',UV),A('(#$argsIsa pv c1)',UV),A('(pv i1 i2)'),A('(pv i1 i2 i3)'),A('(pv i1)'),A('(pv i1 i2 i3 i1)'),A('(pv i1 j1)'),A('(pv i1 i2 j1)'),Q('(pv ?X ?Y)'),Q('(pv ?X ?Y ?Z)'),Q('(#$admittedArgument j1 3 pv)'),Q('(#$admittedArgument i1 3 pv)'),Q('(#$arity pv ?N)'),Q('(#$arityMin pv ?N)'))
step('tern',A('(#$isa pt #$TernaryPredicate)',UV),A('(#$arg1Isa pt c1)',UV),A('(#$arg2Isa pt #$Integer)',UV),A('(#$arg3Isa pt #$CharacterString)',UV),A('(pt i1 5 "five")'),A('(pt i1 "five" 5)'),A('(pt i1 5.5 "x")'),A('(pt i1 -3 "")'),A('(pt j1 1 "one")'),A('(pt i2 (#$PlusFn 1 2) "three")'),Q('(pt ?X ?Y ?Z)'),Q('(pt i1 ?N "five")'),Q('(#$admittedArgument 5.5 2 pt)'),Q('(#$admittedArgument 7 2 pt)'),Q('(#$admittedArgument "s" 3 pt)'),Q('(#$admittedArgument i1 3 pt)'))
step('fn',A('(#$isa fn #$UnaryFunction)',UV),A('(#$isa fn #$ReifiableFunction)',UV),A('(#$arg1Isa fn c1)',UV),A('(#$resultIsa fn c3)',UV),A('(pa i1 (fn i2))'),A('(pa i1 (fn j1))'),A('(pa (fn i1) j1)'),A('(pa i2 (fn (fn i1)))'),Q('(pa ?X ?Y)'),Q('(#$isa (fn i2) ?C)'),Q('(#$isa (fn j1) c3)'),Q('(#$admittedArgument (fn i3) 2 pa)'),Q('(#$admittedArgument (fn i3) 1 pa)'),Q('(#$admittedArgument (fn j1) 2 pa)'),Q('(#$admittedArgument j1 1 fn)'))
step('dis',A('(#$isa i1 c3)'),A('(#$isa j1 c2)'),A('(#$genls c3 c1)',UV),A('(#$genls c1 c2)',UV),A('(#$disjointWith c2 c1)',UV),A('(#$isa c1 c1)',UV),Q('(#$isa ?X c3)'),Q('(#$genls ?X c1)'),Q('(#$genls c1 ?X)'),Q('(#$disjointWith c2 c3)'),Q('(#$isa c1 ?X)'))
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

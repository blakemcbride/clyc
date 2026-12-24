import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='typefam3'
terms=[('c1','ClycTyKind'),('c2','ClycTySubKind'),('c3','ClycTyOtherKind'),('c4','ClycTyKindType'),('i1','ClycTyItemA'),('i2','ClycTyItemB'),('i3','ClycTyItemC'),('j1','ClycTyOtherA'),
('m','ClycTyMt'),('pa','clycTyA'),('pb','clycTyB'),('pc','clycTyC'),('pd','clycTyD'),('pe','clycTyE'),('pg','clycTyG'),('ph','clycTyH'),('pk','clycTyK'),('pv','clycTyV'),('pt','clycTyT'),('pn','clycTyN'),('fn','ClycTyFn'),('z','ClycTyUntyped'),('fg','ClycTyGFn'),('fh','ClycTyHFn'),('fu','ClycTyUFn'),('c5','ClycTyC5'),('c6','ClycTyC6'),('c7','ClycTyC7')]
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
setup+=[A('(#$arg1Isa pa c1)',UV),A('(#$arg2Isa pa c3)',UV),A('(#$arg1Isa pc #$Thing)',UV),A('(#$arg2Isa pc #$Thing)',UV),A('(#$arg1Isa pn #$Thing)',UV),A('(#$arg2Isa pn #$Integer)',UV)]
for f_,r_ in (('fn','ReifiableFunction'),('fg','ReifiableFunction'),('fh','ReifiableFunction'),('fu','UnreifiableFunction')):
    setup+=[A('(#$isa %s #$UnaryFunction)'%f_,UV),A('(#$isa %s #$%s)'%(f_,r_),UV)]
setup+=[A('(#$arg1Isa fn c1)',UV),A('(#$resultIsa fn c3)',UV),A('(#$arg1Isa fg #$Thing)',UV),A('(#$resultIsa fg c1)',UV),A('(#$arg1Isa fh #$Thing)',UV),A('(#$arg1Isa fu c1)',UV),A('(#$resultIsa fu c3)',UV)]
step('setup',*setup)
AA=lambda s:Q('(#$admittedSentence %s)'%s)
AG=lambda t,n,p:Q('(#$admittedArgument %s %s %s)'%(t,n,p))
step('a',A('(pa i1 (fn z))'),Q('(#$isa (fn z) c3)'),Q('(#$isa (fn z) ?C)'),AG('(fn z)',2,'pa'),AA('(pa i1 (fn z))'),Q('(pa i1 ?X)'),A('(#$isa z c1)'),AG('(fn z)',2,'pa'),AA('(pa i1 (fn z))'),Q('(#$isa (fn z) c3)'))
step('b',A('(pc i1 (fn j1))'),Q('(#$isa (fn j1) c3)'),Q('(#$isa (fn j1) ?C)'),A('(pa i1 (fn j1))'),AG('(fn j1)',2,'pa'),AG('(fn j1)',2,'pc'),AA('(pc i1 (fn j1))'))
step('c',Q('(#$isa (fn i3) c3)'),AG('(fn i3)',2,'pa'),A('(pc i1 (fn (fn i3)))'),A('(pc i1 (fn i3))'),A('(pc i1 (fn (fn i3)))'),A('(pc i1 (fn (fn z)))'),A('(pc i1 (fn (fn j1)))'),A('(pc i1 (fn (fg j1)))'),A('(pc i1 (fn (fh j1)))'),A('(pc i1 (fn (fh i1)))'),A('(pc i1 (fh (fn j1)))'),Q('(pc ?X ?Y)'))
step('d',A('(pa i1 (fh i1))'),A('(pc i1 (fh i1))'),A('(pa (fh i1) j1)'),A('(pa (fg j1) j1)'),A('(pn i1 (#$PlusFn 1 2))'),A('(pn i1 (fh i1))'),A('(pn i1 (fg i1))'),A('(pn i1 3)'),Q('(pa ?X ?Y)'),Q('(pn ?X ?Y)'))
step('e',A('(pa i1 (fu i2))'),A('(pa i1 (fu j1))'),A('(pa i1 (fu z))'),A('(pc i1 (fu j1))'),A('(pc i1 (fu (fu i2)))'),A('(pc i1 (fu (fg j1)))'),A('(pa (fu i2) j1)'),Q('(pa ?X ?Y)'),Q('(pc i1 ?Y)'),AG('(fu i2)',2,'pa'),AG('(fu j1)',2,'pa'),AG('(fu j1)',2,'pc'),Q('(#$isa (fu j1) ?C)'),Q('(#$isa (fu i2) ?C)'))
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

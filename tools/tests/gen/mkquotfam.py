import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='quotfam'
terms=[('c1', 'ClycQoKind'), ('c2', 'ClycQoTop'), ('c3', 'ClycQoOther'), ('i1', 'ClycQoItemA'), ('i2', 'ClycQoItemB'), ('i3', 'ClycQoItemC'), ('m', 'ClycQoMt'), ('pq', 'clycQoQ'), ('pr', 'clycQoR'), ('ps', 'clycQoS'), ('pk', 'clycQoK')]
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


setup=[A('(#$isa %s #$Collection)'%c,UV) for c in 'c1 c2 c3'.split()]+[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$genls c1 c2)',UV),A('(#$disjointWith c1 c3)',UV)]
for b_ in 'pq pr ps pk'.split():
    setup+= [A('(#$isa %s #$BinaryPredicate)'%b_,UV)]
setup+=[A('(#$isa i%d #$Individual)'%k,UV) for k in (1,2,3)]
step('setup',*setup)
step('qisa',A('(#$quotedIsa i1 c1)'),Q('(#$quotedIsa i1 ?C)'),Q('(#$quotedIsa ?X c1)'),Q('(#$quotedIsa i1 c2)'),Q('(#$quotedIsa ?X c2)'),Q('(#$isa i1 c1)'),Q('(#$not (#$quotedIsa i2 c1))'),Q('(#$not (#$quotedIsa i1 c3))'),A('(#$quotedIsa i1 c3)'),Q('(#$quotedIsa i1 #$CycLConstant)'),Q('(#$quotedIsa i1 #$CycLTerm)'),Q('(#$quotedIsa 5 #$CycLTerm)'),Q('(#$quotedIsa (ps i1 i2) #$CycLSentence)'),Q('(#$quotedIsa (ps i1 ?X) #$CycLOpenExpression)'),Q('(#$quotedIsa "s" #$CycLConstant)'),Q('(#$isa (#$Quote i1) c1)'),Q('(#$quotedIsa (#$Quote i1) c1)'))
step('argq',A('(#$arg1QuotedIsa pk c1)',UV),A('(#$arg2Isa pk #$Thing)',UV),A('(pk i1 i2)'),A('(pk i2 i2)'),A('(pk i3 i1)'),Q('(pk ?X ?Y)'),Q('(#$admittedArgument i1 1 pk)'),Q('(#$admittedArgument i2 1 pk)'),Q('(#$admittedSentence (pk i2 i1))'),A('(#$quotedIsa i3 c3)'),A('(pk i3 i2)'),Q('(#$not (pk i3 i2))'))
step('sent',A('(#$arg1Isa pr #$Thing)',UV),A('(#$arg2Isa pr #$CycLSentence-Assertible)',UV),A('(#$arg1Isa ps #$Thing)',UV),A('(#$arg2Isa ps #$Thing)',UV),A('(pr i1 (ps i1 i2))'),A('(pr i2 (ps i2 ?X))'),A('(pr i3 (#$and (ps i1 i2) (ps i2 i3)))'),A('(pr i1 i2)'),A('(pr i1 5)'),Q('(pr i1 ?S)'),Q('(pr ?X (ps i1 i2))'),Q('(pr ?X (ps ?A ?B))'),Q('(pr ?X ?S)'),Q('(#$and (pr i1 ?S) (#$knownSentence ?S))'),A('(ps i1 i2)'),Q('(#$and (pr i1 ?S) (#$knownSentence ?S))'),Q('(#$and (pr ?X ?S) (#$trueSentence ?S))'))
step('quote',A('(#$arg1Isa pq #$Thing)',UV),A('(#$arg2Isa pq #$Thing)',UV),A('(#$quotedArgument pq 2)',UV),A('(pq i1 i2)'),A('(pq i1 (ps i1 i2))'),A('(pq i2 (#$Quote i3))'),Q('(pq i1 ?X)'),Q('(pq ?X i2)'),Q('(pq i2 ?X)'),Q('(pq i2 (#$Quote ?X))'),Q('(pq ?X ?Y)'),Q('(#$quotedArgument pq ?N)'),Q('(#$and (pq i1 ?X) (#$isa ?X #$Individual))'))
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

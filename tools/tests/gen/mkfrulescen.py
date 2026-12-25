import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='frulescen'
terms=[(n,'ClycFr'+n.capitalize()) for n in 'm mx col a b c d ee ff'.split()]+[('p%d'%k,'clycFrPred%d'%k) for k in range(1,17)]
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



setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa mx #$Microtheory)',UV),A('(#$genlMt mx #$BaseKB)',UV),A('(#$isa col #$Collection)',UV)]+[A('(#$isa %s #$Individual)'%c,UV) for c in 'a b c d ee ff'.split()]
for k in range(1,17): setup+=[A('(#$isa p%d #$BinaryPredicate)'%k,UV),A('(#$arg1Isa p%d #$Thing)'%k,UV),A('(#$arg2Isa p%d #$Thing)'%k,UV)]
step('setup',*setup)
def N2(p,mt='m',d=0): return R('(%s ?X ?Y)'%p,'(?X ?Y)',d,mt)
# forwardNonTriggerLiteral
step('ntl',A('(#$implies (#$and (p1 ?X ?Y) (#$forwardNonTriggerLiteral (p2 ?Y ?Z))) (p3 ?X ?Z))','m',FW),A('(p2 b c)'),A('(p1 a b)'),N2('p3'),A('(p1 d ee)'),A('(p2 ee ff)'),N2('p3'),A('(p1 c ee)'),N2('p3'),N2('p3','m',1))
# equiv, forward and backward
step('equiv',A('(#$equiv (p4 ?X ?Y) (p5 ?Y ?X))','m',FW),A('(p4 a b)'),A('(p5 c d)'),N2('p4'),N2('p5'),A('(#$equiv (p6 ?X ?Y) (p7 ?Y ?X))'),A('(p6 a b)'),A('(p7 c d)'),N2('p6'),N2('p7'),N2('p6','m',1),N2('p7','m',1),U('(p4 a b)'),N2('p5'))
# a function term in the conclusion
step('fn',A('(#$implies (p8 ?X ?N) (p9 ?X (#$PlusFn ?N 1)))','m',FW),A('(p8 a 5)'),N2('p9'),A('(#$implies (p8 ?X ?N) (p10 ?X (#$PlusFn ?N 2)))'),N2('p10','m',1),R('(p10 a 7)',':y',1),R('(p9 a 6)',':y',0),A('(#$implies (#$and (p8 ?X ?N) (#$evaluate ?M (#$TimesFn ?N 3))) (p11 ?X ?M))','m',FW),N2('p11'))
# conclusions about another microtheory, a type, a negation
step('concl',A('(#$implies (p12 ?X ?Y) (#$ist mx (p13 ?X ?Y)))','m',FW),A('(p12 a b)'),N2('p13'),N2('p13','mx'),A('(#$implies (p12 ?X ?Y) (#$isa ?X col))','m',FW),R('(#$isa ?X col)','?X'),A('(#$implies (p12 ?X ?Y) (#$not (p14 ?X ?Y)))','m',FW),R('(#$not (p14 a b))',':y'),A('(p14 a b)'),N2('p14'),U('(p12 a b)'),N2('p13','mx'),R('(#$isa ?X col)','?X'),R('(#$not (p14 a b))',':y'))
# special literals in the antecedent of a forward rule
step('ante',A('(#$implies (#$and (p15 ?X ?Y) (#$different ?X ?Y) (#$unknownSentence (p15 ?Y ?X))) (p16 ?X ?Y))','m',FW),A('(p15 a a)'),A('(p15 a b)'),A('(p15 c d)'),A('(p15 d c)'),N2('p16'),U('(p15 d c)'),N2('p16'),A('(p15 b a)'),N2('p16'))
step('xor',R('(#$xor (p15 a b) (p15 ee ff))',':y'),R('(#$xor (p15 a b) (p15 a a))',':y'),R('(#$equiv (p15 a b) (p15 a a))',':y'),R('(#$equiv (p15 a b) (p15 ee ff))',':y'),R('(#$xor (p15 ?X b) (p15 ?X a))','?X'))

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

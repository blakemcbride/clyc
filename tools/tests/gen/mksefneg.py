import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='sefneg'
terms=[(n,'ClycSn'+n.capitalize()) for n in 'm a b c d'.split()]+[('p%d'%k,'clycSnPred%d'%k) for k in range(1,17)]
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



setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV)]+[A('(#$isa %s #$Individual)'%c,UV) for c in 'a b c d'.split()]
for k in range(1,17): setup+=[A('(#$isa p%d #$BinaryPredicate)'%k,UV),A('(#$arg1Isa p%d #$Thing)'%k,UV),A('(#$arg2Isa p%d #$Thing)'%k,UV)]
step('setup',*setup)
def Y(q,d=0): return R(q,':y',d)
def fam(tag,k,*decl):
    p='p%d'%k
    step(tag,*decl,A('(%s a b)'%p),A('(%s d 1)'%p),Y('(#$not (%s a c))'%p),Y('(#$not (%s a b))'%p),Y('(#$not (%s d 2))'%p),Y('(#$not (%s d 1))'%p),Y('(#$not (%s c b))'%p),Y('(#$not (%s c c))'%p),Y('(#$not (%s a "x"))'%p),Y('(#$not (%s a (#$PlusFn 1 1)))'%p),R('(#$not (%s a ?X))'%p),
         A('(%s a c)'%p),Y('(#$not (%s a c))'%p),Y('(#$not (%s a d))'%p),R('(%s a ?X)'%p),A('(%s d 2)'%p),A('(%s c b)'%p),A('(%s a c)'%p,UV),A('(%s d "x")'%p),R('(%s ?X ?Y)'%p,'(?X ?Y)'))
fam('sfia',1,A('(#$strictlyFunctionalInArgs p1 2)',UV))
fam('sefia',2,A('(#$singleEntryFormatInArgs p2 2)',UV))
fam('a2f',3,A('(#$arg2Format p3 #$SingleEntry)',UV))
fam('sfs',4,A('(#$isa p4 #$StrictlyFunctionalSlot)',UV))
fam('fia',5,A('(#$functionalInArgs p5 2)',UV))
fam('plain',6)
fam('sefia1',7,A('(#$singleEntryFormatInArgs p7 1)',UV))
fam('a1f',8,A('(#$arg1Format p8 #$SingleEntry)',UV))
fam('sfia1',9,A('(#$strictlyFunctionalInArgs p9 1)',UV))
fam('ivl',10,A('(#$arg2Format p10 #$IntervalEntry)',UV))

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

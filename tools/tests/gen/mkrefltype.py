import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='refltype'
terms=[(n,'ClycRt'+n.capitalize()) for n in 'm a b c d col'.split()]+[('p%d'%k,'clycRtPred%d'%k) for k in range(1,17)]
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

step('setup',*setup)
def Y(q,d=0): return R(q,':y',d)
step('s2',A('(#$isa col #$Collection)',UV))
def fam(tag,p,*decl):
    step(tag,*decl,Y('(%s a a)'%p),Y('(%s col col)'%p),Y('(%s 5 5)'%p),Y('(%s "x" "x")'%p),Y('(%s (#$JuvenileFn #$Dog) (#$JuvenileFn #$Dog))'%p),R('(%s a ?X)'%p),R('(%s ?X col)'%p),R('(%s 5 ?X)'%p),Y('(%s a b)'%p),Y('(#$not (%s a a))'%p),Y('(#$not (%s col col))'%p))
fam('plain','p1',A('(#$isa p1 #$ReflexiveBinaryPredicate)',UV))
fam('typed','p2',A('(#$isa p2 #$ReflexiveBinaryPredicate)',UV),A('(#$arg1Isa p2 #$Collection)',UV),A('(#$arg2Isa p2 #$Collection)',UV))
fam('typed1','p3',A('(#$isa p3 #$ReflexiveBinaryPredicate)',UV),A('(#$arg1Isa p3 #$Collection)',UV))
fam('typed2','p4',A('(#$isa p4 #$ReflexiveBinaryPredicate)',UV),A('(#$arg2Isa p4 #$Collection)',UV))
fam('str','p5',A('(#$isa p5 #$ReflexiveBinaryPredicate)',UV),A('(#$arg1Isa p5 #$CharacterString)',UV),A('(#$arg2Isa p5 #$CharacterString)',UV))
step('kb',Y('(#$equalStrings-CaseInsensitive #$Dog #$Dog)'),Y('(#$equalStrings-CaseInsensitive "a" "a")'),Y('(#$equalStrings-CaseInsensitive 5 5)'),Y('(#$substring-CaseInsensitive #$Dog #$Dog)'),Y('(#$substring-CaseInsensitive "a" "a")'),Y('(#$genls #$PlanetMars #$PlanetMars)'),Y('(#$genlPreds #$Dog #$Dog)'),Y('(#$temporallyIntersects #$Dog #$Dog)'),Y('(#$temporallyIntersects 5 5)'),Y('(#$subsetOf #$Dog #$Dog)'),Y('(#$quantitySubsumes #$Dog #$Dog)'),Y('(#$quantitySubsumes 5 5)'))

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

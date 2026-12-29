import re,sys
# distfam: meta-assertions whose sentence argument comes to more than one
# assertion (a conjunction, a rule with two conclusions), for an ordinary
# meta predicate and for a #$DistributingMetaKnowledgePredicate; a sentence
# that is not asserted; the (#$ist MT S) spelling; taking the meta-assertion
# and the assertion it is about away.
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='distfam'
terms=[('m','ClycDfMt'),('mp','clycDfMeta'),('dp','clycDfDist'),('s','clycDfS'),('u','clycDfU'),('v','clycDfV'),('a','ClycDfA'),('b','ClycDfB')]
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
def Q(s,mt='m',props=''): return '(length (new-cyc-query %s %s%s))'%(S(s),emit(mt),' (quote %s)'%props if props else '')
def F(fn,*args): return '(%s %s)'%(fn,' '.join(emit(a) for a in args))
def FL(fn,*args): return '(length (%s %s))'%(fn,' '.join(emit(a) for a in args))
steps=[]
def step(tag,*forms): steps.append('(pr (list :%s %s))'%(tag,' '.join(forms)))
UV='#$UniversalVocabularyMt'; BK='#$BaseKB'; PSC='#$EverythingPSC'; MT='#$Microtheory'
D1='(:max-transformation-depth 1)'


R1='(#$implies (s ?X) (u ?X))'
R2='(#$implies (v ?X) (#$and (s ?X) (u ?X)))'
def cnt(p,st): return Q('(%s ?A "%s")'%(p,st))
step('setup',A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),*[A('(#$isa %s #$UnaryPredicate)'%x,UV) for x in 's u v'.split()],*[A('(#$arg1Isa %s #$Thing)'%x,UV) for x in 's u v'.split()],
     *[x for p in ('mp','dp') for x in (A('(#$isa %s #$BinaryPredicate)'%p,UV),A('(#$arg1QuotedIsa %s #$CycLAssertion)'%p,UV),A('(#$arg2Isa %s #$CharacterString)'%p,UV))],A('(#$isa dp #$DistributingMetaKnowledgePredicate)',UV),
     A('(#$isa a #$Individual)',UV),A('(#$isa b #$Individual)',UV),A('(s a)'),A('(u a)'),A(R1),A(R2))
for p in ('mp','dp'):
    step('one-'+p,A('(%s (s a) "one")'%p),cnt(p,'one'),A('(%s %s "rule")'%(p,R1)),cnt(p,'rule'))
    step('conj-'+p,A('(%s (#$and (s a) (u a)) "two")'%p),cnt(p,'two'),A('(%s %s "three")'%(p,R2)),cnt(p,'three'))
    step('absent-'+p,A('(%s (s b) "four")'%p),cnt(p,'four'),A('(%s (#$and (s a) (s b)) "five")'%p),cnt(p,'five'),A('(%s (#$ist m (u a)) "six")'%p),cnt(p,'six'),A('(%s (#$and (#$ist m (u a)) (s a)) "seven")'%p),cnt(p,'seven'))
    step('away-'+p,U('(%s (#$and (s a) (u a)) "two")'%p),cnt(p,'two'),U('(%s (s a) "one")'%p),cnt(p,'one'),Q('(%s ?A ?S)'%p))
step('base-away',U('(u a)'),Q('(mp ?A ?S)'),Q('(dp ?A ?S)'),U(R2),Q('(mp ?A ?S)'),Q('(dp ?A ?S)'),A('(u a)'),Q('(mp ?A ?S)'),Q('(dp ?A ?S)'))
step('kill',*['(cyc-kill *%s*)'%v_ for v_,_ in terms])
creates=['(csetq *%s* (cyc-create-new-ephemeral "%s"))'%t for t in terms]
body=creates+steps
open(T+name+'-steps.txt','w').write('\n'.join(body)+'\n')
hdr=['(in-package :clyc)',';; The same steps as %s-server.subl, both made from %s-steps.txt. Compare the (:TAG ...) lines.'%(name,name),
'(setf *inference-debug?* nil *print-circle* nil *print-pretty* nil)',
"(defmacro pr (form) `(handler-case (print ,form) (error (e) (print (list :error ',(second form) (remove #\\Newline (princ-to-string e)))))))",
' '.join('(defvar *%s* nil)'%v for v,_ in terms)+' (defun clyc-tstr (x) (format nil "~S" (if (nart-p x) (nart-el-formula x) x))) (defun names (l) (sort (mapcar (function clyc-tstr) l) (function string<)))']
open(T+name+'-clyc.lisp','w').write('\n'.join(hdr+body)+'\n')
open(T+name+'-server.subl','w').write('(define clyc-tstr (x) (ret (format nil "~S" x)))\n(define names (l) (ret (sort (mapcar (function clyc-tstr) l) (function string<))))\n'+'\n'.join(l.replace('(pr ','(print ',1) if l.startswith('(pr ') else l for l in body)+'\n(halt-cyc-image)\n')

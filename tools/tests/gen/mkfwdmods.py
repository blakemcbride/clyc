import re,sys
# fwdmods: what sets a forward rule off besides a fact of its own predicate:
# a fact of a more specific predicate, of an inverse, a negated fact of a more
# general one, #$negationPreds and #$negationInverse, an asymmetric predicate,
# #$isa and #$genls through the hierarchy, negated #$isa, #$genls and
# #$genlMt, and a variable in the predicate place (the forward modules of
# docs/hl-module-status.md that lack functions in LarKC).
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='fwdmods'
terms=[('m','ClycFmMt'),('m2','ClycFmMtTwo'),('p','clycFmP'),('q','clycFmQ'),('qi','clycFmQi'),('np','clycFmNp'),('ni','clycFmNi'),('asy','clycFmAsy'),('k','ClycFmK'),('c','ClycFmC'),('d','ClycFmD'),('c2','ClycFmCtwo')]+[('s%d'%i,'clycFmS%d'%i) for i in range(1,15)]+[('a','ClycFmA'),('b','ClycFmB'),('e1','ClycFmE'),('g','ClycFmG')]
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


FW='(:direction :forward)'
def ALL(): return ' '.join(Q('(s%d ?X)'%i) for i in range(1,15))
def QA(s,mt='m',props=''): return '(names (new-cyc-query %s %s%s))'%(S(s),emit(mt),' (quote %s)'%props if props else '')
bins='p q qi np ni asy'.split(); uns=['s%d'%i for i in range(1,15)]
step('setup',A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa m2 #$Microtheory)',UV),*[A('(#$isa %s #$UnaryPredicate)'%x,UV) for x in uns],*[A('(#$arg1Isa %s #$Thing)'%x,UV) for x in uns],
     *[A('(#$isa %s #$BinaryPredicate)'%x,UV) for x in bins],*[A('(#$arg%dIsa %s #$Thing)'%(n,x),UV) for x in bins for n in (1,2)],A('(#$isa k #$Collection)',UV),
     *[A('(#$isa %s #$Collection)'%x,UV) for x in 'c d c2'.split()],A('(#$genls c d)',UV),*[A('(#$isa %s #$Individual)'%x,UV) for x in 'a b e1 g'.split()],
     A('(#$genlPreds p q)',UV),A('(#$genlInverse qi q)',UV),A('(#$negationPreds np q)',UV),A('(#$negationInverse ni q)',UV),A('(#$isa asy #$AsymmetricBinaryPredicate)',UV))
step('rules',A('(#$implies (q ?X ?Y) (s1 ?X))','m',FW),A('(#$implies (#$not (q ?X ?Y)) (s2 ?X))','m',FW),A('(#$implies (#$not (p ?X ?Y)) (s3 ?X))','m',FW),
     A('(#$implies (#$not (asy ?X ?Y)) (s4 ?X))','m',FW),A('(#$implies (#$isa ?X d) (s5 ?X))','m',FW),A('(#$implies (#$genls ?X d) (s6 ?X))','m',FW),
     A('(#$implies (#$and (#$isa ?X #$Individual) (#$not (#$isa ?X d))) (s7 ?X))','m',FW),A('(#$implies (#$not (#$genls ?X d)) (s8 ?X))','m',FW),
     A('(#$implies (#$and (#$isa ?P k) (?P ?X ?Y)) (s9 ?X))','m',FW),A('(#$implies (#$not (#$genlMt ?X m)) (s10 ?X))','m',FW),
     A('(#$implies (#$not (qi ?X ?Y)) (s11 ?X))','m',FW),A('(#$implies (#$genlPreds ?X q) (s12 ?X))','m',FW),A('(#$implies (#$not (#$genlPreds ?X q)) (s13 ?X))','m',FW),
     A('(#$implies (#$genlInverse ?X q) (s14 ?X))','m',FW),ALL())
step('spec-fact',A('(p a b)'),QA('(s1 ?X)'),QA('(s2 ?X)'))
step('inverse-fact',A('(qi e1 g)'),QA('(s1 ?X)'))
step('negation-preds',A('(np b g)'),QA('(s2 ?X)'),QA('(s3 ?X)'))
step('negation-inverse',A('(ni a e1)'),QA('(s2 ?X)'),QA('(s3 ?X)'),QA('(s11 ?X)'))
step('negated-genl',A('(#$not (q g a))'),QA('(s2 ?X)'),QA('(s3 ?X)'),QA('(s11 ?X)'))
step('asymmetric',A('(asy a b)'),QA('(s4 ?X)'))
step('isa-genls',A('(#$isa a c)'),A('(#$genls c2 c)',UV),QA('(s5 ?X)'),QA('(s6 ?X)'))
step('negated-isa',A('(#$not (#$isa b d))'),A('(#$not (#$genls c2 #$Individual))',UV),QA('(s7 ?X)'),QA('(s8 ?X)'))
step('pred-var',A('(#$isa p k)',UV),A('(p g e1)'),QA('(s9 ?X)'),A('(#$isa qi k)',UV),QA('(s9 ?X)'))
step('negated-genlmt',A('(#$not (#$genlMt m2 m))',UV),QA('(s10 ?X)'))
step('pred-links',QA('(s12 ?X)'),QA('(s13 ?X)'),QA('(s14 ?X)'),A('(#$not (#$genlPreds asy q))',UV),QA('(s13 ?X)'))
step('retract',U('(p a b)'),U('(qi e1 g)'),U('(np b g)'),U('(ni a e1)'),U('(asy a b)'),ALL())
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

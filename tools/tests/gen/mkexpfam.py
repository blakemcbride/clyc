import re,sys
# expfam: macro predicates. A predicate with an #$expansion is rewritten by
# the canonicalizer when asserted, asked and used in rules.
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='expfam'
terms=[('m','ClycExMt'),('p','clycExMacro'),('p2','clycExMacroRev'),('p3','clycExMacroUnary'),('q','clycExQ'),('r','clycExR'),('s','clycExS'),('t','clycExT'),('a','ClycExA'),('b','ClycExB'),('c','ClycExC'),('d','ClycExD')]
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
TD='(:max-transformation-depth 2)'
def QT(s,mt='m'): return Q(s,mt,TD)
def FG(s,mt='m'): return '(fif (find-gaf %s %s) T NIL)'%(S(s),emit(mt))
step('setup',A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),
     *[A('(#$isa %s #$BinaryPredicate)'%x,UV) for x in 'p p2 q t'.split()],*[A('(#$isa %s #$UnaryPredicate)'%x,UV) for x in 'p3 r s'.split()],
     *[A('(#$arg%dIsa %s #$Thing)'%(n,x),UV) for x in 'p p2 q t'.split() for n in (1,2)],*[A('(#$arg1Isa %s #$Thing)'%x,UV) for x in 'p3 r s'.split()],
     *[A('(#$isa %s #$Individual)'%x,UV) for x in 'a b c d'.split()])
# before any expansion the predicate is ordinary
step('plain',A('(p a b)'),Q('(p a b)'),FG('(p a b)'),U('(p a b)'),Q('(p ?X ?Y)'))
# an expansion to a conjunction
step('declare',A('(#$isa p #$ELRelation-OneWay)',UV),A('(#$expansion p (#$and (q :ARG1 :ARG2) (r :ARG2)))',UV),Q('(#$expansion p ?E)',UV),Q('(#$isa p #$ELRelation)',UV))
step('assert',A('(p a b)'),FG('(p a b)'),FG('(q a b)'),FG('(r b)'),Q('(q a b)'),Q('(r b)'),Q('(p a b)'),Q('(p ?X ?Y)'),Q('(p a ?Y)'),Q('(p ?X b)'),Q('(p b a)'))
step('ask',A('(q c b)'),Q('(p c b)'),Q('(p ?X b)'),A('(q c d)'),Q('(p c d)'),A('(r d)'),Q('(p c d)'),Q('(p c ?Y)'),Q('(p ?X ?Y)'),Q('(#$not (p d c))'),Q('(#$and (p ?X ?Y) (q ?X d))'))
step('unassert',U('(p a b)'),FG('(q a b)'),FG('(r b)'),Q('(p a b)'),U('(q a b)'),Q('(p a b)'),Q('(p ?X ?Y)'))
# in rules
step('rule-ante',A('(#$implies (p ?X ?Y) (s ?X))'),QT('(s ?X)'),QT('(s c)'),QT('(s a)'),A('(#$implies (p ?X ?Y) (t ?Y ?X))','m',FW),Q('(t ?A ?B)'),A('(q a d)'),Q('(t ?A ?B)'))
step('rule-cons',A('(#$implies (t ?X ?Y) (p ?X ?Y))','m',FW),Q('(q ?A ?B)'),Q('(r ?A)'),Q('(p ?X ?Y)'),FG('(q d a)'),FG('(r a)'),FG('(r c)'))
# negated and nested
step('negated',A('(#$not (p b a))'),Q('(#$not (p b a))'),Q('(#$not (q b a))'),Q('(#$not (r a))'),A('(#$not (p b b))'),Q('(#$not (q b b))'))
# a negated macro literal is a disjunction of negations: asked when one of them is stated
step('neg-direct',A('(#$not (q c a))'),Q('(#$not (q c a))'),Q('(#$not (p c a))'),Q('(#$or (#$not (q c a)) (#$not (r a)))'),Q('(#$not (#$and (q c a) (r a)))'),Q('(#$not (p ?X a))'),Q('(#$and (r ?Y) (#$not (p c ?Y)))'),Q('(#$and (#$isa ?X #$Individual) (#$not (p ?X a)))'))
# a unary macro and a reversing one
step('others',A('(#$isa p3 #$ELRelation-OneWay)',UV),A('(#$expansion p3 (q :ARG1 :ARG1))',UV),A('(p3 b)'),FG('(q b b)'),Q('(p3 ?X)'),Q('(p3 b)'),
     A('(#$isa p2 #$ELRelation-Reversible)',UV),A('(#$expansion p2 (q :ARG2 :ARG1))',UV),A('(p2 d b)'),FG('(q b d)'),FG('(p2 d b)'),Q('(p2 ?X ?Y)'),Q('(p2 d b)'),Q('(p2 b c)'))
# the expansion taken away
step('off',U('(#$expansion p (#$and (q :ARG1 :ARG2) (r :ARG2)))',UV),Q('(p ?X ?Y)'),A('(p d d)'),FG('(p d d)'),FG('(q d d)'),Q('(p ?X ?Y)'),QT('(s ?X)'))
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

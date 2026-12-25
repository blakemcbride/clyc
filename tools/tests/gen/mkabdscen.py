import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='abdscen'
terms=[(n,'ClycAb'+n.capitalize()) for n in 'm thing animal plant secret a b c d1 f1'.split()]+[(n,'clycAb'+n.capitalize()) for n in 'p r q w z u nap fed grows s eats hid na2 age'.split()]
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


def AB(q,p='',mt='m',d=1): return '(abq (multiple-value-list (new-cyc-query %s %s (quote (:max-transformation-depth %d :abduction-allowed? t %s)))))'%(S(q),emit(mt),d,p)
setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV)]
setup+=[A('(#$isa %s #$Collection)'%c,UV) for c in 'thing animal plant secret'.split()]+[A('(#$genls thing #$Individual)',UV),A('(#$genls animal thing)',UV),A('(#$genls plant thing)',UV),A('(#$genls secret thing)',UV),A('(#$disjointWith animal plant)',UV),A('(#$isa secret #$NonAbducibleCollection)',UV)]
def up(p,a='thing'): return [A('(#$isa %s #$UnaryPredicate)'%p,UV),A('(#$arg1Isa %s %s)'%(p,a),UV)]
def bp(p,a,b): return [A('(#$isa %s #$BinaryPredicate)'%p,UV),A('(#$arg1Isa %s %s)'%(p,a),UV),A('(#$arg2Isa %s %s)'%(p,b),UV)]
for u_ in 'p r q w z u nap fed'.split(): setup+=up(u_)
setup+=up('grows','plant')+bp('s','thing','animal')+bp('eats','animal','plant')+bp('hid','thing','secret')+bp('na2','thing','thing')+bp('age','thing','#$Integer')
setup+=[A('(#$isa nap #$NonAbduciblePredicate)',UV),A('(#$notAbducibleForArg na2 2)',UV)]
step('setup',*setup)
facts=[A('(#$isa %s thing)'%x) for x in 'a b c'.split()]+[A('(#$isa d1 animal)'),A('(#$isa f1 plant)'),A('(p a)'),A('(p c)'),A('(#$not (r c))'),A('(s a d1)'),A('(u b)')]
step('facts',*facts)
RS=['(#$implies (#$and (p ?X) (r ?X)) (q ?X))','(#$implies (#$and (s ?X ?Y) (eats ?Y ?F)) (w ?X))','(#$implies (#$and (p ?X) (u ?X)) (z ?X))','(#$implies (#$and (eats ?A ?F) (grows ?F)) (fed ?A))']
step('rules',*[A(r) for r in RS])
QS=['(q a)','(q ?X)','(r a)','(r ?X)','(r c)','(#$not (r a))','(#$not (r c))','(#$not (p a))','(s a ?Y)','(s ?X d1)','(s ?X ?Y)','(q b)','(q c)','(#$and (p ?X) (r ?X))','(w a)','(w ?X)','(z a)','(z ?X)',
'(nap a)','(nap ?X)','(na2 a ?Y)','(na2 ?X a)','(na2 a b)','(hid a ?S)','(hid ?X ?S)','(eats d1 ?F)','(eats ?A f1)','(eats f1 ?X)','(eats d1 d1)','(fed d1)','(fed ?A)','(grows f1)','(grows d1)','(age a ?N)','(age a 5)',
'(#$isa a animal)','(#$isa d1 plant)','(#$isa ?X animal)','(#$isa a ?C)','(#$genls animal plant)','(#$and (s a ?Y) (eats ?Y ?F))','(#$and (r a) (#$not (r a)))','(#$or (r a) (u a))','(#$different a b)','(#$equals a b)','(#$greaterThan 1 2)','(#$thereExists ?Y (s b ?Y))']
def ask(tag,mt='m'):
    for d in (0,1):
        fs=[AB(q,'',mt,d) for q in QS]
        for k in range(0,len(fs),6): step('%s%d%d'%(tag,d,k//6),*fs[k:k+6])
    step(tag+'n',*[Q(q,mt,D1) for q in QS[:12]])
    step(tag+'s',*['(sort (mapcar (function prin1-to-string) (mapcar (function abs1) (mapcar (function second) (new-cyc-query %s %s (quote (:max-transformation-depth 1 :abduction-allowed? t :return :bindings-and-supports)))))) (function string<))'%(S(q),emit(mt)) for q in ['(q a)','(q b)','(r a)','(w a)','(z a)','(fed d1)']])
ask('t')
step('c1',A('(r a)'),A('(#$nonAbducibleRule ?R)') if False else A('(u a)'),U('(p c)'),A('(#$isa b animal)'))
ask('u')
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

# helpers on each side: an abduced term is shown as (:ABD type)
p=T+name+'-clyc.lisp'; t=open(p).read().split('\n'); t.insert(4,"(defun abn (v) (if (consp v) (if (eq (car v) #$AbducedTermFn) (list :abd (third v)) (if (and (consp v) (member (car v) '(:abduction))) (list :abduction (abn (second v))) (if (listp (cdr (last v))) (mapcar #'abn v) v))) (if (assertion-p v) :as v)))\n(defun abb (b) (cons (car b) (abn (cdr b))))\n(defun abs1 (bs) (mapcar #'abn bs))\n(defun abq (r) (list (length (first r)) (sort (mapcar #'prin1-to-string (mapcar (lambda (bs) (mapcar #'abb bs)) (first r))) #'string<) (second r)))"); open(p,'w').write('\n'.join(t))
p=T+name+'-server.subl'; t=open(p).read(); open(p,'w').write("(define abn (v) (ret (fif (consp v) (fif (eq (car v) #$AbducedTermFn) (list :abd (third v)) (fif (eq (car v) :abduction) (list :abduction (abn (second v))) (mapcar #'abn v))) (fif (assertion-p v) :as v))))\n(define abb (b) (ret (cons (car b) (abn (cdr b)))))\n(define abs1 (bs) (ret (mapcar #'abn bs)))\n(define abbs (bs) (ret (mapcar #'abb bs)))\n(define abq (r) (ret (list (length (first r)) (sort (mapcar #'prin1-to-string (mapcar #'abbs (first r))) #'string<) (second r))))\n"+t)

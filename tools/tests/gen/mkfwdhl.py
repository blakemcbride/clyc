import re,sys
# fwdhl: forward rules that are triggered through the hierarchy: a new fact
# of a spec predicate, of an inverse, of a negation predicate, of an
# asymmetric predicate, a new #$genls or #$genlMt link, a rule with a variable
# for its predicate. Each has a forward module on the server; in LarKC their
# functions have no bodies.
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='fwdhl'
terms=[('m','ClycFhMt'),('m2','ClycFhMtTwo'),('c0','ClycFhColZero'),('c1','ClycFhColOne'),('k','ClycFhK'),('k2','ClycFhKtwo'),
       ('p0','clycFhPzero'),('p1','clycFhPone'),('pv','clycFhPinv'),('pn','clycFhPneg'),('pa','clycFhPasym'),
       ('q','clycFhQ'),('r','clycFhR'),('s1','clycFhS'),('t1','clycFhT'),('u','clycFhU'),('w','clycFhW'),('ty','ClycFhPredType'),
       ('a','ClycFhA'),('b','ClycFhB'),('d','ClycFhD')]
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


def QA(s,mt='m',props=''): return '(names (new-cyc-query %s %s%s))'%(S(s),emit(mt),' (quote %s)'%props if props else '')
FW='(:direction :forward)'
def FG(s,mt='m'): return '(fif (find-gaf %s %s) T NIL)'%(S(s),emit(mt))
bins='p0 p1 pv pn pa q r u'.split()
step('setup',A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa m2 #$Microtheory)',UV),A('(#$genlMt m2 #$BaseKB)',UV),
     *[A('(#$isa %s #$Collection)'%x,UV) for x in 'c0 c1 k k2'.split()],A('(#$genls c0 c1)',UV),A('(#$isa ty #$Collection)',UV),A('(#$genls ty #$BinaryPredicate)',UV),
     *[A('(#$isa %s #$BinaryPredicate)'%x,UV) for x in bins],*[A('(#$arg%dIsa %s #$Thing)'%(n,x),UV) for x in bins for n in (1,2)],
     *[A('(#$isa %s #$UnaryPredicate)'%x,UV) for x in 's1 t1 w'.split()],*[A('(#$arg1Isa %s #$Thing)'%x,UV) for x in 's1 t1 w'.split()],
     *[A('(#$isa %s #$Individual)'%x,UV) for x in 'a b d'.split()],A('(#$genlPreds p0 p1)',UV),A('(#$genlInverse pv p1)',UV),A('(#$negationPreds pn p1)',UV),A('(#$isa pa #$AsymmetricBinaryPredicate)',UV),A('(#$isa p0 ty)',UV))
step('genlpreds',A('(#$implies (p1 ?X ?Y) (q ?X ?Y))','m',FW),A('(p0 a b)'),FG('(q a b)'),Q('(q ?X ?Y)'),U('(p0 a b)'),FG('(q a b)'))
step('genlinverse',A('(pv a d)'),FG('(q d a)'),Q('(q ?X ?Y)'),U('(pv a d)'),Q('(q ?X ?Y)'))
step('negationpreds',A('(#$implies (#$not (p1 ?X ?Y)) (r ?X ?Y))','m',FW),A('(pn a b)'),FG('(r a b)'),Q('(r ?X ?Y)'),A('(#$not (p1 b d))'),FG('(r b d)'),A('(#$not (p0 d d))'),FG('(r d d)'),Q('(r ?X ?Y)'))
step('asymmetric',A('(#$implies (#$not (pa ?X ?Y)) (u ?X ?Y))','m',FW),A('(pa a b)'),FG('(u b a)'),Q('(u ?X ?Y)'),U('(pa a b)'),Q('(u ?X ?Y)'))
step('genls',A('(#$implies (#$genls ?C c1) (t1 ?C))','m',FW),Q('(t1 ?C)'),A('(#$genls k c0)',UV),FG('(t1 k)'),Q('(t1 ?C)'),A('(#$genls k2 c1)',UV),Q('(t1 ?C)'),U('(#$genls k c0)',UV),Q('(t1 ?C)'))
step('isa-up',A('(#$implies (#$isa ?X c1) (s1 ?X))','m',FW),A('(#$isa a c0)'),FG('(s1 a)'),A('(#$isa b k2)'),FG('(s1 b)'),Q('(s1 ?X)'),U('(#$isa a c0)'),Q('(s1 ?X)'))
step('genlmt',A('(#$implies (#$genlMt ?M m) (w ?M))',UV,FW),A('(#$genlMt m2 m)',UV),FG('(w m2)',UV),Q('(w ?M)',UV),U('(#$genlMt m2 m)',UV),Q('(w ?M)',UV))
step('unbound',A('(#$implies (#$and (#$isa ?P ty) (?P ?X ?Y)) (u ?Y ?X))','m',FW),A('(p0 b d)'),FG('(u d b)'),Q('(u ?X ?Y)'),A('(#$isa pv ty)',UV),A('(pv d d)'),Q('(u ?X ?Y)'))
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

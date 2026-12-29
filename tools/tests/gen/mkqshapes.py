import re,sys
# qshapes: questions of unusual shapes on new terms: #$forAll, nested
# quantifiers, #$implies as a question, #$equiv, #$xor, an #$or with a
# negation, counting quantifiers, a variable in the predicate place, a free
# variable under a negation, #$thereExists hiding a variable.
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='qshapes'
terms=[('m','ClycQsMt'),('c','ClycQsC'),('c2','ClycQsCtwo'),('p','clycQsP'),('q','clycQsQ'),('s','clycQsS'),('u','clycQsU'),('a','ClycQsA'),('b','ClycQsB'),('d','ClycQsD'),('g','ClycQsG')]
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
D1='(:max-transformation-depth 1 :max-time 20)'
step('setup',A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa c #$Collection)',UV),A('(#$isa c2 #$Collection)',UV),A('(#$genls c2 c)',UV),
     *[x for p in ('p','q') for x in (A('(#$isa %s #$BinaryPredicate)'%p,UV),A('(#$arg1Isa %s #$Thing)'%p,UV),A('(#$arg2Isa %s #$Thing)'%p,UV))],
     *[x for p in ('s','u') for x in (A('(#$isa %s #$UnaryPredicate)'%p,UV),A('(#$arg1Isa %s #$Thing)'%p,UV))],
     *[A('(#$isa %s c)'%x,UV) for x in 'a b d'.split()],A('(#$isa g c2)',UV),
     A('(p a b)'),A('(p a d)'),A('(p b d)'),A('(q b a)'),A('(q d a)'),A('(s a)'),A('(s b)'),A('(u a)'),A('(#$not (u b))'),A('(#$not (s d))'),A('(#$implies (s ?X) (q ?X ?X))'))
qs=['(#$thereExists ?Y (p ?X ?Y))','(#$thereExists ?X (#$thereExists ?Y (p ?X ?Y)))','(#$thereExists ?Y (#$and (p ?X ?Y) (q ?Y ?X)))','(#$forAll ?X (#$implies (s ?X) (#$isa ?X c)))','(#$forAll ?X (#$implies (#$isa ?X c2) (#$isa ?X c)))','(#$forAll ?X (#$implies (#$isa ?X c) (#$isa ?X c2)))',
    '(#$implies (s a) (u a))','(#$implies (s ?X) (u ?X))','(#$implies (u b) (s b))','(#$implies (#$isa ?X c2) (#$isa ?X c))','(#$equiv (s a) (u a))','(#$equiv (s b) (u b))','(#$xor (s a) (u b))','(#$xor (s a) (u a))',
    '(#$or (s ?X) (#$not (u ?X)))','(#$or (u ?X) (#$not (s ?X)))','(#$and (s ?X) (#$not (u ?X)))','(#$not (s ?X))','(#$not (#$and (s ?X) (u ?X)))','(#$not (#$or (s ?X) (u ?X)))','(#$and (#$isa ?X c) (#$not (s ?X)))','(#$and (#$isa ?X c) (#$unknownSentence (s ?X)))',
    '(#$thereExistExactly 2 ?Y (p a ?Y))','(#$thereExistExactly 1 ?Y (p a ?Y))','(#$thereExistAtLeast 2 ?Y (p ?X ?Y))','(#$thereExistAtMost 1 ?Y (p ?X ?Y))','(#$and (#$isa ?X c) (#$thereExistAtMost 0 ?Y (p ?X ?Y)))','(#$and (#$isa ?X c) (#$thereExistExactly 1 ?Y (p ?X ?Y)))',
    '(?P a b)','(?P a ?Y)','(#$and (#$isa ?P #$BinaryPredicate) (?P b ?Y))','(?P a)','(#$and (?P a) (?P b))','(#$and (p ?X ?Y) (p ?Y ?Z))','(#$and (p ?X ?Y) (#$not (q ?Y ?X)))','(#$and (p ?X ?Y) (#$unknownSentence (q ?Y ?X)))',
    '(#$thereExists ?Y (#$not (p a ?Y)))','(#$not (#$thereExists ?Y (p ?X ?Y)))','(#$and (#$isa ?X c) (#$not (#$thereExists ?Y (p ?X ?Y))))','(#$and (#$isa ?X c) (#$unknownSentence (#$thereExists ?Y (p ?X ?Y))))','(#$and (#$isa ?X c) (#$forAll ?Y (#$implies (p ?X ?Y) (#$isa ?Y c))))',
    '(#$and (q ?X ?X) (s ?X))','(#$and (s ?X) (#$equals ?X a))','(#$and (s ?X) (#$different ?X a))','(#$and (s ?X) (s ?Y) (#$different ?X ?Y))','(#$and (#$elementOf ?X (#$TheSet a b g)) (s ?X))','(#$and (#$elementOf ?X (#$TheSet a b g)) (#$not (s ?X)))','(#$and (#$elementOf ?X (#$TheSet a b d)) (#$not (s ?X)))']
for i in range(0,len(qs),8):
    step('q%d'%(i//8),*[QA(x,'m',D1) for x in qs[i:i+8]])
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

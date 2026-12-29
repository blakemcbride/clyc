import re,sys
# isaneg: rules that prove a negated #$isa or #$genls literal: a rule that
# concludes the negation, and a rule with the literal in its antecedent read
# backwards.
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='isaneg'
terms=[('m','ClycInMt'),('p','clycInP'),('p2','clycInPtwo'),('c1','ClycInColOne'),('c2','ClycInColTwo'),('c3','ClycInColThree'),('a','ClycInA'),('b','ClycInB'),('d','ClycInD')]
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


def P(extra): return '(:max-transformation-depth 1 :max-time 20%s)'%extra
TD=P(''); HL=P(' :allow-hl-predicate-transformation? t')
def Q3(s): return ' '.join([Q(s),Q(s,'m',TD),Q(s,'m',HL)])
step('setup',A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),*[A('(#$isa %s #$UnaryPredicate)'%x,UV) for x in 'p p2'.split()],*[A('(#$arg1Isa %s #$Thing)'%x,UV) for x in 'p p2'.split()],
     *[A('(#$isa %s #$Collection)'%x,UV) for x in 'c1 c2 c3'.split()],A('(#$genls c3 c1)',UV),*[A('(#$isa %s #$Individual)'%x,UV) for x in 'a b d'.split()],A('(p a)'),A('(#$not (p2 b))'),A('(#$isa d c1)'))
step('concl',A('(#$implies (p ?X) (#$not (#$isa ?X c1)))'),Q3('(#$not (#$isa a c1))'),Q3('(#$not (#$isa a c3))'),Q3('(#$not (#$isa b c1))'),Q3('(#$not (#$isa ?X c1))'),A('(#$isa a c1)'),A('(#$isa a c3)'))
step('contra',A('(#$implies (#$isa ?X c2) (p2 ?X))'),Q3('(#$not (#$isa b c2))'),Q3('(#$not (#$isa a c2))'),Q3('(#$not (#$isa ?X c2))'),A('(#$isa b c2)'))
step('genls',A('(#$implies (p ?X) (#$not (#$genls c2 c1)))'),Q3('(#$not (#$genls c2 c1))'),Q3('(#$not (#$genls c2 c3))'),A('(#$genls c2 c1)',UV))
step('marked',A('(#$collectionBackchainEncouraged c1)',UV),Q('(#$not (#$isa a c1))','m',TD),Q('(#$not (#$isa a c3))','m',TD),A('(#$collectionBackchainEncouraged c2)',UV),Q('(#$not (#$isa b c2))','m',TD))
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

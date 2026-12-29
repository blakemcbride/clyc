import re,sys
# cardfam: counting predicates on new terms: #$extentCardinality of a
# collection with asserted and inherited instances, of a predicate, of a set;
# #$cardinality of sets; as facts come and go, in two microtheories, open and
# closed, with a wrong number and negated.
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='cardfam'
terms=[('m','ClycCdMt'),('m2','ClycCdMtTwo'),('c','ClycCdC'),('c2','ClycCdCtwo'),('c3','ClycCdCthree'),('p','clycCdP'),('a','ClycCdA'),('b','ClycCdB'),('d','ClycCdD'),('g','ClycCdG')]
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
step('setup',A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa m2 #$Microtheory)',UV),A('(#$genlMt m2 m)',UV),*[A('(#$isa %s #$Collection)'%x,UV) for x in ('c','c2','c3')],A('(#$genls c2 c)',UV),
     A('(#$isa p #$BinaryPredicate)',UV),A('(#$arg1Isa p #$Thing)',UV),A('(#$arg2Isa p #$Thing)',UV),*[A('(#$isa %s #$Individual)'%x,UV) for x in 'a b d g'.split()],
     A('(#$isa a c)',UV),A('(#$isa b c2)',UV),A('(#$isa d c)','m'),A('(#$isa g c2)','m2'),A('(p a b)'),A('(p a d)'),A('(p b d)','m2'))
def block(tag):
    step(tag,*[QA('(#$extentCardinality %s ?N)'%x,mt) for x in ('c','c2','c3') for mt in ('#$BaseKB','m','m2')],Q('(#$extentCardinality c 2)'),Q('(#$extentCardinality c 3)'),Q('(#$extentCardinality c 99)'),Q('(#$not (#$extentCardinality c 99))'),Q('(#$not (#$extentCardinality c 3))'),
         QA('(#$extentCardinality ?C 1)'),QA('(#$extentCardinality p ?N)'),QA('(#$extentCardinality p ?N)','m2'),
         QA('(#$extentCardinality (#$TheSet a b) ?N)'),QA('(#$extentCardinality (#$TheSetOf ?X (#$isa ?X c)) ?N)'),QA('(#$extentCardinality (#$TheSetOf ?X (p a ?X)) ?N)'),
         QA('(#$cardinality (#$TheSet a b d) ?N)'),QA('(#$cardinality (#$TheSet) ?N)'),QA('(#$cardinality c ?N)'),QA('(#$cardinality (#$TheSetOf ?X (#$isa ?X c)) ?N)'),Q('(#$cardinality (#$TheSet a b) 2)'),Q('(#$cardinality (#$TheSet a a) 2)'),Q('(#$not (#$cardinality (#$TheSet a b) 3))'),
         QA('(#$and (#$extentCardinality c ?N) (#$greaterThan ?N 2))'),QA('(#$and (#$isa ?C #$Collection) (#$genls ?C c) (#$extentCardinality ?C ?N))'))
block('first')
step('change',A('(#$isa g c)','m'),U('(#$isa a c)',UV),A('(p g g)'),A('(#$isa a c3)',UV))
block('second')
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

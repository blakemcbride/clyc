import re,sys
# consfam: #$consistent on new terms: sentences that are true, false,
# unknown, false by a rule, false by disjointness, by an argument type, by a
# functional predicate; compound, negated, quantified and open sentences;
# and #$consistent negated.
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='consfam'
terms=[('m','ClycCoMt'),('c','ClycCoC'),('c2','ClycCoCtwo'),('s','clycCoS'),('u','clycCoU'),('v','clycCoV'),('p','clycCoP'),('fp','clycCoFp'),('a','ClycCoA'),('b','ClycCoB'),('d','ClycCoD')]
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
D1='(:max-transformation-depth 1)'
step('setup',A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa c #$Collection)',UV),A('(#$isa c2 #$Collection)',UV),A('(#$disjointWith c c2)',UV),
     *[x for p in 's u v'.split() for x in (A('(#$isa %s #$UnaryPredicate)'%p,UV),A('(#$arg1Isa %s #$Thing)'%p,UV))],A('(#$isa p #$BinaryPredicate)',UV),A('(#$arg1Isa p c)',UV),A('(#$arg2Isa p #$Thing)',UV),
     A('(#$isa fp #$BinaryPredicate)',UV),A('(#$isa fp #$StrictlyFunctionalPredicate)',UV),A('(#$functionalInArgs fp 2)',UV),A('(#$arg1Isa fp #$Thing)',UV),A('(#$arg2Isa fp #$Thing)',UV),
     A('(#$isa a c)',UV),A('(#$isa b c2)',UV),A('(#$isa d #$Individual)',UV),
     A('(s a)'),A('(#$not (s b))'),A('(u a)'),A('(#$implies (u ?X) (#$not (v ?X)))'),A('(fp a 1)'),A('(p a b)'))
sents=['(s a)','(s b)','(s d)','(#$not (s a))','(#$not (s b))','(#$not (s d))','(v a)','(v d)','(#$not (v a))','(#$isa a c)','(#$isa a c2)','(#$isa d c)','(#$isa b c)','(p a d)','(p b d)','(p d d)','(p 5 d)','(fp a 1)','(fp a 2)','(fp d 2)',
       '(#$and (s a) (u a))','(#$and (s a) (s b))','(#$and (s d) (u d))','(#$or (s b) (s d))','(#$or (s b) (v a))','(#$implies (s a) (s b))','(#$thereExists ?X (s ?X))','(#$thereExists ?X (#$and (s ?X) (v ?X)))','(#$forAll ?X (s ?X))',
       '(#$isa #$Dog #$Planet)','(#$isa #$Dog #$Collection)','(#$genls #$Dog #$Cat)','(#$genls #$Dog #$Animal)','(#$different a a)','(#$equals a b)','(#$greaterThan 1 2)','(#$greaterThan 2 1)']
for i in range(0,len(sents),10):
    step('c%d'%(i//10),*[Q('(#$consistent %s)'%x) for x in sents[i:i+10]])
step('depth',*[Q('(#$consistent %s)'%x,'m',D1) for x in ['(v a)','(#$not (v a))','(v d)','(s b)','(#$isa a c2)']])
step('negated',*[Q('(#$not (#$consistent %s))'%x) for x in ['(s a)','(s b)','(s d)','(v a)','(#$isa a c2)','(fp a 2)','(p b d)']],*[Q('(#$unknownSentence (#$consistent %s))'%x) for x in ['(s b)','(s d)']])
step('open',QA('(#$consistent (s ?X))'),QA('(#$and (#$isa ?X c) (#$consistent (s ?X)))'),QA('(#$and (#$elementOf ?X (#$TheSet a b d)) (#$consistent (s ?X)))'),QA('(#$and (#$elementOf ?X (#$TheSet a b d)) (#$not (#$consistent (s ?X))))'),QA('(#$and (#$elementOf ?X (#$TheSet a b d)) (#$consistent (#$isa ?X c2)))'))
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

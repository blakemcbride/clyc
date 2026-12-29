import re,sys
# suppfam: predicates the KB marks #$InferenceSupportedPredicate that few
# tests use: #$relationAllAll-Different, #$genlPredsWRTArgs,
# #$negationPredsWRTArgs, #$allSubCollectionsAreInstancesOf.
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='suppfam'
terms=[('m','ClycSpMt'),('p','clycSpAll'),('t3','clycSpTern'),('b2','clycSpBin'),('n2','clycSpNeg'),('c1','ClycSpCol'),('s1','ClycSpSub'),('s2','ClycSpSubSub'),('ty','ClycSpType'),('a','ClycSpA'),('b','ClycSpB'),('c','ClycSpC'),('d','ClycSpD')]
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
def QA(s,mt='m'): return '(names (new-cyc-query %s %s))'%(S(s),emit(mt))
def FG(s,mt='m'): return '(fif (find-gaf %s %s) T NIL)'%(S(s),emit(mt))
step('setup',A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),*[A('(#$isa %s #$BinaryPredicate)'%x,UV) for x in 'p b2 n2'.split()],A('(#$isa t3 #$TernaryPredicate)',UV),
     *[A('(#$arg%dIsa %s #$Thing)'%(k,x),UV) for x in 'p b2 n2'.split() for k in (1,2)],*[A('(#$arg%dIsa t3 #$Thing)'%k,UV) for k in (1,2,3)],
     *[A('(#$isa %s #$Collection)'%x,UV) for x in 'c1 s1 s2 ty'.split()],A('(#$genls s1 c1)',UV),A('(#$genls s2 s1)',UV),
     *[A('(#$isa %s #$Individual)'%x,UV) for x in 'a b c d'.split()],A('(#$isa a c1)'),A('(#$isa b c1)'),A('(#$isa c s1)'))
step('alldiff',A('(#$relationAllAll-Different p c1 c1)'),Q('(p a b)'),Q('(p b a)'),Q('(p a a)'),Q('(p a c)'),Q('(p a d)'),QA('(p a ?Y)'),Q('(p ?X ?Y)'),Q('(#$not (p a a))'),QT('(p a b)'),QT('(p a a)'),Q('(#$relationAllAll-Different p ?A ?B)'),
     A('(#$relationAllAll-Different b2 c1 s1)'),QA('(b2 ?X ?Y)'),U('(#$relationAllAll-Different b2 c1 s1)'),Q('(b2 ?X ?Y)'))
step('wrtargs',A('(#$genlPredsWRTArgs t3 b2 (#$TheList 1 3))',UV),A('(t3 a b c)'),Q('(b2 a c)'),QT('(b2 a c)'),QA('(b2 ?X ?Y)'),QT('(b2 ?X ?Y)'),Q('(b2 a b)'),Q('(#$genlPredsWRTArgs t3 ?P ?L)',UV),Q('(#$genlPreds t3 b2)',UV),FG('(b2 a c)'))
step('negwrt',A('(#$negationPredsWRTArgs t3 n2 (#$TheList 2 1))',UV),Q('(#$not (n2 b a))'),QT('(#$not (n2 b a))'),A('(n2 b a)'),A('(n2 a b)'),Q('(n2 ?X ?Y)'),A('(n2 d c)'),A('(t3 c d a)'),Q('(t3 ?X ?Y ?Z)'))
step('subcols',A('(#$allSubCollectionsAreInstancesOf c1 ty)',UV),Q('(#$isa s1 ty)'),Q('(#$isa s2 ty)'),Q('(#$isa c1 ty)'),Q('(#$isa a ty)'),QA('(#$isa ?X ty)'),QT('(#$isa s1 ty)'),QA('(#$isa s1 ?T)'),Q('(#$allSubCollectionsAreInstancesOf c1 ?T)',UV),Q('(#$allSubCollectionsAreInstancesOf ?C ty)',UV),Q('(#$typeGenls ty c1)',UV))
step('off',U('(#$relationAllAll-Different p c1 c1)'),Q('(p a b)'),U('(#$genlPredsWRTArgs t3 b2 (#$TheList 1 3))',UV),Q('(b2 a c)'),U('(#$allSubCollectionsAreInstancesOf c1 ty)',UV),Q('(#$isa s1 ty)'))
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

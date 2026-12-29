import re,sys
# onfam: properties of a predicate restricted to a collection (#$symmetricOn,
# #$transitiveOn, #$irreflexiveOn, #$asymmetricOn, #$antisymmetricOn,
# #$equivalenceRelationOn), which no test used.
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='onfam'
terms=[('m','ClycOnMt'),('p1','clycOnSym'),('p2','clycOnTrans'),('p3','clycOnIrr'),('p4','clycOnAsym'),('p5','clycOnAnti'),('p6','clycOnEquiv'),('col','ClycOnCol'),('a','ClycOnA'),('b','ClycOnB'),('e1','ClycOnE'),('d','ClycOnD'),('f1','ClycOnF')]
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
P='p1 p2 p3 p4 p5 p6'.split()
step('setup',A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),*[A('(#$isa %s #$BinaryPredicate)'%x,UV) for x in P],*[A('(#$arg%dIsa %s #$Thing)'%(k,x),UV) for x in P for k in (1,2)],
     A('(#$isa col #$Collection)',UV),*[A('(#$isa %s #$Individual)'%x,UV) for x in 'a b e1 d f1'.split()],*[A('(#$isa %s col)'%x,UV) for x in 'a b e1'.split()])
step('declare',A('(#$symmetricOn p1 col)',UV),A('(#$transitiveOn p2 col)',UV),A('(#$irreflexiveOn p3 col)',UV),A('(#$asymmetricOn p4 col)',UV),A('(#$antisymmetricOn p5 col)',UV),A('(#$equivalenceRelationOn p6 col)',UV),
     Q('(#$symmetricOn p1 ?C)',UV),Q('(#$isa p1 #$SymmetricBinaryPredicate)',UV),Q('(#$isa p2 #$TransitiveBinaryPredicate)',UV),Q('(#$isa p6 #$EquivalenceRelation)',UV))
step('sym',A('(p1 a b)'),Q('(p1 b a)'),QT('(p1 b a)'),Q('(p1 ?X a)'),A('(p1 a d)'),Q('(p1 d a)'),QT('(p1 d a)'),A('(p1 d f1)'),QT('(p1 f1 d)'))
step('trans',A('(p2 a b)'),A('(p2 b e1)'),Q('(p2 a e1)'),QT('(p2 a e1)'),Q('(p2 a ?X)'),QT('(p2 a ?X)'),A('(p2 e1 d)'),A('(p2 d f1)'),QT('(p2 a d)'),QT('(p2 e1 f1)'),QT('(p2 a f1)'))
step('irr',A('(p3 a a)'),Q('(#$not (p3 a a))'),QT('(#$not (p3 a a))'),A('(p3 d d)'),Q('(#$not (p3 d d))'),A('(p3 a b)'),Q('(p3 ?X ?Y)'))
step('asym',A('(p4 a b)'),A('(p4 b a)'),Q('(#$not (p4 b a))'),QT('(#$not (p4 b a))'),A('(p4 d f1)'),A('(p4 f1 d)'),Q('(p4 ?X ?Y)'),A('(p4 a a)'))
step('anti',A('(p5 a b)'),A('(p5 b a)'),A('(p5 a a)'),Q('(p5 ?X ?Y)'),QT('(#$equals a b)'))
step('equiv',A('(p6 a b)'),A('(p6 b e1)'),Q('(p6 a a)'),QT('(p6 a a)'),Q('(p6 b a)'),QT('(p6 b a)'),QT('(p6 a e1)'),QT('(p6 e1 a)'),QT('(p6 d d)'),QT('(p6 ?X ?Y)'))
step('off',U('(#$symmetricOn p1 col)',UV),QT('(p1 b a)'),U('(#$transitiveOn p2 col)',UV),QT('(p2 a e1)'),U('(#$equivalenceRelationOn p6 col)',UV),QT('(p6 b a)'))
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

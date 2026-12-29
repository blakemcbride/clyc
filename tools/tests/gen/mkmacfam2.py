import re,sys
# macfam2: the macro relations of the KB that few tests use: #$nor, #$nand,
# the inter-argument genls constraints, the counting relation macros.
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='macfam2'
terms=[('m','ClycMfMt'),('q','clycMfQ'),('r','clycMfR'),('g','clycMfTypePred'),('h','clycMfMixed'),('a','ClycMfA'),('b','ClycMfB'),('c','ClycMfC'),
 ('c1','ClycMfColOne'),('c2','ClycMfColTwo'),('c3','ClycMfColThree'),('s1','ClycMfSubOne'),('s2','ClycMfSubTwo'),('o','ClycMfOther')]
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
step('setup',A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),
     *[A('(#$isa %s #$BinaryPredicate)'%x,UV) for x in 'q g h'.split()],A('(#$isa r #$UnaryPredicate)',UV),A('(#$arg1Isa r #$Thing)',UV),
     *[A('(#$arg%dIsa q #$Thing)'%k,UV) for k in (1,2)],*[A('(#$arg%dIsa g #$Collection)'%k,UV) for k in (1,2)],A('(#$arg1Isa h #$Thing)',UV),A('(#$arg2Isa h #$Collection)',UV),
     *[A('(#$isa %s #$Collection)'%x,UV) for x in 'c1 c2 c3 s1 s2 o'.split()],A('(#$genls s1 c1)',UV),A('(#$genls s2 c2)',UV),
     *[A('(#$isa %s #$Individual)'%x,UV) for x in 'a b c'.split()],A('(q a b)'),A('(r a)'),A('(#$not (q b a))'),A('(#$not (r b))'),A('(#$isa a c1)'),A('(#$isa b c2)'))
step('nor',Q('(#$nor (q b a) (r b))'),Q('(#$nor (q a b) (r b))'),Q('(#$nor (q b a) (r a))'),Q('(#$nor (q b ?X) (r b))'),Q('(#$not (#$nor (q a b) (r b)))'),A('(#$nor (q c a) (r c))'),Q('(#$not (q c a))'),Q('(#$not (r c))'),FG('(#$not (r c))'))
step('nand',Q('(#$nand (q a b) (r b))'),Q('(#$nand (q a b) (r a))'),Q('(#$nand (q b a) (r b))'),Q('(#$not (#$nand (q a b) (r a)))'),Q('(#$nand (q a ?X) (r ?X))'),A('(#$nand (q c b) (r a))'),Q('(#$not (q c b))'),A('(q c c)'),A('(#$nand (q c c) (r c))'))
# inter-argument constraints stated by macro predicates
step('iag',A('(#$interArgGenl1-2 g c1 c2)',UV),A('(g s1 s2)'),A('(g s1 c2)'),A('(g s1 o)'),A('(g c1 c3)'),A('(g o o)'),Q('(g s1 ?X)'),Q('(#$interArgGenl1-2 g ?A ?B)',UV),Q('(#$admittedSentence (g s1 o))'),Q('(#$admittedSentence (g s1 s2))'))
step('iagi',A('(#$interArgGenlIsa2-1 h c2 c1)',UV),A('(h a s2)'),A('(h b s2)'),A('(h c s2)'),A('(h b o)'),Q('(h ?X s2)'),Q('(#$isa c c1)'),Q('(#$admittedSentence (h b s2))'))
step('iaig',A('(#$interArgIsaGenl1-2 h c2 c3)',UV),A('(h b c3)'),A('(h b s1)'),A('(h a s1)'),Q('(h b ?X)'),Q('(#$admittedSentence (h b s1))'),Q('(#$interArgIsaGenl1-2 h ?A ?B)',UV))
# the counting macros
step('count',A('(#$relationExistsMaxAll q c1 c2 1)'),A('(#$relationExistsMinAll q c1 c2 1)'),A('(#$relationExistsCountAll q c1 c3 2)'),A('(#$relationAllExistsCount q c1 c3 1)'),
     Q('(#$relationExistsMaxAll q c1 c2 ?N)'),Q('(#$relationExistsMinAll q c1 c2 ?N)'),Q('(#$relationExistsCountAll q c1 c3 ?N)'),Q('(#$relationAllExistsCount q ?A ?B ?N)'),
     Q('(q ?X b)'),Q('(#$thereExists ?X (#$and (#$isa ?X c1) (q ?X b)))'),QT('(#$thereExists ?X (#$and (#$isa ?X c1) (q ?X b)))'),QT('(q ?X b)'),Q('(#$thereExistAtMost 1 ?X (#$and (#$isa ?X c1) (q ?X b)))'),Q('(#$thereExistAtLeast 1 ?X (#$and (#$isa ?X c1) (q ?X b)))'))
step('off',U('(#$interArgGenl1-2 g c1 c2)',UV),A('(g s1 o)'),U('(#$relationExistsMinAll q c1 c2 1)'),Q('(#$relationExistsMinAll q c1 c2 ?N)'),U('(#$nor (q c a) (r c))'),Q('(#$not (q c a))'),Q('(#$not (r c))'))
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

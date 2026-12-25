import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='relqscen'
terms=[(n,'ClycRq'+n.capitalize()) for n in 'm kid toy box ann bob t1 t2 b1'.split()]+[('p%d'%k,'clycRqPred%d'%k) for k in range(1,23)]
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
    if x.startswith('`'): return '(quote %s)'%x[1:]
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
D0='(:max-transformation-depth 0)'
def props(t,d=0): return '(quote (:return (:template %s) :max-transformation-depth %d))'%(t,d)
def R(q,t='?X',d=0,mt='m'): return '(sort (mapcar (function prin1-to-string) (new-cyc-query %s %s %s)) (function string<))'%(S(q),emit(mt),props(t,d))

setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV)]
setup+=[A('(#$isa %s #$Collection)'%c,UV) for c in 'kid toy box'.split()]+[A('(#$genls %s #$Individual)'%c,UV) for c in 'kid toy box'.split()]
for k in range(1,23): setup+=[A('(#$isa p%d #$BinaryPredicate)'%k,UV),A('(#$arg1Isa p%d #$Thing)'%k,UV),A('(#$arg2Isa p%d #$Thing)'%k,UV)]
step('setup',*setup)
step('facts',A('(#$isa ann kid)'),A('(#$isa bob kid)'),A('(#$isa t1 toy)'),A('(#$isa t2 toy)'),A('(#$isa b1 box)'),A('(p9 ann t1)'),A('(p15 ann t1)'))
DECL=['(#$relationAllExists p1 kid toy)','(#$relationExistsAll p2 box toy)','(#$relationInstanceExists p3 ann toy)','(#$relationExistsInstance p4 box t1)','(#$relationAllInstance p5 kid t1)','(#$relationInstanceAll p6 ann toy)',
'(#$relationAllExistsCount p7 kid toy 2)','(#$relationAllExistsMin p8 kid toy 2)','(#$relationAllExistsMax p9 kid toy 1)','(#$relationExistsMinAll p10 box toy 2)','(#$relationExistsCountAll p11 box toy 2)','(#$relationExistsUniqueAll p12 box toy)',
'(#$relationInstanceExistsCount p13 ann toy 2)','(#$relationInstanceExistsMin p14 ann toy 2)','(#$relationInstanceExistsMax p15 ann toy 1)','(#$relationMemberInstance p16 (#$TheSet ann bob) t1)','(#$relationInstanceMember p17 ann (#$TheSet t1 t2))',
'(#$relationAllAll p18 kid toy)','(#$relationAllOnly p19 kid toy)','(#$relationExistsExists p20 kid toy)','(#$relationExistsCountInstance p21 box t1 2)','(#$relationInstanceExistsAndOnly p22 ann toy)']
def QP(p): return [('(%s ann ?X)'%p,'?X'),('(%s ?X t1)'%p,'?X'),('(%s ann t1)'%p,':y'),('(%s bob t2)'%p,':y'),('(#$thereExists ?X (%s ann ?X))'%p,':y'),('(#$thereExists ?X (%s ?X t1))'%p,':y'),('(%s ?X ?Y)'%p,'(?X ?Y)'),('(#$not (%s ann t2))'%p,':y'),('(#$not (%s ann b1))'%p,':y')]
for k,d_ in enumerate(DECL,1):
    p_='p%d'%k
    step('d%d'%k,A(d_),*[R(q,t,dd) for dd in (0,1) for q,t in QP(p_)])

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

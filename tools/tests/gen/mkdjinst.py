import re,sys
# djinst: an argument that is an instance of the required type and also of a
# type disjoint with it, by where the two #$isa facts are asserted (the same
# microtheory or not, the vocabulary microtheory or a lower one): is the
# sentence well formed, in three microtheories, and is its negation affirmed.
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='djinst'
terms=[('m','ClycDjMt'),('c','ClycDjC'),('d','ClycDjD'),('p','clycDjP'),('q','clycDjQ'),('a','ClycDjA'),('b','ClycDjB'),('e1','ClycDjE'),('g','ClycDjG'),('h','ClycDjH'),('c2','ClycDjCtwo'),('d2','ClycDjDtwo'),('gg','ClycDjGenl'),('r1','clycDjRone'),('r2','clycDjRtwo'),('r3','clycDjRthree'),('x','ClycDjX'),('y','ClycDjY'),('z','ClycDjZ'),('w','ClycDjW')]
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
step('setup',A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa c #$Collection)',UV),A('(#$isa d #$Collection)',UV),
     A('(#$isa p #$UnaryPredicate)',UV),A('(#$arg1Isa p c)',UV),
     A('(#$isa q #$UnaryPredicate)',UV),A('(#$arg1Isa q c)','m'),
     *[A('(#$isa %s #$Individual)'%x,UV) for x in 'a b e1 g h'.split()],
     A('(#$isa a c)','m'),A('(#$isa a d)',UV),
     A('(#$isa b c)',UV),A('(#$isa b d)',UV),
     A('(#$isa e1 c)',UV),A('(#$isa e1 d)','m'),
     A('(#$isa g c)','m'),A('(#$isa g d)','m'),
     A('(#$isa h d)',UV))
def block(tag):
    step(tag,*['(el-wff? (list *%s* *%s*) %s)'%(pr,x,emit(mt)) for pr in 'pq' for x in 'a b e1 g h'.split() for mt in ('m',BK,PSC)])
    step(tag+'q',*[Q('(#$not (%s %s))'%(pr,x),mt) for pr in 'pq' for x in 'a b e1 g h'.split() for mt in ('m',PSC)])
block('before')
step('disjoint',A('(#$disjointWith c d)',UV))
block('after')
# Second part: the same with collections as arguments, and a place that
# also has an #$argGenl constraint (r2), or an inherited one (r3 through
# #$genlPreds r2).
step('setup2',*[A('(#$isa %s #$Collection)'%t,UV) for t in ('c2','d2','gg','x','y','z','w')],A('(#$genls c2 #$Collection)',UV),A('(#$genls d2 #$Collection)',UV),
     *[A('(#$isa %s #$UnaryPredicate)'%r,UV) for r in ('r1','r2','r3')],
     A('(#$arg1Isa r1 c2)',UV),A('(#$arg1Isa r2 c2)',UV),A('(#$arg1Genl r2 gg)',UV),A('(#$arg1Isa r3 #$Collection)',UV),A('(#$genlPreds r3 r1)',UV),
     A('(#$isa x c2)','m'),A('(#$isa x d2)',UV),
     A('(#$isa y c2)',UV),A('(#$isa y d2)',UV),A('(#$genls y gg)',UV),
     A('(#$isa z c2)',UV),
     A('(#$isa w c2)','m'),A('(#$isa w d2)',UV),A('(#$genls w gg)',UV))
def block2(tag):
    step(tag,*['(el-wff? (list *%s* *%s*) %s)'%(pr,t,emit(mt)) for pr in ('r1','r2','r3') for t in ('x','y','z','w') for mt in ('m',BK,PSC)])
block2('before2')
step('disjoint2',A('(#$disjointWith c2 d2)',UV))
block2('after2')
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

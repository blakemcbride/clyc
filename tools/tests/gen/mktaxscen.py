import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='taxscen'
terms=[('m','ClycTxMt'),('m2','ClycTxLowMt')]+[('c%d'%k,'ClycTxC%d'%k) for k in range(63)]+[('i%d'%k,'ClycTxI%d'%k) for k in range(80)]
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
def Q(s,mt='m',props=''): return '(length (new-cyc-query %s %s%s))'%(S(s),(S(mt) if mt.startswith('(') else emit(mt)),' (quote %s)'%props if props else '')
steps=[]
def step(tag,*forms): steps.append('(pr (list :%s %s))'%(tag,' '.join(forms)))
UV='#$UniversalVocabularyMt'
D1='(:max-transformation-depth 1)'
FW='(:direction :forward)'
def N(pred,mt='m'): return Q('(%s ?X ?Y)'%pred,mt)


NC=63
setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa m2 #$Microtheory)',UV),A('(#$genlMt m2 m)',UV)]
step('setup',*setup)
step('cols',*[A('(#$isa c%d #$Collection)'%k,UV) for k in range(NC)])
step('tree1',*[A('(#$genls c%d c%d)'%(k,(k-1)//2),UV) for k in range(1,32)])
step('tree2',*[A('(#$genls c%d c%d)'%(k,(k-1)//2),UV) for k in range(32,NC)])
step('cross',A('(#$genls c40 c5)',UV),A('(#$genls c50 c3)','m'),A('(#$genls c60 c20)','m2'),A('(#$disjointWith c1 c2)',UV),A('(#$disjointWith c7 c8)',UV),A('(#$disjointWith c9 c10)','m'))
step('inst1',*[A('(#$isa i%d c%d)'%(k,31+(k%32)),'m') for k in range(40)])
step('inst2',*[A('(#$isa i%d c%d)'%(k,(k*7)%NC),'m') for k in range(40,80)])
def G(mt='m'): return [Q('(#$genls ?X c0)',mt),Q('(#$genls ?X c1)',mt),Q('(#$genls ?X c5)',mt),Q('(#$genls c40 ?X)',mt),Q('(#$genls c50 ?X)',mt),Q('(#$genls c60 ?X)',mt),Q('(#$isa ?X c0)',mt),Q('(#$isa ?X c1)',mt),Q('(#$isa ?X c2)',mt),Q('(#$isa ?X c5)',mt),Q('(#$isa i9 ?X)',mt),Q('(#$nearestIsa i9 ?X)',mt),Q('(#$disjointWith c40 ?X)',mt),Q('(#$and (#$isa ?X c1) (#$isa ?X c5))',mt),Q('(#$not (#$isa i9 c2))',mt),Q('(#$not (#$genls c40 c2))',mt),Q('(#$nearestGenls c40 ?X)',mt),Q('(#$and (#$genls ?X c3) (#$genls ?X c5))',mt)]
def AP(): return ['(length (all-genls *c40* *m*))','(length (all-specs *c1* *m*))','(length (all-instances *c1* *m*))','(length (all-isa *i9* *m*))','(length (min-isa *i9* *m*))','(length (min-genls *c40* *m*))','(length (max-specs *c1* *m*))','(genl? *c40* *c5* *m*)','(genl? *c50* *c3* #$BaseKB)','(isa? *i9* *c1* *m*)','(disjoint-with? *c40* *c2* *m*)','(length (all-genls *c60* *m2*))']
step('base',*G(),*G('m2'),*G('#$BaseKB'))
step('api',*AP())
step('cut',U('(#$genls c4 c1)',UV),*G(),*AP(),A('(#$genls c4 c1)',UV),*G())
step('move',U('(#$genls c19 c9)',UV),A('(#$genls c19 c2)',UV),*G(),*AP())
step('killmid','(cyc-kill *c9*)','(csetq *c9* (cyc-create-new-ephemeral "ClycTxC9"))',*G(),*AP(),A('(#$isa c9 #$Collection)',UV),A('(#$genls c9 c4)',UV),A('(#$genls c20 c9)',UV),*G())
step('cycle',A('(#$genls c0 c40)',UV),Q('(#$genls c5 ?X)'),Q('(#$genls ?X c40)'),Q('(#$isa ?X c40)'),'(length (all-genls *c5* *m*))',U('(#$genls c0 c40)',UV),Q('(#$genls c5 ?X)'),Q('(#$isa ?X c40)'),*AP())
for k_ in range(0,len(terms),50): step('kill%d'%(k_//50),*['(cyc-kill *%s*)'%v_ for v_,_ in terms[k_:k_+50]])
creates=['(csetq *%s* (cyc-create-new-ephemeral "%s"))'%t for t in terms]
body=creates+steps
open(T+name+'-steps.txt','w').write('\n'.join(body)+'\n')
hdr=['(in-package :clyc)',';; The same steps as %s-server.subl, both made from %s-steps.txt. Compare the (:TAG ...) lines.'%(name,name),
'(setf *inference-debug?* nil *print-circle* nil *print-pretty* nil)',
"(defmacro pr (form) `(handler-case (print ,form) (error (e) (print (list :error ',(second form) (remove #\\Newline (princ-to-string e)))))))",
' '.join('(defvar *%s* nil)'%v for v,_ in terms)]
open(T+name+'-clyc.lisp','w').write('\n'.join(hdr+body)+'\n')
open(T+name+'-server.subl','w').write('\n'.join(l.replace('(pr ','(print ',1) if l.startswith('(pr ') else l for l in body)+'\n(halt-cyc-image)\n')

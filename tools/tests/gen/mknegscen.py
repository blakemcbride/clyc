import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='negscen'
terms=[(n,'ClycNg'+n.capitalize()) for n in 'm m2 animal bird fish robot b1 b2 b3 f1 f2 x1'.split()]+[(n,'clycNg'+n[0].upper()+n[1:]) for n in 'likes fears adores chases avoids sibling enemy registered tame wild safe lonely'.split()]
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
D0='(:max-transformation-depth 0)'
def props(t,d=0): return '(quote (:return (:template %s) :max-transformation-depth %d))'%(t,d)
def R(q,t='?X',d=0,mt='m'): return '(sort (mapcar (function prin1-to-string) (new-cyc-query %s %s %s)) (function string<))'%(S(q),emit(mt),props(t,d))
setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa m2 #$Microtheory)',UV),A('(#$genlMt m2 m)',UV)]
setup+=[A('(#$isa %s #$Collection)'%c,UV) for c in 'animal bird fish robot'.split()]+[A('(#$genls animal #$Individual)',UV),A('(#$genls robot #$Individual)',UV),A('(#$genls bird animal)',UV),A('(#$genls fish animal)',UV),A('(#$disjointWith bird fish)',UV),A('(#$disjointWith animal robot)',UV)]
def bp(p,a,b): return [A('(#$isa %s #$BinaryPredicate)'%p,UV),A('(#$arg1Isa %s %s)'%(p,a),UV),A('(#$arg2Isa %s %s)'%(p,b),UV)]
setup+=bp('likes','animal','animal')+bp('fears','animal','animal')+bp('adores','animal','animal')+bp('chases','animal','animal')+bp('avoids','animal','animal')+bp('sibling','animal','animal')+bp('enemy','animal','animal')+bp('registered','animal','#$Integer')
setup+=[A('(#$genlPreds adores likes)',UV),A('(#$negationPreds likes fears)',UV),A('(#$negationInverse chases avoids)',UV),A('(#$isa sibling #$SymmetricBinaryPredicate)',UV),A('(#$isa sibling #$IrreflexiveBinaryPredicate)',UV),A('(#$isa enemy #$AsymmetricBinaryPredicate)',UV),A('(#$completeExtentAsserted registered)',UV)]
for u_ in 'tame wild safe lonely'.split(): setup+=[A('(#$isa %s #$UnaryPredicate)'%u_,UV),A('(#$arg1Isa %s animal)'%u_,UV)]
step('setup',*setup)
facts=[A('(#$isa b%d bird)'%k) for k in (1,2,3)]+[A('(#$isa f%d fish)'%k) for k in (1,2)]+[A('(#$isa x1 robot)')]
facts+=[A('(likes b1 b2)'),A('(adores b2 b3)'),A('(fears b3 f1)'),A('(#$not (likes b1 f1))'),A('(#$not (fears f2 b1))'),A('(chases b1 f2)'),A('(sibling b1 b2)'),A('(enemy f1 f2)'),A('(tame b1)'),A('(#$not (tame b2))'),A('(registered b1 7)'),A('(registered f1 9)')]
step('facts',*facts)
RS=['(#$implies (tame ?X) (#$not (wild ?X)))','(#$implies (#$and (#$isa ?X fish) (#$not (fears ?X b1))) (safe ?X))',
'(#$implies (#$and (#$isa ?X animal) (#$not (tame ?X))) (wild ?X))','(#$implies (#$and (#$isa ?X animal) (#$unknownSentence (#$thereExists ?Y (likes ?X ?Y)))) (lonely ?X))',
'(#$implies (fears ?X ?Y) (#$not (adores ?X ?Y)))']
step('rules',*[A(r) for r in RS])
NQ=['(#$not (likes b1 f1))','(#$not (likes b1 b2))','(#$not (likes b1 b3))','(#$not (likes b3 f1))','(#$not (fears b1 b2))','(#$not (fears b2 b3))','(#$not (adores b3 f1))','(#$not (adores b1 f1))','(#$not (avoids f2 b1))','(#$not (avoids b1 f2))','(#$not (chases f2 b1))',
'(#$not (sibling b1 b1))','(#$not (sibling b2 b1))','(#$not (sibling b1 b3))','(#$not (enemy f2 f1))','(#$not (enemy f1 f2))','(#$not (enemy f1 f1))',
'(#$not (#$isa b1 fish))','(#$not (#$isa b1 bird))','(#$not (#$isa b1 robot))','(#$not (#$isa x1 bird))','(#$not (#$isa b1 animal))','(#$not (#$genls bird fish))','(#$not (#$genls bird animal))','(#$not (#$genls bird robot))','(#$not (#$genls animal bird))',
'(#$not (tame b2))','(#$not (tame b1))','(#$not (tame b3))','(#$not (wild b1))','(#$not (wild b2))','(#$not (wild b3))','(#$not (registered b1 7))','(#$not (registered b1 8))','(#$not (registered b2 7))','(#$not (safe f2))','(#$not (lonely b1))',
'(#$not (#$not (likes b1 b2)))','(#$not (#$and (likes b1 b2) (likes b1 f1)))','(#$not (#$or (likes b1 f1) (fears f2 b1)))','(#$not (#$thereExists ?Y (likes b1 ?Y)))','(#$not (#$thereExists ?Y (likes b3 ?Y)))','(#$not (#$thereExists ?Y (registered b2 ?Y)))','(#$unknownSentence (likes b1 f1))','(#$unknownSentence (#$not (likes b1 f1)))','(#$knownSentence (#$not (likes b1 f1)))']
OQ=[('(#$not (likes b1 ?X))','?X'),('(#$not (likes ?X f1))','?X'),('(#$not (fears ?X ?Y))','(?X ?Y)'),('(#$not (tame ?X))','?X'),('(#$not (wild ?X))','?X'),('(#$not (#$isa ?X bird))','?X'),('(#$not (#$isa b1 ?C))','?C'),('(#$not (registered ?X 7))','?X'),
('(#$and (#$isa ?X animal) (#$not (tame ?X)))','?X'),('(#$and (#$isa ?X bird) (#$not (likes b1 ?X)))','?X'),('(#$and (#$isa ?X animal) (#$not (#$isa ?X bird)))','?X'),('(#$and (#$isa ?X animal) (#$not (registered ?X 7)))','?X'),('(#$and (#$isa ?X animal) (#$unknownSentence (tame ?X)))','?X'),
('(wild ?X)','?X'),('(safe ?X)','?X'),('(lonely ?X)','?X'),('(#$and (likes ?X ?Y) (#$not (fears ?X ?Y)))','(?X ?Y)'),('(#$and (fears ?X ?Y) (#$not (likes ?X ?Y)))','(?X ?Y)')]
def ask(tag,mt='m'):
    fs=[Q(q,mt,d) for q in NQ for d in (D0,D1)]
    for k in range(0,len(fs),46): step('%sn%d'%(tag,k//46),*fs[k:k+46])
    fs=[R(q,t,d,mt) for q,t in OQ for d in (0,1)]
    for k in range(0,len(fs),12): step('%so%d'%(tag,k//12),*fs[k:k+12])
ask('t')
step('bad',A('(likes b1 f1)'),A('(#$not (likes b1 b2))'),A('(fears b1 b2)'),A('(#$not (adores b2 b3))'),A('(avoids f2 b1)'),A('(sibling b3 b3)'),A('(enemy f2 f1)'),A('(#$isa b1 fish)'),A('(#$isa b1 robot)'),A('(#$not (#$isa b1 bird))'),A('(tame b2)'),A('(wild b1)'),A('(#$not (#$isa b3 fish))'),A('(#$not (sibling b1 b2))'),A('(#$not (registered b1 7))'),
  *[Q(q,'m',D0) for q in ['(likes b1 f1)','(likes b1 b2)','(fears b1 b2)','(adores b2 b3)','(avoids f2 b1)','(#$isa b1 fish)','(tame b2)','(wild b1)','(sibling b1 b2)','(registered b1 7)']])
step('c1',U('(#$not (likes b1 f1))'),U('(tame b1)'),U('(#$negationPreds likes fears)',UV),U('(#$disjointWith bird fish)',UV),A('(likes b1 f1)'),A('(#$not (tame b3))','m2'),A('(tame b2)','m2'),A('(#$not (likes b1 b2))','m2'),U('(#$completeExtentAsserted registered)',UV))
ask('u','m2')
step('c2','(cyc-kill *b2*)','(cyc-kill *fears*)')
ask('x')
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

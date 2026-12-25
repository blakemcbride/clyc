import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='aggscen'
terms=[(n,'ClycAg'+n.capitalize()) for n in 'm m2 author book novel a1 a2 a3 a4 b1 b2 b3 b4 b5 b6 b7 b8 b9'.split()]+[(n,'clycAg'+n.capitalize()) for n in 'wrote pages total longest shortest mean works nkind doubled thick solo'.split()]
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
D2='(:max-transformation-depth 2)'
def props(t,d=1): return '(quote (:return (:template %s) :max-transformation-depth %d))'%(t,d)
def R(q,t,d=1,mt='m'): return '(sort (mapcar (function prin1-to-string) (new-cyc-query %s %s %s)) (function string<))'%(S(q),emit(mt),props(t,d))
setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa m2 #$Microtheory)',UV),A('(#$genlMt m2 m)',UV)]
setup+=[A('(#$isa %s #$Collection)'%c,UV) for c in 'author book novel'.split()]+[A('(#$genls %s #$Individual)'%c,UV) for c in 'author book'.split()]+[A('(#$genls novel book)',UV)]
def bp(p,a,b): return [A('(#$isa %s #$BinaryPredicate)'%p,UV),A('(#$arg1Isa %s %s)'%(p,a),UV),A('(#$arg2Isa %s %s)'%(p,b),UV)]
setup+=bp('wrote','author','book')+bp('pages','book','#$Integer')+bp('total','author','#$Integer')+bp('longest','author','#$Integer')+bp('shortest','author','#$Integer')+bp('mean','author','#$ScalarInterval')+bp('works','author','#$Set-Mathematical')+bp('nkind','#$Collection','#$Integer')+bp('doubled','author','#$Integer')
for u_ in 'thick solo'.split(): setup+=[A('(#$isa %s #$UnaryPredicate)'%u_,UV)]
step('setup',*setup)
facts=[A('(#$isa a%d author)'%k) for k in range(1,5)]+[A('(#$isa b%d book)'%k) for k in range(1,5)]+[A('(#$isa b%d novel)'%k) for k in range(5,8)]
facts+=[A('(wrote a%d b%d)'%w) for w in [(1,1),(1,2),(1,3),(2,3),(2,4),(3,5),(3,6),(3,7),(1,7)]]
facts+=[A('(pages b%d %d)'%kv) for kv in {1:120,2:350,3:400,4:90,5:301,6:300,7:800}.items()]
step('facts',*facts)
def PG(a): return '(#$TheSetOf ?N (#$thereExists ?B (#$and (wrote %s ?B) (pages ?B ?N))))'%a
RS=['(#$implies (#$and (#$isa ?A author) (#$evaluate ?T (#$PlusAll %s #$IdentityFn))) (total ?A ?T))'%PG('?A'),
'(#$implies (#$and (#$isa ?A author) (#$evaluate ?T (#$Maximum %s #$IdentityFn))) (longest ?A ?T))'%PG('?A'),
'(#$implies (#$and (#$isa ?A author) (#$evaluate ?T (#$Minimum %s #$IdentityFn))) (shortest ?A ?T))'%PG('?A'),
'(#$implies (#$and (#$isa ?A author) (#$evaluate ?T (#$Average %s #$IdentityFn))) (mean ?A ?T))'%PG('?A'),
'(#$implies (#$and (#$isa ?A author) (#$evaluate ?T (#$SetExtentFn (#$TheSetOf ?B (wrote ?A ?B))))) (works ?A ?T))',
'(#$implies (#$elementOf ?X (#$TheSetOf ?B (#$and (pages ?B ?N) (#$greaterThan ?N 300)))) (thick ?X))',
'(#$implies (#$and (#$genls ?C book) (#$extentCardinality ?C ?N)) (nkind ?C ?N))',
'(#$implies (#$and (total ?A ?T) (#$evaluate ?D (#$TimesFn ?T 2))) (doubled ?A ?D))',
'(#$implies (#$and (wrote ?A ?B) (#$unknownSentence (#$thereExists ?C (#$and (wrote ?C ?B) (#$different ?A ?C))))) (solo ?B))']
step('rules',*[A(r) for r in RS])
DIRECT=[('(#$elementOf ?X (#$TheSetOf ?B (wrote a1 ?B)))','?X'),
('(#$elementOf b3 (#$TheSetOf ?B (wrote a1 ?B)))',':y'),('(#$elementOf b4 (#$TheSetOf ?B (wrote a1 ?B)))',':y'),
('(#$elementOf ?X %s)'%PG('a1'),'?X'),
('(#$evaluate ?T (#$PlusAll %s #$IdentityFn))'%PG('a1'),'?T'),('(#$evaluate ?T (#$Maximum %s #$IdentityFn))'%PG('a3'),'?T'),
('(#$evaluate ?T (#$Minimum %s #$IdentityFn))'%PG('a2'),'?T'),('(#$evaluate ?T (#$Average %s #$IdentityFn))'%PG('a2'),'?T'),
('(#$evaluate ?T (#$PlusAll %s #$IdentityFn))'%PG('a4'),'?T'),('(#$evaluate ?T (#$Maximum %s #$IdentityFn))'%PG('a4'),'?T'),
('(#$evaluate ?T (#$PlusAll (#$TheSet 1 2 3) (#$Lambda (?X) (#$TimesFn ?X ?X))))','?T'),
('(#$evaluate ?T (#$PlusAll (#$TheSetOf ?B (wrote a1 ?B)) (#$Lambda (?X) 1)))','?T'),
('(#$extentCardinality book ?N)','?N'),('(#$extentCardinality novel ?N)','?N'),('(#$extentCardinality author ?N)','?N'),
('(#$isa ?X (#$TheCollectionOf ?B (wrote a3 ?B)))','?X'),('(#$isa b5 (#$TheCollectionOf ?B (wrote a3 ?B)))',':y'),
('(#$subsetOf (#$TheSetOf ?B (wrote a2 ?B)) (#$TheSet b3 b4 b1))',':y'),('(#$subsetOf (#$TheSet b3) (#$TheSetOf ?B (wrote a2 ?B)))',':y'),
('(#$elementOf ?X (#$TheSetOf ?B (thick ?B)))','?X'),('(#$elementOf ?X (#$TheSetOf ?B (solo ?B)))','?X'),
('(#$and (#$isa ?A author) (#$elementOf b7 (#$TheSetOf ?B (wrote ?A ?B))))','?A'),
('(#$and (#$isa ?A author) (#$evaluate ?T (#$Maximum %s #$IdentityFn)) (#$greaterThan ?T 500))'%PG('?A'),'(?A ?T)')]
RULED=[('(total ?A ?T)','(?A ?T)'),('(total a1 ?T)','?T'),('(longest ?A ?T)','(?A ?T)'),('(shortest ?A ?T)','(?A ?T)'),('(mean ?A ?T)','(?A ?T)'),
('(thick ?X)','?X'),('(thick b2)',':y'),('(nkind ?C ?N)','(?C ?N)'),('(doubled ?A ?D)','(?A ?D)'),('(solo ?B)','?B'),
('(#$and (total ?A ?T) (longest ?A ?L) (#$evaluate ?R (#$DifferenceFn ?T ?L)))','(?A ?R)'),
('(#$and (longest ?A ?L) (pages ?B ?L))','(?A ?B)')]
def ask(tag,mt='m'):
    fs=[R(q,t,1,mt) for q,t in DIRECT]
    for k in range(0,len(fs),8): step('%sd%d'%(tag,k//8),*fs[k:k+8])
    fs=[R(q,t,d,mt) for q,t in RULED for d in (0,1,2)]
    for k in range(0,len(fs),9): step('%sr%d'%(tag,k//9),*fs[k:k+9])
    step(tag+'w',*[Q('(works %s ?S)'%a,mt,D1) for a in 'a1 a2 a3 a4 ?A'.split()])
ask('t')
step('c1',U('(wrote a1 b2)'),A('(wrote a4 b2)'),U('(pages b7 800)'),A('(pages b7 10)'),A('(#$isa b8 novel)'),A('(pages b8 555)'),A('(wrote a2 b8)'))
ask('u')
step('c2',A('(wrote a4 b1)','m2'),A('(pages b4 999)','m2'),A('(#$isa b9 book)','m2'))
ask('v','m2')
step('c3','(cyc-kill *b3*)','(cyc-kill *a3*)')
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

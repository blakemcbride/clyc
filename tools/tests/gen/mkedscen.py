import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='edscen'
terms=[(n,'ClycEd'+n.capitalize()) for n in 'm m2 book novel essay reader author shelf edfn n1 n2 n3 e1 e2 a1 a2 a3 r1 r2 r3 h1 h2'.split()]+[(n,'clycEd'+n.capitalize()) for n in 'wrote read likes onshelf fan cites rival pages sequel knows long classic prolific wellread unread'.split()]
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


D2='(:max-transformation-depth 2)'
def N(q,ds=(D1,D2),mt='m'): return [Q(q,mt)]+[Q(q,mt,d) for d in ds]
def NS(*qs,mt='m'): return [Q(q,mt) for q in qs]
setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa m2 #$Microtheory)',UV),A('(#$genlMt m2 m)',UV)]
setup+=[A('(#$isa %s #$Collection)'%c,UV) for c in 'book novel essay reader author shelf'.split()]+[A('(#$genls novel book)',UV),A('(#$genls essay book)',UV),A('(#$disjointWith book reader)',UV),A('(#$disjointWith novel essay)',UV),A('(#$genls author reader)',UV)]
def bp(p,a,b,extra=()):
    l=[A('(#$isa %s #$BinaryPredicate)'%p,UV),A('(#$arg1Isa %s %s)'%(p,a),UV),A('(#$arg2Isa %s %s)'%(p,b),UV)]
    return l+[A('(#$isa %s %s)'%(p,e),UV) for e in extra]
setup+=bp('wrote','author','book')+bp('read','reader','book')+bp('likes','reader','book')+bp('onshelf','book','shelf')+bp('fan','reader','author')+bp('cites','book','book',('#$TransitiveBinaryPredicate',))+bp('rival','author','author',('#$SymmetricBinaryPredicate',))+bp('pages','book','#$Integer')+bp('sequel','book','book')+bp('knows','reader','reader')
for u_,c in (('long','book'),('classic','book'),('prolific','author'),('wellread','reader'),('unread','book')): setup+=[A('(#$isa %s #$UnaryPredicate)'%u_,UV),A('(#$arg1Isa %s %s)'%(u_,c),UV)]
setup+=[A('(#$isa edfn #$UnaryFunction)',UV),A('(#$isa edfn #$ReifiableFunction)',UV),A('(#$arg1Isa edfn book)',UV),A('(#$resultIsa edfn book)',UV),A('(#$genlPreds likes read)',UV)]
step('setup',*setup)
facts=[A('(#$isa %s novel)'%b) for b in 'n1 n2 n3'.split()]+[A('(#$isa %s essay)'%b) for b in 'e1 e2'.split()]+[A('(#$isa %s author)'%a) for a in 'a1 a2 a3'.split()]+[A('(#$isa %s reader)'%r) for r in 'r1 r2 r3'.split()]+[A('(#$isa h1 shelf)'),A('(#$isa h2 shelf)')]
facts+=[A('(wrote a1 n1)'),A('(wrote a1 n2)'),A('(wrote a2 n3)'),A('(wrote a2 e1)'),A('(wrote a3 e2)'),A('(read r1 n1)'),A('(likes r1 n2)'),A('(read r2 n3)'),A('(likes r2 e1)'),A('(read r3 e2)'),A('(read a3 n1)'),
 A('(onshelf n1 h1)'),A('(onshelf n2 h1)'),A('(onshelf n3 h2)'),A('(onshelf e1 h2)'),A('(cites e1 n1)'),A('(cites e2 e1)'),A('(cites n3 e2)'),A('(rival a1 a2)'),
 A('(pages n1 300)'),A('(pages n2 700)'),A('(pages n3 120)'),A('(pages e1 40)'),A('(pages e2 900)'),A('(sequel n2 n1)'),A('(onshelf (edfn n1) h2)'),A('(pages (edfn n1) 310)'),A('(read r3 (edfn n1))'),A('(read r1 e1)','m2')]
step('facts',*facts)
rules=[A('(#$implies (#$and (read ?R ?B) (wrote ?A ?B)) (fan ?R ?A))','m',FW),
 A('(#$implies (#$and (pages ?B ?N) (#$greaterThan ?N 500)) (long ?B))','m',FW),
 A('(#$implies (#$and (fan ?R ?A) (fan ?S ?A) (#$different ?R ?S)) (knows ?R ?S))'),
 A('(#$implies (#$and (wrote ?A ?B) (wrote ?A ?C) (#$different ?B ?C)) (prolific ?A))'),
 A('(#$implies (#$and (cites ?X ?B) (cites ?Y ?B) (#$different ?X ?Y)) (classic ?B))'),
 A('(#$implies (#$and (#$isa ?B book) (#$unknownSentence (#$thereExists ?R (read ?R ?B)))) (unread ?B))'),
 A('(#$implies (#$and (read ?R ?B) (read ?R ?C) (onshelf ?B ?H) (onshelf ?C ?K) (#$different ?H ?K)) (wellread ?R))'),
 A('(#$implies (#$isa ?A author) (#$thereExists ?B (#$and (#$isa ?B essay) (wrote ?A ?B))))','m2',FW),
 A('(#$implies (sequel ?B ?C) (cites ?B ?C))','m',FW)]
step('rules',*rules)
ALL=['(fan ?R ?A)','(long ?B)','(knows ?R ?S)','(prolific ?A)','(classic ?B)','(unread ?B)','(wellread ?R)','(cites ?X ?Y)','(read ?R ?B)','(wrote ?A ?B)','(onshelf ?B ?H)','(rival ?A ?B)','(#$isa ?X book)','(pages ?B ?N)']
def allq(mt='m'):
    fs=[]
    for q in ALL: fs+=[Q(q,mt),Q(q,mt,D1)]
    return fs
step('first',*allq()); step('firstm2',*allq('m2'))
step('rename','(constant-name (cyc-rename *n1* "ClycEdNovelOne"))','(constant-name *n1*)','(constant-name (cyc-rename *a1* "ClycEdWriterOne"))','(constant-name *a1*)','(constant-p (cyc-rename *a2* "ClycEdWriterOne"))','(equal (constant-name *a2*) "ClycEdWriterOne")',*NS('(fan ?R a1)','(read ?R n1)','(pages n1 ?N)'))
step('merge','(eq *a2* (cyc-merge *a3* *a2*))','(valid-constant? *a3*)','(csetq *a3* (cyc-create-new-ephemeral "ClycEdA3"))')
step('aftermerge',*allq())
step('merge2','(eq *n3* (cyc-merge *e2* *n3*))','(csetq *e2* (cyc-create-new-ephemeral "ClycEdE2"))',*NS('(#$isa n3 novel)','(#$isa n3 essay)','(#$isa n3 book)','(pages n3 ?N)','(cites n3 ?X)','(cites ?X n3)','(wrote ?A n3)','(read ?R n3)'))
step('aftermerge2',*allq())
step('merge3','(eq *h1* (cyc-merge *h2* *h1*))','(csetq *h2* (cyc-create-new-ephemeral "ClycEdH2"))',*NS('(onshelf ?B h1)'),*N('(wellread ?R)',(D1,)),'(eq *read* (cyc-merge *likes* *read*))','(csetq *likes* (cyc-create-new-ephemeral "clycEdLikes"))',*NS('(read ?R ?B)','(#$genlPreds ?P read)'),*N('(fan ?R ?A)',(D1,)))
step('edit',U('(pages n2 700)'),A('(pages n2 70)'),*NS('(pages n2 ?N)','(long ?B)'),U('(wrote a1 n1)'),A('(wrote a1 n1)','m2'),*NS('(wrote a1 ?B)','(fan ?R a1)','(prolific ?A)'),*NS('(wrote a1 ?B)','(fan ?R a1)',mt='m2'),Q('(prolific ?A)','m2',D1),U('(rival a1 a2)'),A('(rival a1 a1)'),A('(rival a2 a3)'),*NS('(rival ?A ?B)'),U('(sequel n2 n1)'),A('(sequel n1 n2)'),*NS('(cites n1 ?X)','(cites n2 ?X)','(sequel ?A ?B)'))
step('recreate','(eq *r1* (cyc-recreate *r1*))',*NS('(read r1 ?B)','(fan r1 ?A)','(#$isa r1 ?C)'),'(eq *edfn* (cyc-recreate *edfn*))',*NS('(#$isa edfn ?C)','(read r3 ?B)','(onshelf ?B h1)','(pages ?B 310)'))
step('rewrite','(csetq *n9* (cyc-create-new-ephemeral "ClycEdN9"))',A('(#$isa n9 novel)'),A('(#$rewriteOf n9 n2)'),*NS('(pages n9 ?N)','(#$rewriteOf ?X ?Y)','(#$equals n9 n2)','(wrote ?A n9)','(read ?R n9)'))
step('final',*allq())
step('finalm2',*allq('m2'))
step('killn9','(cyc-kill *n9*)')
step('kill',*['(cyc-kill *%s*)'%v_ for v_,_ in terms])
creates=['(csetq *%s* (cyc-create-new-ephemeral "%s"))'%t for t in terms]
body=creates+steps
open(T+name+'-steps.txt','w').write('\n'.join(body)+'\n')
hdr=['(in-package :clyc)',';; The same steps as %s-server.subl, both made from %s-steps.txt. Compare the (:TAG ...) lines.'%(name,name),
'(setf *inference-debug?* nil *print-circle* nil *print-pretty* nil)',
"(defmacro pr (form) `(handler-case (print ,form) (error (e) (print (list :error ',(second form) (remove #\\Newline (princ-to-string e)))))))",
' '.join('(defvar *%s* nil)'%v for v,_ in terms)]
open(T+name+'-clyc.lisp','w').write('\n'.join(hdr+body)+'\n')
open(T+name+'-server.subl','w').write('\n'.join(l.replace('(pr ','(print ',1) if l.startswith('(pr ') else l for l in body)+'\n(halt-cyc-image)\n')
import subprocess; subprocess.run(['sed','-i',r's/^(defvar \*m\* nil)/(defvar *n9* nil) (defvar *m* nil)/',T+name+'-clyc.lisp'])

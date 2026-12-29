import re,sys
# colfnscen: collections named by function terms, in rules and inheritance.
# A reifiable and an unreifiable #$CollectionDenotingFunction; instances and
# genls of their terms; rules whose literals name such a collection;
# #$resultGenl, #$resultIsa; disjointness through the genls of a term.
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='colfnscen'
terms=[('m','ClycCsMt'),('fu','ClycCsStaffOfFn'),('fr','ClycCsWardOfFn'),('h1','ClycCsHospOne'),('h2','ClycCsHospTwo'),('pers','ClycCsPerson'),('doc','ClycCsDoctor'),('room','ClycCsRoom'),
 ('p1','ClycCsAnn'),('p2','ClycCsBob'),('p3','ClycCsCy'),('r1','ClycCsRoomOne'),('r2','ClycCsRoomTwo'),('works','clycCsWorksAt'),('paid','clycCsPaidBy'),('in','clycCsLocatedIn'),('hosp','ClycCsHospital'),('g','ClycCsPlainFn')]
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
step('setup',A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),
     *[A('(#$isa %s #$Collection)'%x,UV) for x in 'pers doc room hosp'.split()],A('(#$genls doc pers)',UV),A('(#$disjointWith pers room)',UV),
     A('(#$isa h1 hosp)',UV),A('(#$isa h2 hosp)',UV),
     A('(#$isa fu #$UnaryFunction)',UV),A('(#$arg1Isa fu hosp)',UV),A('(#$isa fu #$CollectionDenotingFunction)',UV),A('(#$resultGenl fu pers)',UV),
     A('(#$isa fr #$UnaryFunction)',UV),A('(#$isa fr #$ReifiableFunction)',UV),A('(#$arg1Isa fr hosp)',UV),A('(#$isa fr #$CollectionDenotingFunction)',UV),A('(#$resultIsa fr #$Collection)',UV),A('(#$resultGenl fr room)',UV),
     *[A('(#$isa %s #$BinaryPredicate)'%x,UV) for x in 'works paid in'.split()],*[A('(#$arg%dIsa %s #$Thing)'%(n,x),UV) for x in 'works paid in'.split() for n in (1,2)],
     *[A('(#$isa %s #$Individual)'%x,UV) for x in 'p1 p2 p3 r1 r2'.split()])
# what the terms are, before any instance
step('kinds',Q('(#$isa (fu h1) #$Collection)'),Q('(#$isa (fr h1) #$Collection)'),Q('(#$genls (fu h1) pers)'),Q('(#$genls (fr h1) room)'),Q('(#$genls (fu h1) ?C)'),Q('(#$genls (fr h1) ?C)'),Q('(#$disjointWith (fu h1) room)'),Q('(#$disjointWith (fr h1) pers)'),Q('(#$disjointWith (fu h1) (fr h1))'))
# instances stated
step('inst',A('(#$isa p1 (fu h1))'),A('(#$isa p2 (fu h1))'),A('(#$isa p3 (fu h2))'),A('(#$isa r1 (fr h1))'),A('(#$isa r2 (fr h2))'),
     Q('(#$isa ?X (fu h1))'),Q('(#$isa ?X (fr h1))'),Q('(#$isa p1 (fu h1))'),Q('(#$isa p1 (fu h2))'),Q('(#$isa r1 (fr h1))'),Q('(#$isa p1 pers)'),Q('(#$isa r1 room)'),Q('(#$isa ?X pers)'),Q('(#$isa ?X room)'))
step('inst-names',QA('(#$isa p1 ?C)'),QA('(#$isa r1 ?C)'),QA('(#$isa (fu h1) ?C)'),QA('(#$genls (fu h1) ?C)'))
step('plain',A('(#$isa g #$UnaryFunction)',UV),A('(#$arg1Isa g hosp)',UV),A('(#$isa p3 (g h1))'),Q('(#$isa p3 (g h1))'),Q('(#$isa ?X (g h1))'),A('(#$genls (g h1) pers)'),Q('(#$isa (g h1) #$Collection)'),Q('(#$isa p3 pers)'),Q('(#$genls (g h1) ?C)'))
step('inst-open',Q('(#$isa p1 ?C)'),Q('(#$isa r1 ?C)'),Q('(#$isa p1 (fu ?H))'),Q('(#$isa ?X (fu ?H))'),Q('(#$isa r1 (fr ?H))'),Q('(#$isa ?X (fr ?H))'),Q('(#$and (#$isa ?H hosp) (#$isa ?X (fu ?H)))'),Q('(#$and (#$isa ?H hosp) (#$isa ?X (fr ?H)))'))
# refused by disjointness
step('refuse',A('(#$isa r1 (fu h1))'),A('(#$isa p1 (fr h1))'),A('(#$isa p1 room)'),A('(#$genls (fu h2) room)'),A('(#$genls (fr h2) pers)'),Q('(#$isa r1 (fu h1))'),Q('(#$isa p1 (fr h1))'))
# backward rules that name the collections
step('rules',A('(#$implies (#$isa ?X (fu ?H)) (works ?X ?H))'),A('(#$implies (#$isa ?X (fr ?H)) (in ?X ?H))'),A('(#$implies (#$and (works ?X ?H) (#$isa ?X doc)) (paid ?X ?H))'),
     QT('(works p1 h1)'),QT('(works ?X h1)'),QT('(works ?X ?H)'),QT('(works p3 ?H)'),QT('(in r1 h1)'),QT('(in ?X ?H)'),QT('(paid ?X ?H)'),A('(#$isa p2 doc)'),QT('(paid ?X ?H)'),QT('(paid p2 h1)'))
# a rule that concludes membership, forward and backward
step('conclude',A('(#$implies (paid ?X ?H) (#$isa ?X (fu ?H)))','m',FW),A('(paid p3 h1)'),Q('(#$isa p3 (fu h1))'),Q('(#$isa ?X (fu h1))'),QT('(works p3 h1)'),QT('(works p3 ?H)'),
     A('(#$implies (in ?X ?H) (#$isa ?X (fr ?H)))','m',FW),A('(in r2 h1)'),Q('(#$isa r2 (fr h1))'),Q('(#$isa ?X (fr h1))'),Q('(#$isa r2 ?C)'))
# genls of a term asserted, and what follows
step('genls',A('(#$genls (fu h2) (fu h1))'),Q('(#$genls (fu h2) (fu h1))'),Q('(#$isa p3 (fu h1))'),Q('(#$genls (fu h2) ?C)'),Q('(#$genls ?C (fu h1))'),A('(#$genls (fr h2) (fr h1))'),Q('(#$genls (fr h2) (fr h1))'),Q('(#$isa r2 (fr h1))'),Q('(#$isa ?X (fr h1))'),Q('(#$genls ?C (fr h1))'),QT('(works p3 h1)'))
step('genls-off',U('(#$genls (fu h2) (fu h1))'),Q('(#$genls (fu h2) (fu h1))'),U('(#$genls (fr h2) (fr h1))'),Q('(#$genls (fr h2) (fr h1))'),Q('(#$isa ?X (fr h1))'),U('(paid p3 h1)'),Q('(#$isa p3 (fu h1))'),QT('(works p3 h1)'),U('(in r2 h1)'),Q('(#$isa r2 (fr h1))'))
# instances removed
step('inst-off',U('(#$isa p1 (fu h1))'),Q('(#$isa p1 (fu h1))'),Q('(#$isa ?X (fu h1))'),QT('(works p1 h1)'),Q('(#$isa p1 pers)'),U('(#$isa r1 (fr h1))'),Q('(#$isa r1 (fr h1))'),Q('(#$isa r1 room)'),QT('(in ?X ?H)'))
# the function stops denoting collections
step('fn-off',U('(#$isa fu #$CollectionDenotingFunction)',UV),Q('(#$isa (fu h1) #$Collection)'),Q('(#$isa p2 (fu h1))'),Q('(#$isa ?X (fu h1))'),A('(#$isa p1 (fu h1))'),QT('(works ?X h1)'))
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

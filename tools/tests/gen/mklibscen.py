import re,sys
# libscen: a lending library. Backward rules with arithmetic in the
# antecedent, a ternary conclusion, an exception for a collection, negation
# by failure over an existential, a counted existential, a symmetric and
# transitive predicate, spec predicates, joins of three literals; asked open
# and closed at depths 0 to 3, then again after facts change.
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='libscen'
terms=[('m','ClycLbMt'),('bk','ClycLbBook'),('mb','ClycLbMember'),('st','ClycLbStaff'),('au','ClycLbAuthor'),
       ('bor','clycLbBorrowed'),('res','clycLbReserved'),('int','clycLbInterestedIn'),('aut','clycLbAuthorOf'),('ser','clycLbSameSeries'),('ovd','clycLbOverdueDays'),
       ('owes','clycLbOwes'),('good','clycLbGoodStanding'),('rd','clycLbReads'),('fan','clycLbFanOf'),('rec','clycLbRecommended'),
       ('ann','ClycLbAnn'),('bob','ClycLbBob'),('cy','ClycLbCy'),('b1','ClycLbBookOne'),('b2','ClycLbBookTwo'),('b3','ClycLbBookThree'),('b4','ClycLbBookFour'),('x1','ClycLbAuthorX'),('y1','ClycLbAuthorY')]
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
def P(d): return '(:max-transformation-depth %d :max-time 30)'%d
def QD(s,*ds): return ' '.join(QA(s,'m',P(d)) if d else QA(s) for d in ds)
def CD(s,*ds): return ' '.join(Q(s,'m',P(d)) if d else Q(s) for d in ds)
bins='bor res int aut ser ovd rd fan rec'.split()
step('setup',A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),*[A('(#$isa %s #$Collection)'%x,UV) for x in 'bk mb st au'.split()],A('(#$genls st mb)',UV),
     *[A('(#$isa %s #$BinaryPredicate)'%x,UV) for x in bins],*[A('(#$arg%dIsa %s #$Thing)'%(n,x),UV) for x in bins for n in (1,2)],
     A('(#$isa owes #$TernaryPredicate)',UV),*[A('(#$arg%dIsa owes #$Thing)'%n,UV) for n in (1,2,3)],A('(#$isa good #$UnaryPredicate)',UV),A('(#$arg1Isa good #$Thing)',UV),
     A('(#$genlPreds bor int)',UV),A('(#$genlPreds res int)',UV),A('(#$isa ser #$SymmetricBinaryPredicate)',UV),A('(#$isa ser #$TransitiveBinaryPredicate)',UV))
step('facts',*[A('(#$isa %s #$Individual)'%x,UV) for x in 'ann bob cy b1 b2 b3 b4 x1 y1'.split()],A('(#$isa ann mb)'),A('(#$isa bob mb)'),A('(#$isa cy st)'),
     *[A('(#$isa %s bk)'%x) for x in 'b1 b2 b3 b4'.split()],A('(#$isa x1 au)'),A('(#$isa y1 au)'),
     A('(aut b1 x1)'),A('(aut b2 x1)'),A('(aut b3 y1)'),A('(aut b4 y1)'),A('(ser b1 b2)'),A('(ser b2 b3)'),
     A('(bor ann b1)'),A('(bor ann b2)'),A('(bor bob b3)'),A('(res bob b1)'),A('(bor cy b4)'),A('(ovd b1 3)'),A('(ovd b4 10)'))
step('rules',A('(#$implies (#$and (bor ?M ?B) (ovd ?B ?D) (#$evaluate ?F (#$TimesFn ?D 2))) (owes ?M ?B ?F))'),
     A('(#$exceptWhen (#$isa ?M st) (#$implies (#$and (bor ?M ?B) (ovd ?B ?D) (#$evaluate ?F (#$TimesFn ?D 2))) (owes ?M ?B ?F)))'),
     A('(#$implies (#$and (#$isa ?M mb) (#$unknownSentence (#$thereExists ?B (#$thereExists ?F (owes ?M ?B ?F))))) (good ?M))'),
     A('(#$implies (#$and (bor ?M ?B) (aut ?B ?A)) (rd ?M ?A))'),
     A('(#$implies (#$and (#$isa ?M mb) (#$isa ?A au) (#$thereExistAtLeast 2 ?B (#$and (bor ?M ?B) (aut ?B ?A)))) (fan ?M ?A))'),
     A('(#$implies (#$and (int ?M ?B) (ser ?B ?C) (#$unknownSentence (bor ?M ?C))) (rec ?M ?C))'))
step('owes',QD('(owes ?M ?B ?F)',0,1,2),QD('(owes ann ?B ?F)',1),CD('(owes ann b1 6)',1),CD('(owes ann b1 7)',1),CD('(owes cy b4 20)',1),QD('(owes cy ?B ?F)',1))
step('good',QD('(good ?M)',1,2),CD('(good ann)',2),CD('(good bob)',1,2),CD('(good cy)',2),CD('(#$not (good ann))',2))
step('reads',QD('(rd ?M ?A)',1),QD('(rd ann ?A)',1),CD('(rd bob y1)',1),CD('(rd bob x1)',1),QD('(#$and (rd ?M ?A) (#$isa ?M st))',1))
step('fan',QD('(fan ?M ?A)',1),CD('(fan ann x1)',1),CD('(fan bob y1)',1),QD('(fan ann ?A)',1))
step('series',QD('(ser b1 ?X)'),QD('(ser ?X b3)'),CD('(ser b3 b1)'),CD('(ser b1 b4)'))
step('recommend',QD('(rec ?M ?C)',1),QD('(rec bob ?C)',1),QD('(rec ann ?C)',1),CD('(rec ann b3)',1),CD('(rec ann b2)',1),QD('(int ?M ?B)'),QD('(int bob ?B)'))
step('joins',QD('(#$and (rd ?M ?A) (fan ?M ?A))',1),QD('(#$and (good ?M) (rd ?M ?A))',2),QD('(#$and (owes ?M ?B ?F) (#$greaterThan ?F 5))',1),QD('(#$and (rec ?M ?C) (aut ?C ?A))',1),QD('(#$and (bor ?M ?B) (#$unknownSentence (ovd ?B ?D)))'))
step('change',A('(ovd b3 1)'),QD('(owes ?M ?B ?F)',1),QD('(good ?M)',2),U('(bor ann b1)'),QD('(owes ?M ?B ?F)',1),QD('(good ?M)',2),QD('(fan ?M ?A)',1),QD('(rec ?M ?C)',1),A('(bor bob b4)'),QD('(fan ?M ?A)',1),A('(#$isa bob st)'),QD('(owes ?M ?B ?F)',1),QD('(good ?M)',2))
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

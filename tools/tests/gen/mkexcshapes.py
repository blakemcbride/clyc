import re,sys
# excshapes: the same shapes as pragfam for #$exceptWhen (and #$exceptFor):
# pragfam: #$pragmaticRequirement on backward and forward rules: a single
# condition, a conjunction, a disjunction, a negation, #$unknownSentence, a
# condition on a variable of the conclusion only, two requirements on one
# rule, a requirement added after the conclusions were drawn and taken away
# again.
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='excshapes'
terms=[('m','ClycXsMt'),('p','clycXsP'),('t1','clycXsT'),('w','clycXsW'),('r','clycXsR')]+[('q%d'%i,'clycXsQ%d'%i) for i in range(1,13)]+[('col','ClycXsCol'),('col2','ClycXsColTwo')]+[('s%d'%i,'clycXsS%d'%i) for i in range(1,5)]+[(x,'ClycXs'+x.upper()) for x in 'a b c d e1'.split()]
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
D1='(:max-transformation-depth 1 :max-time 20)'
FW='(:direction :forward)'
uns=['p','t1','w']+['q%d'%i for i in range(1,13)]+['s%d'%i for i in range(1,5)]
def RULE(n,body='(p ?X)'): return '(#$implies %s (q%d ?X))'%(body,n)
def FRULE(n): return '(#$implies (p ?X) (s%d ?X))'%n
conds={1:'(t1 ?X)',2:'(#$and (t1 ?X) (w ?X))',3:'(#$or (t1 ?X) (w ?X))',4:'(#$not (t1 ?X))',5:'(#$unknownSentence (t1 ?X))',6:'(r ?X ?Y)',7:'(#$different ?X a)'}
step('setup',A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),*[A('(#$isa %s #$UnaryPredicate)'%x,UV) for x in uns],*[A('(#$arg1Isa %s #$Thing)'%x,UV) for x in uns],A('(#$isa r #$BinaryPredicate)',UV),A('(#$arg1Isa r #$Thing)',UV),A('(#$arg2Isa r #$Thing)',UV),
     *[A('(#$isa %s #$Individual)'%x,UV) for x in 'a b c d e1'.split()],*[A('(p %s)'%x) for x in 'a b c d'.split()],A('(t1 a)'),A('(t1 b)'),A('(w a)'),A('(w c)'),A('(r b c)'),A('(#$not (t1 d))'))
step('rules',*[A(RULE(n)) for n in range(1,9)],*[QA('(q%d ?X)'%n,'m',D1) for n in range(1,9)])
for n,c in conds.items(): step('req%d'%n,A('(#$exceptWhen %s %s)'%(c,RULE(n))),QA('(q%d ?X)'%n,'m',D1),Q('(q%d a)'%n,'m',D1),Q('(q%d d)'%n,'m',D1))
step('more-setup',A('(#$isa col #$Collection)',UV),A('(#$isa col2 #$Collection)',UV),A('(#$disjointWith col col2)',UV),A('(#$isa a col)',UV),A('(#$isa b col2)',UV),*[A(RULE(n)) for n in range(9,13)])
conds2={9:'(#$not (#$isa ?X col))',10:'(#$not (#$assertedSentence (t1 ?X)))',11:'(#$not (#$equals ?X a))',12:'(#$and (t1 ?X) (#$not (w ?X)))'}
for n,c in conds2.items(): step('req%d'%n,A('(#$exceptWhen %s %s)'%(c,RULE(n))),QA('(q%d ?X)'%n,'m',D1),Q('(q%d a)'%n,'m',D1),Q('(q%d d)'%n,'m',D1))
step('two-reqs',A('(#$exceptWhen (t1 ?X) %s)'%RULE(8)),A('(#$exceptWhen (w ?X) %s)'%RULE(8)),QA('(q8 ?X)','m',D1))
step('unassert-req',U('(#$exceptWhen (t1 ?X) %s)'%RULE(1)),QA('(q1 ?X)','m',D1),U('(#$exceptWhen (w ?X) %s)'%RULE(8)),QA('(q8 ?X)','m',D1))
step('forward',A(FRULE(1),'m',FW),QA('(s1 ?X)'),A('(#$exceptWhen (t1 ?X) %s)'%FRULE(1)),QA('(s1 ?X)'),A('(p e1)'),QA('(s1 ?X)'),A('(t1 e1)'),QA('(s1 ?X)'),U('(p e1)'),A('(p e1)'),QA('(s1 ?X)'))
step('forward-first',A(FRULE(2),'m','(:direction :backward)'),A('(#$exceptWhen (#$or (t1 ?X) (w ?X)) %s)'%FRULE(2)),QA('(s2 ?X)','m',D1),A(FRULE(3),'m',FW),A('(#$exceptWhen (#$and (t1 ?X) (w ?X)) %s)'%FRULE(3)),QA('(s3 ?X)'),U('(p a)'),A('(p a)'),U('(p b)'),A('(p b)'),QA('(s3 ?X)'),
     A(FRULE(4),'m',FW),A('(#$exceptWhen (#$unknownSentence (t1 ?X)) %s)'%FRULE(4)),U('(p c)'),A('(p c)'),U('(p a)'),A('(p a)'),QA('(s4 ?X)'))
step('except-for',A('(#$implies (p ?X) (w ?X))'),A('(#$exceptFor a (#$implies (p ?X) (w ?X)))'),A('(#$exceptFor d (#$implies (p ?X) (w ?X)))'),QA('(w ?X)','m',D1),U('(#$exceptFor a (#$implies (p ?X) (w ?X)))'),QA('(w ?X)','m',D1),A('(#$exceptFor e1 (#$implies (r ?X ?Y) (t1 ?Y)))'),A('(#$implies (r ?X ?Y) (t1 ?Y))'),A('(#$exceptFor c (#$implies (r ?X ?Y) (t1 ?Y)))'),QA('(t1 ?X)','m',D1))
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

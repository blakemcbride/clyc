import re,sys
# transgate: the two other switches on rule use: a rule whose conclusion has
# a variable for its predicate (:allow-unbound-predicate-transformation?),
# and a rule that concludes an evaluatable predicate
# (:allow-evaluatable-predicate-transformation?).
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='transgate'
terms=[('m','ClycTgMt'),('ty','ClycTgPredType'),('r','clycTgR'),('r2','clycTgRtwo'),('q','clycTgQ'),('s','clycTgS'),('n','clycTgN'),('a','ClycTgA'),('b','ClycTgB'),('c','ClycTgC')]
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


def P(extra): return '(:max-transformation-depth 1 :max-time 20%s)'%extra
TD=P(''); UB=P(' :allow-unbound-predicate-transformation? t'); EV=P(' :allow-evaluatable-predicate-transformation? t'); HL=P(' :allow-hl-predicate-transformation? t')
def Q3(s,sw): return ' '.join([Q(s),Q(s,'m',TD),Q(s,'m',sw)])
step('setup',A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa ty #$Collection)',UV),A('(#$genls ty #$BinaryPredicate)',UV),
     *[A('(#$isa %s #$BinaryPredicate)'%x,UV) for x in 'r r2 q s n'.split()],*[A('(#$arg%dIsa %s #$Thing)'%(k,x),UV) for x in 'r r2 q s n'.split() for k in (1,2)],
     A('(#$isa r ty)',UV),*[A('(#$isa %s #$Individual)'%x,UV) for x in 'a b c'.split()],A('(q a b)'),A('(q b c)'),A('(n a 3)'),A('(n b 7)'))
# a rule that concludes a sentence with a variable for the predicate
step('unbound',A('(#$implies (#$and (#$isa ?P ty) (q ?X ?Y)) (?P ?X ?Y))'),Q3('(r a b)',UB),Q3('(r a ?Y)',UB),Q3('(r ?X ?Y)',UB),Q3('(r2 a b)',UB),Q('(r a b)','m',HL),Q('(r a b)','m',EV))
step('unbound-more',A('(#$isa r2 ty)',UV),Q3('(r2 a b)',UB),Q3('(r2 ?X ?Y)',UB),Q('(?P a b)','m',TD),Q('(?P a b)','m',UB))
# a rule that concludes an evaluatable predicate
step('evaluatable',A('(#$implies (s ?X ?Y) (#$different ?X ?Y))'),A('(s a a)'),Q3('(#$different a a)',EV),Q('(#$different a b)'),Q('(#$different a b)','m',EV),
     A('(#$implies (#$and (n ?X ?K) (n ?Y ?L) (s ?X ?Y)) (#$greaterThan ?K ?L))'),A('(s a b)'),Q3('(#$greaterThan 3 7)',EV),Q('(#$greaterThan 7 3)','m',EV),Q('(#$greaterThan 3 7)','m',UB),Q('(#$greaterThan 3 7)','m',HL))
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

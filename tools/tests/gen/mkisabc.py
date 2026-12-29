import re,sys
# isabc: backward rules that conclude #$isa and #$genls. By default the
# engine does not use a rule for an HL predicate; it does with
# :allow-hl-predicate-transformation?, and for a collection marked
# #$collectionBackchainEncouraged or #$collectionBackchainRequired.
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='isabc'
terms=[('m','ClycIbMt'),('p','clycIbP'),('q','clycIbQ'),('c1','ClycIbColOne'),('c2','ClycIbColTwo'),('c3','ClycIbColThree'),('c4','ClycIbColFour'),('sb','ClycIbSub'),('a','ClycIbA'),('b','ClycIbB'),('d','ClycIbD')]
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


TD='(:max-transformation-depth 1 :max-time 20)'
TD2='(:max-transformation-depth 2 :max-time 20)'
HL='(:max-transformation-depth 1 :allow-hl-predicate-transformation? t :max-time 20)'
HL2='(:max-transformation-depth 2 :allow-hl-predicate-transformation? t :max-time 20)'
def QA(s,mt='m',props=''): return '(names (new-cyc-query %s %s%s))'%(S(s),emit(mt),' (quote %s)'%props if props else '')
def Q4(s): return ' '.join([Q(s),Q(s,'m',TD),Q(s,'m',HL),Q(s,'m',HL2)])
step('setup',A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa p #$UnaryPredicate)',UV),A('(#$arg1Isa p #$Thing)',UV),A('(#$isa q #$BinaryPredicate)',UV),A('(#$arg1Isa q #$Thing)',UV),A('(#$arg2Isa q #$Thing)',UV),
     *[A('(#$isa %s #$Collection)'%x,UV) for x in 'c1 c2 c3 c4 sb'.split()],*[A('(#$isa %s #$Individual)'%x,UV) for x in 'a b d'.split()],A('(p a)'),A('(p b)'),A('(q a d)'),A('(#$isa d c2)'))
# a backward rule that concludes isa
step('isa-rule',A('(#$implies (p ?X) (#$isa ?X c1))'),Q4('(#$isa a c1)'),Q('(#$isa ?X c1)'),Q('(#$isa ?X c1)','m',TD),Q('(#$isa ?X c1)','m',HL),Q('(#$isa a ?C)'),Q('(#$isa a ?C)','m',TD),Q4('(#$isa d c1)'))
# through genls above the concluded collection, and a second rule from it
step('isa-up',A('(#$genls c1 c3)',UV),Q4('(#$isa a c3)'),Q('(#$isa ?X c3)'),Q('(#$isa ?X c3)','m',TD),Q('(#$isa ?X c3)','m',HL),A('(#$implies (#$isa ?X c3) (q ?X ?X))'),Q('(q a a)','m',TD),Q('(q a a)','m',TD2),Q('(q a a)','m',HL2),Q('(q ?X ?X)','m',HL2))
# a rule that concludes genls
step('genls-rule',A('(#$implies (#$isa ?C c4) (#$genls ?C c2))'),A('(#$isa sb c4)'),Q4('(#$genls sb c2)'),Q4('(#$genls ?C c2)'),Q('(#$genls sb ?C)'),Q('(#$genls sb ?C)','m',TD))
# the collection marked for backchaining
step('encouraged',A('(#$collectionBackchainEncouraged c1)',UV),Q('(#$isa a c1)'),Q('(#$isa a c1)','m',TD),Q('(#$isa ?X c1)','m',TD),Q('(#$isa a c3)','m',TD),Q('(#$isa a ?C)','m',TD),U('(#$collectionBackchainEncouraged c1)',UV),Q('(#$isa a c1)','m',TD))
step('required',A('(#$collectionBackchainRequired c1)',UV),Q('(#$isa a c1)'),Q('(#$isa a c1)','m',TD),Q('(#$isa ?X c1)','m',TD),A('(#$isa d c1)'),Q('(#$isa d c1)'),Q('(#$isa ?X c1)'),Q('(#$isa ?X c1)','m',TD),U('(#$collectionBackchainRequired c1)',UV),Q('(#$isa ?X c1)'))
step('genls-req',A('(#$collectionGenlsBackchainRequired c2)',UV),Q('(#$genls sb c2)'),Q('(#$genls sb c2)','m',TD),Q('(#$genls ?C c2)','m',TD),A('(#$genls c4 c2)',UV),Q('(#$genls c4 c2)'),Q('(#$genls c4 c2)','m',TD),U('(#$collectionGenlsBackchainRequired c2)',UV),Q('(#$genls c4 c2)'),U('(#$genls c4 c2)',UV))
step('preds',A('(#$backchainRequired #$isa)','m'),Q('(#$isa a c1)','m',TD),U('(#$backchainRequired #$isa)','m'),A('(#$collectionIsaBackchainEncouraged c1)',UV),Q('(#$isa a c1)','m',TD),Q('(#$isa ?X c1)','m',TD),U('(#$collectionIsaBackchainEncouraged c1)',UV),A('(#$collectionGenlsBackchainEncouraged c2)',UV),Q('(#$genls sb c2)','m',TD),Q('(#$genls ?C c2)','m',TD))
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

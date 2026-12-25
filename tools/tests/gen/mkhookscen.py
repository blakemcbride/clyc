import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='hookscen'
terms=[('m','ClycHsMt')]+[('i%d'%k,'ClycHsItem%d'%k) for k in range(1,5)]+[('p%d'%k,'clycHsPred%d'%k) for k in range(1,6)]+[('q1','clycHsQ1')]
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
    if x.startswith('`'): return '(quote %s)'%x[1:]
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



setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV)]+[A('(#$isa i%d #$Individual)'%k,UV) for k in range(1,5)]
for p_ in ['p%d'%k for k in range(1,6)]+['q1']: setup+=[A('(#$isa %s #$BinaryPredicate)'%p_,UV),A('(#$arg1Isa %s #$Thing)'%p_,UV),A('(#$arg2Isa %s #$Thing)'%p_,UV)]
step('setup',*setup)
NN='(list *clyc-hs-n* (length (remove-duplicates *clyc-hs-r*)))'
step('def','(progn (defparameter *clyc-hs-n* 0) T)',
 '(progn (define-after-adding clyc-hs-add (argument assertion) (csetq *clyc-hs-n* (+ *clyc-hs-n* 1)) (ret nil)) (cand (fboundp (quote clyc-hs-add)) T))',
 '(progn (defparameter *clyc-hs-r* nil) (define-after-removing clyc-hs-rem (argument assertion) (csetq *clyc-hs-r* (cons (fif (fboundp (quote assertion-id)) (assertion-id assertion) 0) *clyc-hs-r*)) (ret nil)) T)',
 '(progn (define-rule-after-adding clyc-hs-rule (argument assertion) (csetq *clyc-hs-n* (+ *clyc-hs-n* 10000)) (ret nil)) T)',
 '(progn (define-after-adding clyc-hs-copy (argument assertion) (cyc-assert (list *p2* (gaf-arg2 assertion) (gaf-arg1 assertion)) *m*) (ret nil)) T)',
 '(progn (define-after-adding clyc-hs-err (argument assertion) (error "Clyc hook error") (ret nil)) T)')
step('reg',A('(#$afterAdding p1 (#$SubLQuoteFn `clyc-hs-add))',UV),A('(#$afterRemoving p1 (#$SubLQuoteFn `clyc-hs-rem))',UV),NN)
step('use',A('(p1 i1 i2)'),NN,A('(p1 i1 i3)'),NN,A('(p1 i1 i2)'),NN,U('(p1 i1 i2)'),NN,U('(p1 i1 i4)'),NN,A('(p1 i1 i2)','#$BaseKB'),NN,A('(#$not (p1 i2 i1))'),NN)
step('fwd',A('(#$implies (q1 ?X ?Y) (p1 ?X ?Y))','m',FW),NN,A('(q1 i2 i3)'),NN,Q('(p1 i2 i3)'),U('(q1 i2 i3)'),NN,Q('(p1 i2 i3)'))
step('genl',A('(#$genlPreds p3 p1)',UV),A('(p3 i3 i4)'),NN,U('(p3 i3 i4)'),NN,A('(#$genlInverse p5 p1)',UV),A('(p5 i4 i4)'),NN)
step('copy',A('(#$afterAdding p4 (#$SubLQuoteFn `clyc-hs-copy))',UV),A('(p4 i1 i2)'),Q('(p2 i2 i1)'),Q('(p2 ?X ?Y)'),U('(p4 i1 i2)'),Q('(p2 i2 i1)'),A('(p4 i3 i4)','#$BaseKB'),Q('(p2 ?X ?Y)'),Q('(p2 ?X ?Y)','#$BaseKB'))
step('rule',A('(#$ruleAfterAdding p1 (#$SubLQuoteFn `clyc-hs-rule))',UV),NN,A('(#$implies (p1 ?X ?Y) (q1 ?Y ?X))'),NN,A('(#$implies (q1 ?X ?Y) (p4 ?Y ?X))'),NN,A('(p1 i4 i1)'),NN)
step('err',A('(#$afterAdding q1 (#$SubLQuoteFn `clyc-hs-err))',UV),A('(q1 i1 i1)'),Q('(q1 i1 i1)'),A('(#$afterAdding p5 (#$SubLQuoteFn `clyc-hs-nosuch))',UV),A('(p5 i1 i1)'),Q('(p5 i1 i1)'),NN)
step('raw','(length *clyc-hs-r*)')
step('unreg',U('(#$afterAdding p1 (#$SubLQuoteFn `clyc-hs-add))',UV),A('(p1 i2 i2)'),NN,U('(p1 i2 i2)'),NN,'(cyc-kill *i1*)',NN,'(csetq *i1* (cyc-create-new-ephemeral "ClycHsItem1"))')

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

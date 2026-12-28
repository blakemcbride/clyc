# idxcnt: the index counts of every new term (num-index, the num-...-index
# functions, the length of all-term-assertions, num-gaf-arg-index by place)
# after the twenty facts and all the rule kinds of mkelrt.py set 1 are in,
# after ten more rules, after two unasserts and after a kill.
import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='idxcnt'
src=open(T+'gen/mkelrt.py').read()
ns={}
exec(src.split("FOUND=")[0].replace("SET=sys.argv[1] if len(sys.argv)>1 else '1'","SET='1'").replace("import re,sys","import re"),ns)
E=ns['E']; terms=[(v,n.replace('ClycEr','ClycIx').replace('clycEr','clycIx')) for v,n in ns['terms']]+[('d','ClycIxD')]
K1=[k for k in ns['KINDS'] if '?' in k]
UV='#$UniversalVocabularyMt'
def C(f,*args): return "(callf (quote %s) (list %s))"%(f,' '.join(args))
body=['(csetq *%s* (cyc-create-new-ephemeral "%s"))'%t for t in terms]
def step(tag,*forms): body.append('(pr (list :%s %s))'%(tag,' '.join(forms)))
def A(s,mt='*m*'): return C('cyc-assert',E(s),mt)
setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa c1 #$Collection)',UV),A('(#$isa c2 #$Collection)',UV),A('(#$genls c2 c1)',UV)]
for p in 'p q r sym'.split(): setup+=[A('(#$isa %s #$BinaryPredicate)'%p,UV)]
for p in 's u v'.split(): setup+=[A('(#$isa %s #$UnaryPredicate)'%p,UV)]
setup+=[A('(#$isa sym #$SymmetricBinaryPredicate)',UV),A('(#$isa f #$UnaryFunction)',UV),A('(#$isa f #$ReifiableFunction)',UV),A('(#$resultIsa f c1)',UV)]
step('setup',*setup)
FACTS=['(#$isa a c1)','(#$isa b c1)','(#$isa c c2)','(#$isa d #$Individual)','(s a)','(s b)','(u b)','(u c)','(v c)','(p a b)','(p b c)','(p c c)','(q a b)','(q b c)','(q a 7)','(r a c)','(p a 3)','(q (f a) b)','(#$not (s d))','(#$not (p d a))']
step('facts',*[A(x) for x in FACTS])
FNS=['all-term-assertions','num-index','num-predicate-rule-index','num-function-rule-index','num-isa-rule-index','num-genls-rule-index','num-other-index','num-predicate-extent-index','num-nart-arg-index','num-mt-index',
     'num-decontextualized-ist-predicate-rule-index','num-exception-rule-index','num-pragma-rule-index','num-function-extent-index','num-genl-mt-rule-index']
def counts(tag):
    for v in 'a b c d c1 c2 p q r s u v f sym m'.split():
        step('%s-%s'%(tag,v),*(["(cnt (quote %s) (list *%s*))"%(fn,v) for fn in FNS]+["(cnt (quote num-gaf-arg-index) (list *%s* %d))"%(v,n) for n in (1,2)]))
counts('n0')
step('rules',*[A(k) for k in K1])
counts('n1')
MORE=['(#$implies (s ?X) (q (f ?X) ?X))','(#$implies (q (f ?X) ?Y) (v ?X))','(p a (f b))','(#$implies (p ?X b) (#$isa ?X c2))','(#$genlPreds q r)','(#$comment a "about a")','(#$implies (#$genls ?C c1) (s ?C))',
      '(#$implies (#$and (#$isa ?X c1) (#$genlMt ?M m)) (#$ist ?M (u ?X)))','(#$exceptFor a (#$implies (s ?X) (#$or (u ?X) (v ?X))))','(#$salientAssertions a (#$ist m (#$isa a c1)))']
step('more',*[A(k) for k in MORE])
counts('n2')
step('un',C('cyc-unassert',E(K1[0]),'*m*'),C('cyc-unassert',E(MORE[0]),'*m*'),C('cyc-unassert',E('(p a b)'),'*m*'),C('cyc-unassert',E('(#$isa a c1)'),'*m*'))
counts('n3')
step('killb',C('cyc-kill','*b*'),C('cyc-kill','*f*'))
for v in 'a c d c1 c2 p q r s u v sym m'.split():
    step('n4-%s'%v,*(["(cnt (quote %s) (list *%s*))"%(fn,v) for fn in FNS]+["(cnt (quote num-gaf-arg-index) (list *%s* %d))"%(v,n) for n in (1,2)]))
step('kill',*[C('cyc-kill','*%s*'%v) for v,_ in reversed(terms) if v not in ('b','f')])
open(T+name+'-steps.txt','w').write('\n'.join(body)+'\n')
vars_=[v for v,_ in terms]
hdr=['(in-package :clyc)',';; The same steps as %s-server.subl, both made from %s-steps.txt. Compare the (:TAG ...) lines.'%(name,name),
'(setf *inference-debug?* nil *print-circle* nil *print-pretty* nil)',
"(defmacro pr (form) `(handler-case (print ,form) (error (e) (print (list :error ',(second form) (remove #\\Newline (princ-to-string e)))))))",
' '.join('(defvar *%s* nil)'%v for v in vars_),
"(defun callf (f args) (if (fboundp f) (multiple-value-bind (v e) (ignore-errors (apply f args)) (if (and (null v) (typep e 'condition)) :error (if (or (constant-p v) (assertion-p v) (nart-p v)) :object v))) :undefined))",
"(defun cnt (f args) (let ((r (callf f args))) (if (listp r) (length r) r)))"]
open(T+name+'-clyc.lisp','w').write('\n'.join(hdr+body)+'\n')
sub=["(define callf (f args) (clet ((msg nil) (v nil)) (pif (fboundp f) (progn (catch-error-message (msg) (csetq v (apply f args))) (ret (fif msg :error (fif (cor (constant-p v) (assertion-p v) (nart-p v)) :object v)))) (ret :undefined))))",
"(define cnt (f args) (clet ((r (callf f args))) (ret (fif (listp r) (length r) r))))"]
def srv(l): return l.replace('(pr ','(print ',1) if l.startswith('(pr ') else l
open(T+name+'-server.subl','w').write('\n'.join(sub+[srv(l) for l in body])+'\n(halt-cyc-image)\n')
print(len(body))

# kq / kq2: every sentence kind of mkelrt.py asked as a question over the
# twenty facts of mkrkq.py, at depth 0 and 1: the number of answers and the
# halt reason. kq2 has one rule in force for each of the six predicates.
import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
MODE=sys.argv[1] if len(sys.argv)>1 else 'kq'
name=MODE
src=open(T+'gen/mkelrt.py').read()
ns={}
exec(src.split("FOUND=")[0].replace("SET=sys.argv[1] if len(sys.argv)>1 else '1'","SET='1'").replace("import re,sys","import re"),ns)
E=ns['E']; terms=[(v,n.replace('ClycEr','ClycKq').replace('clycEr','clycKq')) for v,n in ns['terms']]+[('d','ClycKqD')]
KINDS=ns['KINDS']+ns['KINDS2']+[k for k in ns['KINDS3'] if '?' in k]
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
if MODE=='kq2':
    step('rules',*[A(x) for x in ['(#$implies (p ?X ?Y) (r ?X ?Y))','(#$implies (#$and (s ?X) (u ?X)) (v ?X))','(#$implies (q ?X ?Y) (s ?X))','(#$implies (r ?X ?Y) (u ?Y))','(#$implies (v ?X) (q ?X ?X))','(#$implies (#$isa ?X c2) (p ?X ?X))']])
def N(q,d): return "(clet ((r (callf (quote new-cyc-query) (list %s *m* (quote (:max-transformation-depth %d :max-time 20)))))) (fif (listp r) (length r) r))"%(E(q),d)
def H(q,d): return "(clet ((r (callf (quote multiple-value-list) (list (new-cyc-query %s *m* (quote (:max-transformation-depth %d :max-time 20))))))) (fif (listp r) (second r) r))"%(E(q),d)
for i,k in enumerate(KINDS):
    step('k%03d'%i,N(k,0),N(k,1))
step('kill',*[C('cyc-kill','*%s*'%v) for v,_ in reversed(terms)])
open(T+name+'-steps.txt','w').write('\n'.join(body)+'\n')
open(T+name+'-kinds.txt','w').write('\n'.join(KINDS)+'\n')
vars_=[v for v,_ in terms]
hdr=['(in-package :clyc)',';; The same steps as %s-server.subl, both made from %s-steps.txt. Compare the (:TAG ...) lines.'%(name,name),
'(setf *inference-debug?* nil *print-circle* nil *print-pretty* nil)',
"(defmacro pr (form) `(handler-case (print ,form) (error (e) (print (list :error ',(second form) (remove #\\Newline (princ-to-string e)))))))",
' '.join('(defvar *%s* nil)'%v for v in vars_),
"(defun callf (f args) (if (fboundp f) (multiple-value-bind (v e) (ignore-errors (apply f args)) (if (and (null v) (typep e 'condition)) :error (if (or (constant-p v) (assertion-p v) (nart-p v)) :object v))) :undefined))"]
open(T+name+'-clyc.lisp','w').write('\n'.join(hdr+body)+'\n')
sub=["(define callf (f args) (clet ((msg nil) (v nil)) (pif (fboundp f) (progn (catch-error-message (msg) (csetq v (apply f args))) (ret (fif msg :error (fif (cor (constant-p v) (assertion-p v) (nart-p v)) :object v)))) (ret :undefined))))"]
def srv(l): return l.replace('(pr ','(print ',1) if l.startswith('(pr ') else l
open(T+name+'-server.subl','w').write('\n'.join(sub+[srv(l) for l in body])+'\n(halt-cyc-image)\n')
print(name,len(KINDS))

# rkq / rkq2: every kind of rule of mkelrt.py (sets 1 and 2) asserted alone
# over the same small set of facts, twelve questions asked at depth 1 and
# the numbers of answers compared; then the rule is unasserted. rkqf / rkqf2:
# the same rules asserted forward, and the number of assertions each adds
# and leaves behind. rkqt / rkqt2: the rules asserted forward, then facts
# taken away, put back and added, and the count of assertions after each step
# (truth maintenance).
import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
MODE=sys.argv[1] if len(sys.argv)>1 else 'rkq'
src=open(T+'gen/mkelrt.py').read()
ns={}
exec(src.split("FOUND=")[0].replace("SET=sys.argv[1] if len(sys.argv)>1 else '1'","SET='1'").replace("import re,sys","import re"),ns)
E=ns['E']; terms=ns['terms']
K1=[k for k in ns['KINDS'] if '?' in k]
K2=[k for k in ns['KINDS2'] if '?' in k]
KINDS=K2 if MODE.endswith('2') else K1
FWD=MODE.startswith('rkqf')
name=MODE
UV='#$UniversalVocabularyMt'
def C(f,*args): return "(callf (quote %s) (list %s))"%(f,' '.join(args))
body=['(csetq *%s* (cyc-create-new-ephemeral "%s"))'%(v,n.replace('ClycEr','ClycRk').replace('clycEr','clycRk')) for v,n in terms]+['(csetq *d* (cyc-create-new-ephemeral "ClycRkD"))']
def step(tag,*forms): body.append('(pr (list :%s %s))'%(tag,' '.join(forms)))
def A(s,mt='*m*'): return C('cyc-assert',E(s),mt)
setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa c1 #$Collection)',UV),A('(#$isa c2 #$Collection)',UV),A('(#$genls c2 c1)',UV)]
for p in 'p q r sym'.split(): setup+=[A('(#$isa %s #$BinaryPredicate)'%p,UV)]
for p in 's u v'.split(): setup+=[A('(#$isa %s #$UnaryPredicate)'%p,UV)]
setup+=[A('(#$isa sym #$SymmetricBinaryPredicate)',UV),A('(#$isa f #$UnaryFunction)',UV),A('(#$isa f #$ReifiableFunction)',UV),A('(#$resultIsa f c1)',UV)]
step('setup',*setup)
FACTS=['(#$isa a c1)','(#$isa b c1)','(#$isa c c2)','(#$isa d #$Individual)','(s a)','(s b)','(u b)','(u c)','(v c)','(p a b)','(p b c)','(p c c)','(q a b)','(q b c)','(q a 7)','(r a c)','(p a 3)','(q (f a) b)','(#$not (s d))','(#$not (p d a))']
step('facts',*[A(x) for x in FACTS])
QS=['(s ?X)','(u ?X)','(v ?X)','(p ?X ?Y)','(q ?X ?Y)','(r ?X ?Y)','(#$isa ?X c1)','(#$isa ?X c2)','(#$not (s ?X))','(#$not (u ?X))','(#$not (p ?X ?Y))','(#$and (s ?X) (u ?X))']
def N(q,d): return "(clet ((r (callf (quote new-cyc-query) (list %s *m* (quote (:max-transformation-depth %d :max-time 20)))))) (fif (listp r) (length r) r))"%(E(q),d)
step('base',*[N(q,1) for q in QS])
for i,k in enumerate(KINDS):
    e=E(k)
    if MODE.startswith('rkqt'):
        cnt="(- (assertion-count) *n0*)"
        step('k%02d'%i,"(progn (csetq *n0* (assertion-count)) 0)",C('cyc-assert',e,'*m*',"(quote (:direction :forward))"),cnt,
             C('cyc-unassert',E('(s a)'),'*m*'),cnt,C('cyc-unassert',E('(p a b)'),'*m*'),cnt,
             A('(s a)'),cnt,A('(p a b)'),cnt,A('(s c)'),cnt,A('(p c a)'),cnt,
             C('cyc-unassert',e,'*m*'),cnt,C('cyc-unassert',E('(s c)'),'*m*'),C('cyc-unassert',E('(p c a)'),'*m*'),cnt)
    elif FWD:
        step('k%02d'%i,"(progn (csetq *n0* (assertion-count)) 0)",C('cyc-assert',e,'*m*',"(quote (:direction :forward))"),"(- (assertion-count) *n0*)",*[N(q,0) for q in QS],C('cyc-unassert',e,'*m*'),"(- (assertion-count) *n0*)")
    else:
        step('k%02d'%i,C('cyc-assert',e,'*m*'),*[N(q,1) for q in QS],C('cyc-unassert',e,'*m*'))
step('after',*[N(q,1) for q in QS])
step('kill',*[C('cyc-kill','*%s*'%v) for v,_ in reversed(terms)],C('cyc-kill','*d*'))
open(T+name+'-steps.txt','w').write('\n'.join(body)+'\n')
vars_=[v for v,_ in terms]+['d','n0']
hdr=['(in-package :clyc)',';; The same steps as %s-server.subl, both made from %s-steps.txt. Compare the (:TAG ...) lines.'%(name,name),
'(setf *inference-debug?* nil *print-circle* nil *print-pretty* nil)',
"(defmacro pr (form) `(handler-case (print ,form) (error (e) (print (list :error ',(second form) (remove #\\Newline (princ-to-string e)))))))",
' '.join('(defvar *%s* nil)'%v for v in vars_),
"(defun callf (f args) (if (fboundp f) (multiple-value-bind (v e) (ignore-errors (apply f args)) (if (and (null v) (typep e 'condition)) :error (if (or (constant-p v) (assertion-p v) (nart-p v)) :object v))) :undefined))"]
open(T+name+'-clyc.lisp','w').write('\n'.join(hdr+body)+'\n')
sub=["(csetq *n0* 0)","(define callf (f args) (clet ((msg nil) (v nil)) (pif (fboundp f) (progn (catch-error-message (msg) (csetq v (apply f args))) (ret (fif msg :error (fif (cor (constant-p v) (assertion-p v) (nart-p v)) :object v)))) (ret :undefined))))"]
def srv(l): return l.replace('(pr ','(print ',1) if l.startswith('(pr ') else l
open(T+name+'-server.subl','w').write('\n'.join(sub+[srv(l) for l in body])+'\n(halt-cyc-image)\n')
print(name,len(KINDS))

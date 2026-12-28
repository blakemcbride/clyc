# kk: a term of an asserted sentence is killed. Each sentence kind of
# mkelrt.py is asserted on new terms; then one of its terms is killed (the
# first of u, s, p, q, f, c1, a that it uses), made again with its own facts,
# and the sentence unasserted. Printed: the assert, the assertions it added,
# the kill, the count after it, whether the sentence is still found, the count
# with the term made again, the unassert and the last count (all counts
# against the count before the assert).
import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='kk'
src=open(T+'gen/mkelrt.py').read()
ns={}
exec(src.split("FOUND=")[0].replace("SET=sys.argv[1] if len(sys.argv)>1 else '1'","SET='1'").replace("import re,sys","import re"),ns)
E=ns['E']
terms=[(v,n.replace('ClycEr','ClycKk').replace('clycEr','clycKk')) for v,n in ns['terms']]
NAME=dict(terms)
KINDS=ns['KINDS']+ns['KINDS2']
UV='#$UniversalVocabularyMt'
def C(f,*args): return "(callf (quote %s) (list %s))"%(f,' '.join(args))
body=['(csetq *%s* (cyc-create-new-ephemeral "%s"))'%t for t in terms]+['(csetq *n0* 0)']
def step(tag,*forms): body.append('(pr (list :%s %s))'%(tag,' '.join(forms)))
def A(s,mt='*m*'): return C('cyc-assert',E(s),mt)
SETUP=[('(#$isa m #$Microtheory)',UV),('(#$genlMt m #$BaseKB)',UV),('(#$isa c1 #$Collection)',UV),('(#$isa c2 #$Collection)',UV),('(#$genls c2 c1)',UV)]
for p in 'p q r sym'.split(): SETUP+=[('(#$isa %s #$BinaryPredicate)'%p,UV)]
for p in 's u v'.split(): SETUP+=[('(#$isa %s #$UnaryPredicate)'%p,UV)]
SETUP+=[('(#$isa sym #$SymmetricBinaryPredicate)',UV),('(#$isa f #$UnaryFunction)',UV),('(#$isa f #$ReifiableFunction)',UV),('(#$resultIsa f c1)',UV),('(#$isa a c1)','*m*'),('(#$isa b c1)','*m*'),('(#$isa c c2)','*m*'),('(s a)','*m*'),('(u b)','*m*'),('(p b c)','*m*'),('(q c a)','*m*')]
step('setup',*[A(s,mt) for s,mt in SETUP])
def uses(sent,t): return re.search(r'(?<![\w$?#-])%s(?![\w-])'%re.escape(t),sent) is not None
def restore(t):
    return ['(progn (csetq *%s* (cyc-create-new-ephemeral "%s")) 0)'%(t,NAME[t])]+[A(s,mt) for s,mt in SETUP if uses(s,t)]
n=0
for i,k in enumerate(KINDS):
    victim=next((t for t in 'u s p q f c1 a'.split() if uses(k,t)),None)
    if victim is None: continue
    e=E(k)
    step('k%03d'%i,'(progn (csetq *n0* (assertion-count)) 0)',C('cyc-assert',e,'*m*'),'(- (assertion-count) *n0*)',
         C('cyc-kill','*%s*'%victim),'(- (assertion-count) *n0*)',
         *(restore(victim)+['(- (assertion-count) *n0*)',"(clet ((r (callf (quote find-assertions-cycl) (list %s *m*)))) (fif (listp r) (length r) r))"%e,C('cyc-unassert',e,'*m*'),'(- (assertion-count) *n0*)']))
    n+=1
step('kill',*[C('cyc-kill','*%s*'%v) for v,_ in reversed(terms)])
open(T+name+'-steps.txt','w').write('\n'.join(body)+'\n')
open(T+name+'-kinds.txt','w').write('\n'.join(KINDS)+'\n')
vars_=[v for v,_ in terms]+['n0']
hdr=['(in-package :clyc)',';; The same steps as %s-server.subl, both made from %s-steps.txt. Compare the (:TAG ...) lines.'%(name,name),
'(setf *inference-debug?* nil *print-circle* nil *print-pretty* nil)',
"(defmacro pr (form) `(handler-case (print ,form) (error (e) (print (list :error ',(second form) (remove #\\Newline (princ-to-string e)))))))",
' '.join('(defvar *%s* nil)'%v for v in vars_),
"(defun callf (f args) (if (fboundp f) (multiple-value-bind (v e) (ignore-errors (apply f args)) (if (and (null v) (typep e 'condition)) :error (if (or (constant-p v) (assertion-p v) (nart-p v)) :object v))) :undefined))"]
open(T+name+'-clyc.lisp','w').write('\n'.join(hdr+body)+'\n')
sub=["(define callf (f args) (clet ((msg nil) (v nil)) (pif (fboundp f) (progn (catch-error-message (msg) (csetq v (apply f args))) (ret (fif msg :error (fif (cor (constant-p v) (assertion-p v) (nart-p v)) :object v)))) (ret :undefined))))"]
def srv(l): return l.replace('(pr ','(print ',1) if l.startswith('(pr ') else l
open(T+name+'-server.subl','w').write('\n'.join(sub+[srv(l) for l in body])+'\n(halt-cyc-image)\n')
print(name,n)

# aq: what is asserted can be asked. Each sentence kind of mkelrt.py is
# asserted on new terms over a few facts and then asked: itself, its negation,
# under #$knownSentence, #$trueSentence and #$unknownSentence (the number of
# answers at depth 0), and itself again after the unassert. #$knownSentence
# is not asked of a sentence with a variable: the server binds a variable
# there only in an atomic sentence, Clyc in any (notes/modules.md).
import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='aq'
src=open(T+'gen/mkelrt.py').read()
ns={}
exec(src.split("FOUND=")[0].replace("SET=sys.argv[1] if len(sys.argv)>1 else '1'","SET='1'").replace("import re,sys","import re"),ns)
E=ns['E']
terms=[(v,n.replace('ClycEr','ClycAq').replace('clycEr','clycAq')) for v,n in ns['terms']]
KINDS=ns['KINDS']+ns['KINDS2']
UV='#$UniversalVocabularyMt'
def C(f,*args): return "(callf (quote %s) (list %s))"%(f,' '.join(args))
body=['(csetq *%s* (cyc-create-new-ephemeral "%s"))'%t for t in terms]
def step(tag,*forms): body.append('(pr (list :%s %s))'%(tag,' '.join(forms)))
def A(s,mt='*m*'): return C('cyc-assert',E(s),mt)
setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa c1 #$Collection)',UV),A('(#$isa c2 #$Collection)',UV),A('(#$genls c2 c1)',UV)]
for p in 'p q r sym'.split(): setup+=[A('(#$isa %s #$BinaryPredicate)'%p,UV)]
for p in 's u v'.split(): setup+=[A('(#$isa %s #$UnaryPredicate)'%p,UV)]
setup+=[A('(#$isa sym #$SymmetricBinaryPredicate)',UV),A('(#$isa f #$UnaryFunction)',UV),A('(#$isa f #$ReifiableFunction)',UV),A('(#$resultIsa f c1)',UV),A('(#$isa a c1)'),A('(#$isa b c1)'),A('(#$isa c c2)'),A('(s a)'),A('(u b)'),A('(p b c)'),A('(q c a)')]
step('setup',*setup)
def N(e): return "(clet ((r (callf (quote new-cyc-query) (list %s *m* (quote (:max-transformation-depth 0 :max-time 20)))))) (fif (listp r) (length r) r))"%e
for i,k in enumerate(KINDS):
    e=E(k)
    step('k%03d'%i,C('cyc-assert',e,'*m*'),N(e),N('(list #$not %s)'%e),(':open' if '?' in k else N('(list #$knownSentence %s)'%e)),N('(list #$trueSentence %s)'%e),N('(list #$unknownSentence %s)'%e),C('cyc-unassert',e,'*m*'),N(e))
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

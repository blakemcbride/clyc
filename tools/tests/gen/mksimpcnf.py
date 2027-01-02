# simpcnf: what is stored of sentences with something to simplify (a part
# given twice, #$True and #$False, double negation, #$trueSentence, a
# variable equal to itself, quantifiers that bind nothing, a conclusion that
# is among the conditions, closed comparisons). Each is asserted on new terms and the assertions found by it are printed as
# stored: the clause (skolem functions shown as :SKF, function terms by their
# formulas), the direction, the strength, whether the microtheory is the one
# asserted in, and the number of arguments.
import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='simpcnf'
src=open(T+'gen/mkelrt.py').read()
ns={}
exec(src.split("FOUND=")[0].replace("SET=sys.argv[1] if len(sys.argv)>1 else '1'","SET='1'").replace("import re,sys","import re"),ns)
E=ns['E']
terms=[(v,n.replace('ClycEr','ClycSc').replace('clycEr','clycSc')) for v,n in ns['terms']]
KINDS=[k for k in """(#$and (s a) (s a))
(#$or (s a) (s a))
(#$and (s a))
(#$or (s a))
(#$not (#$not (s a)))
(#$trueSentence (s a))
(#$trueSentence (#$trueSentence (s a)))
(#$implies (#$and (s ?X) (s ?X)) (u ?X))
(#$implies (s ?X) (#$and (u ?X) (u ?X)))
(#$implies (#$or (s ?X) (s ?X)) (u ?X))
(#$implies (#$trueSentence (s ?X)) (u ?X))
(#$implies (s ?X) (#$trueSentence (u ?X)))
(#$implies (#$not (#$not (s ?X))) (u ?X))
(#$implies (#$and (s ?X) #$True) (u ?X))
(#$implies (#$or (s ?X) #$False) (u ?X))
(#$implies #$True (s a))
(#$implies (s ?X) (#$implies (u ?X) (v ?X)))
(#$thereExistAtLeast 2 ?Y (#$and (p a ?Y) (p a ?Y)))
(#$implies (s ?X) (#$thereExistAtLeast 1 ?Y (#$and (p ?X ?Y) (p ?X ?Y))))
(#$implies (#$thereExistAtMost 1 ?Y (#$and (p ?X ?Y) (#$trueSentence (p ?X ?Y)))) (u ?X))
(#$implies (#$and (s ?X) (#$equals ?X ?X)) (u ?X))
(#$implies (#$and (s ?X) (#$different ?X ?X)) (u ?X))
(#$implies (#$and (p ?X ?Y) (#$equals ?X ?Y)) (u ?X))
(#$implies (#$and (s ?X) (#$not (s ?X))) (u ?X))
(#$or (s a) (#$not (s a)))
(#$implies (#$and (s ?X) (#$or (u ?X) (#$not (u ?X)))) (v ?X))
(#$implies (s ?X) (#$or (u ?X) (u ?X) (v ?X)))
(#$forAll ?X (#$forAll ?X (#$implies (s ?X) (u ?X))))
(#$forAll ?Y (#$implies (s ?X) (u ?X)))
(#$thereExists ?Y (s a))
(#$implies (s ?X) (#$thereExists ?Y (u ?X)))
(#$implies (#$and (s ?X) (#$and (u ?X) (#$and (v ?X)))) (s ?X))
(#$implies (s ?X) (s ?X))
(#$equiv (s ?X) (s ?X))
(#$implies (#$and (p ?X ?Y) (p ?X ?Y) (q ?Y ?X)) (r ?X ?Y))
(#$implies (#$xor (s ?X) (s ?X)) (u ?X))
(#$and (s a) #$True)
(#$or (s a) #$False)
(#$not (#$and (s a) (#$not (s a))))
(#$implies (#$and (sym ?X ?Y) (sym ?Y ?X)) (u ?X))
(#$implies (#$and (s ?X) (#$greaterThan 2 1)) (u ?X))
(#$implies (#$and (s ?X) (#$greaterThan 1 2)) (u ?X))
(#$implies (#$and (s ?X) (#$isa ?X #$Thing)) (u ?X))
(#$implies (#$isa ?X c1) (#$isa ?X c1))
(#$implies (#$and (s ?X) (#$evaluate ?N (#$PlusFn 1 2))) (p ?X ?N))
(#$implies (#$and (s ?X) (#$different ?X a) (#$different a ?X)) (u ?X))
(#$implies (#$and (s ?X) (#$different #$Dog #$Cat)) (u ?X))
(#$implies (#$and (s ?X) (#$equals a a)) (u ?X))
(#$implies (#$and (s ?X) (#$equals #$Dog #$Cat)) (u ?X))
(#$implies (#$and (p ?X ?Y) (#$equals ?Y a)) (u ?X))
(#$implies (#$and (s ?X) (#$unknownSentence (#$and (u ?X) (u ?X)))) (v ?X))
(#$implies (#$and (s ?X) (#$unknownSentence (#$not (#$not (u ?X))))) (v ?X))
(#$implies (#$and (s ?X) (#$knownSentence (#$trueSentence (u ?X)))) (v ?X))
(#$implies (#$and (s ?X) (#$not (#$and (u ?X) (u ?X)))) (v ?X))
(#$implies (#$and (s ?X) (#$not (#$or (u ?X) (u ?X)))) (v ?X))
(#$implies (#$not (#$or (s ?X) (u ?X))) (v ?X))
(#$implies (#$not (#$and (s ?X) (u ?X))) (v ?X))
(#$implies (#$and (s ?X) (#$implies (u ?X) (u ?X))) (v ?X))
(#$or (#$not (s ?X)) (u ?X) (#$not (s ?X)))
(#$implies (#$and (s ?X) (s ?Y) (#$equals ?X ?Y)) (p ?X ?Y))""".split(chr(10)) if k.strip()]
UV='#$UniversalVocabularyMt'
def C(f,*args): return "(callf (quote %s) (list %s))"%(f,' '.join(args))
body=['(csetq *%s* (cyc-create-new-ephemeral "%s"))'%t for t in terms]
def step(tag,*forms): body.append('(pr (list :%s %s))'%(tag,' '.join(forms)))
def A(s,mt='*m*'): return C('cyc-assert',E(s),mt)
setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa c1 #$Collection)',UV),A('(#$isa c2 #$Collection)',UV),A('(#$genls c2 c1)',UV)]
for p in 'p q r sym'.split(): setup+=[A('(#$isa %s #$BinaryPredicate)'%p,UV)]
for p in 's u v'.split(): setup+=[A('(#$isa %s #$UnaryPredicate)'%p,UV)]
setup+=[A('(#$isa sym #$SymmetricBinaryPredicate)',UV),A('(#$isa f #$UnaryFunction)',UV),A('(#$isa f #$ReifiableFunction)',UV),A('(#$resultIsa f c1)',UV),A('(#$isa a c1)'),A('(#$isa b c1)'),A('(#$isa c c2)')]
step('setup',*setup)
for i,k in enumerate(KINDS):
    e=E(k)
    step('k%03d'%i,C('cyc-assert',e,'*m*'),'(stored %s)'%e,C('cyc-unassert',e,'*m*'))
step('kill',*[C('cyc-kill','*%s*'%v) for v,_ in reversed(terms)])
open(T+name+'-steps.txt','w').write('\n'.join(body)+'\n')
open(T+name+'-kinds.txt','w').write('\n'.join(KINDS)+'\n')
vars_=[v for v,_ in terms]
hdr=['(in-package :clyc)',';; The same steps as %s-server.subl, both made from %s-steps.txt. Compare the (:TAG ...) lines.'%(name,name),
'(setf *inference-debug?* nil *print-circle* nil *print-pretty* nil)',
"(defmacro pr (form) `(handler-case (print ,form) (error (e) (print (list :error ',(second form) (remove #\\Newline (princ-to-string e)))))))",
' '.join('(defvar *%s* nil)'%v for v in vars_),
"(defun callf (f args) (if (fboundp f) (multiple-value-bind (v e) (ignore-errors (apply f args)) (if (and (null v) (typep e 'condition)) :error (if (or (constant-p v) (assertion-p v) (nart-p v)) :object v))) :undefined))",
"(defun nosk (x) (cond ((and (constant-p x) (search \"SKF-\" (constant-name x))) :skf) ((nart-p x) (nosk (nart-el-formula x))) ((consp x) (cons (nosk (car x)) (nosk (cdr x)))) ((or (constant-p x) (symbolp x) (numberp x) (stringp x)) x) (t :other)))",
"(defun stored1 (a) (handler-case (prin1-to-string (list (nosk (assertion-cnf a)) (assertion-direction a) (assertion-strength a) (eq (assertion-mt a) *m*) (length (assertion-arguments a)))) (error (e) (remove #\\Newline (princ-to-string e)))))",
"(defun stored (s) (let ((r (ignore-errors (find-assertions-cycl s *m*)))) (if (consp r) (sort (mapcar (function stored1) r) (function string<)) r)))"]
open(T+name+'-clyc.lisp','w').write('\n'.join(hdr+body)+'\n')
sub=["(define callf (f args) (clet ((msg nil) (v nil)) (pif (fboundp f) (progn (catch-error-message (msg) (csetq v (apply f args))) (ret (fif msg :error (fif (cor (constant-p v) (assertion-p v) (nart-p v)) :object v)))) (ret :undefined))))",
"(define nosk (x) (pcond ((cand (constant-p x) (search \"SKF-\" (constant-name x))) (ret :skf)) ((nart-p x) (ret (nosk (nart-el-formula x)))) ((consp x) (ret (cons (nosk (car x)) (nosk (cdr x))))) ((cor (constant-p x) (symbolp x) (numberp x) (stringp x)) (ret x)) (t (ret :other))))",
"(define stored1 (a) (clet ((msg nil) (v nil)) (catch-error-message (msg) (csetq v (prin1-to-string (list (nosk (assertion-cnf a)) (assertion-direction a) (assertion-strength a) (eq (assertion-mt a) *m*) (length (assertion-arguments a)))))) (ret (fif msg msg v))))",
"(define stored (s) (clet ((r nil) (msg nil)) (catch-error-message (msg) (csetq r (find-assertions-cycl s *m*))) (ret (fif (consp r) (sort (mapcar (function stored1) r) (function string<)) r))))"]
def srv(l): return l.replace('(pr ','(print ',1) if l.startswith('(pr ') else l
open(T+name+'-server.subl','w').write('\n'.join(sub+[srv(l) for l in body])+'\n(halt-cyc-image)\n')
print(name,len(KINDS))

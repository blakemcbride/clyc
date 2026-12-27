# skfn: the functions that tell about skolem functions (skolem-function?,
# reified-skolem-fn?, skolem-function-p, skolem-defn-assertions,
# skolem-nart?), on the skolem a rule with #$thereExists
# makes. The stored KB has no skolem function, so one is made first. Every
# call goes through CALLF.
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='skfn'
UV='#$UniversalVocabularyMt'
vars='m c1 c2 p q sk rule sk2'.split()
def C(f,*args): return "(callf (quote %s) (list %s))"%(f,' '.join(args))
body=[]
def step(tag,*forms): body.append('(pr (list :%s %s))'%(tag,' '.join(forms)))
def new(v,n): return '(progn (csetq *%s* (cyc-create-new-ephemeral "%s")) (nm *%s*))'%(v,n,v)
def A(s,mt='*m*',*more): return C('cyc-assert',s,mt,*more)
RULE="(list #$implies (list *p* '?X '?W) (list #$thereExists '?Y (list *q* '?X '?Y)))"
RULE2="(list #$implies (list *q* '?X '?W) (list #$thereExists '?Y (list #$and (list *p* '?X '?Y) (list #$isa '?Y *c2*))))"
SKL="(clet ((r (callf (quote ask-variable) (list '?F (list #$isa '?F #$SkolemFunction) %s)))) (fif (listp r) r (list r)))"
SKQ="(first %s)"%(SKL%'*m*')
def fns(v):
    return [C('skolem-function?',v),C('reified-skolem-fn?',v),C('skolem-function-p',v),C('skolem-nart?',v),
            "(clet ((r %s)) (fif (listp r) (length r) r))"%C('skolem-defn-assertions',v)]
step('create',*[new(v,n) for v,n in [('m','ClycSkM'),('c1','ClycSkA'),('c2','ClycSkB'),('p','clycSkP'),('q','clycSkQ')]])
step('setup',A('(list #$isa *m* #$Microtheory)',UV),A('(list #$genlMt *m* #$BaseKB)',UV),A('(list #$isa *c1* #$Collection)',UV),A('(list #$isa *c2* #$Collection)',UV),
     A('(list #$isa *p* #$BinaryPredicate)',UV),A('(list #$isa *q* #$BinaryPredicate)',UV),A('(list #$arg1Isa *q* *c1*)',UV),A('(list #$arg2Isa *q* *c2*)',UV))
step('none',"(null %s)"%SKQ,*fns('#$JuvenileFn'),*fns('*c1*'),*fns('5'),*fns('nil'))
step('rule',A(RULE),"(progn (csetq *sk* %s) (constant-p *sk*))"%SKQ,"(progn (csetq *rule* (callf (quote find-assertion-cycl) (list %s *m*))) (null *rule*))"%RULE)
step('sk',*fns('*sk*'))
step('sk2',"(callf (quote arity) (list *sk*))","(callf (quote isa?) (list *sk* #$SkolemFunction))","(callf (quote isa?) (list *sk* #$ReifiableFunction))",
     "(clet ((r (callf (quote new-cyc-query) (list (list #$resultIsa *sk* '?C) *m* (quote (:return (:template ?C))))))) (fif (listp r) (sort (mapcar (function prin1-to-string) r) (function string<)) r))",
     "(clet ((r (callf (quote new-cyc-query) (list (list #$argIsa *sk* '?N '?C) *m* (quote (:return (:template (?N ?C)))))))) (fif (listp r) (sort (mapcar (function prin1-to-string) r) (function string<)) r))",
     "(clet ((r %s)) (fif (listp r) (length r) r))"%C('skolem-defn-assertions','*sk*'),
     "(clet ((r %s)) (fif (cand (listp r) r) (list (callf (quote assertion-p) (list (first r))) (equal (first r) *rule*)) r))"%C('skolem-defn-assertions','*sk*'))
# other names in the same alphabetical order; with ?A ?B ?C the server finds nothing (notes/kb-editing.md)
RULEB="(list #$implies (list *p* '?X2 '?W2) (list #$thereExists '?Y2 (list *q* '?X2 '?Y2)))"
RULEC="(list #$implies (list *p* '?X '?W) (list *q* '?X (list *sk* '?W '?X)))"
RULED="(list #$implies (list *p* '?X '?W) (list #$thereExists '?Y (list *q* '?Y '?X)))"
def FA(r,mt='*m*'): return "(callf (quote find-assertion-cycl) (list %s %s))"%(r,mt)
step('find',FA(RULE),FA(RULEB),FA(RULEC),FA(RULED),FA(RULE,'#$BaseKB'),"(clet ((r (callf (quote find-assertions-cycl) (list %s *m*)))) (fif (listp r) (length r) r))"%RULEB,
     "(clet ((a %s)) (fif (eq a :object) (callf (quote assertion-el-formula) (list (find-assertion-cycl %s *m*))) a))"%(FA(RULE),RULE),
     C('cyc-unassert',RULEB,'*m*'),FA(RULE),A(RULE),FA(RULE),FA(RULEB))
step('rule2',A(RULE2),"(length %s)"%(SKL%'*m*'))
ELS="(clet ((r (callf (quote gather-predicate-rule-index-in-all-mts) (list *q* :neg)))) (fif (listp r) (sort (mapcar (function prin1-to-string) (mapcar (function assertion-el-formula) r)) (function string<)) r))"
step('els',ELS,FA(RULE2),"(clet ((r (callf (quote find-assertions-cycl) (list %s *m*)))) (fif (listp r) (length r) r))"%RULE2)
step('gone',C('cyc-unassert',RULE,'*m*'),"(length %s)"%(SKL%'*m*'),C('valid-constant?','*sk*'),*fns('*sk*'))
step('kill',*[C('cyc-kill','(find-constant "%s")'%n) for n in ['clycSkQ','clycSkP','ClycSkB','ClycSkA','ClycSkM']],"(length %s)"%(SKL%'#$EverythingPSC'))
open(T+name+'-steps.txt','w').write('\n'.join(body)+'\n')
hdr=['(in-package :clyc)',';; The same steps as %s-server.subl, both made from %s-steps.txt. Compare the (:TAG ...) lines.'%(name,name),
'(setf *inference-debug?* nil *print-circle* nil *print-pretty* nil)',
"(defmacro pr (form) `(handler-case (print ,form) (error (e) (print (list :error ',(second form) (remove #\\Newline (princ-to-string e)))))))",
' '.join('(defvar *%s* nil)'%v for v in vars),
"(defun callf (f args) (if (fboundp f) (multiple-value-bind (v e) (ignore-errors (apply f args)) (if (and (null v) (typep e 'condition)) :error (if (or (constant-p v) (assertion-p v) (nart-p v)) :object v))) :undefined))",
"(defun nm (x) (cond ((constant-p x) (constant-name x)) (t x)))"]
open(T+name+'-clyc.lisp','w').write('\n'.join(hdr+body)+'\n')
sub=["(csetq *sk* nil)","(csetq *rule* nil)","(csetq *sk2* nil)","(define callf (f args) (clet ((msg nil) (v nil)) (pif (fboundp f) (progn (catch-error-message (msg) (csetq v (apply f args))) (ret (fif msg :error (fif (cor (constant-p v) (assertion-p v) (nart-p v)) :object v)))) (ret :undefined))))",
"(define nm (x) (ret (fif (constant-p x) (constant-name x) x)))"]
def srv(l): return l.replace('(pr ','(print ',1) if l.startswith('(pr ') else l
open(T+name+'-server.subl','w').write('\n'.join(sub+[srv(l) for l in body])+'\n(halt-cyc-image)\n')

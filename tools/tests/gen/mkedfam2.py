# edfam2: the editing operations of the kernel that the other tests barely
# touch (cyc-edit, cyc-rewrite, cyc-merge, cyc-rename, cyc-recreate,
# cyc-add-argument, cyc-remove-argument, cyc-remove-all-arguments,
# cyc-tms-reconsider-sentence) on new terms with one forward and one backward
# rule. After every change the facts of each predicate are listed, in two
# microtheories. Every call goes through CALLF (:undefined for a name with no
# function, :error for an error).
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='edfam2'
UV='#$UniversalVocabularyMt'
vars='m m2 tt ta tb tc td te tf p q r g'.split()
def C(f,*args): return "(callf (quote %s) (list %s))"%(f,' '.join(args))
body=[]
def step(tag,*forms): body.append('(pr (list :%s %s))'%(tag,' '.join(forms)))
def new(v,n): return '(progn (csetq *%s* (cyc-create-new-ephemeral "%s")) (nm *%s*))'%(v,n,v)
def A(s,mt='*m*',*more): return C('cyc-assert',s,mt,*more)
def Q(s,tmpl,mt='*m*',d=0): return "(sort (mapcar (function prin1-to-string) (new-cyc-query %s %s (quote (:return (:template %s) :max-transformation-depth %d)))) (function string<))"%(s,mt,tmpl,d)
def state(d=0):
    return [Q("(list *p* '?X '?Y)","(?X ?Y)"),Q("(list *p* '?X '?Y)","(?X ?Y)",'*m2*'),Q("(list *q* '?X)","?X"),Q("(list *q* '?X)","?X",'*m2*'),Q("(list *r* '?X '?Y)","(?X ?Y)",'*m2*',1)]
PF="(quote (:strength :default :direction :forward))"
def FN(n): return '(nm (find-constant "%s"))'%n
step('create',*[new(v,n) for v,n in [('m','ClycE2M'),('m2','ClycE2M2'),('tt','ClycE2T'),('ta','ClycE2A'),('tb','ClycE2B'),('tc','ClycE2C'),('td','ClycE2D'),('te','ClycE2E'),('tf','ClycE2F'),('p','clycE2P'),('q','clycE2Q'),('r','clycE2R'),('g','clycE2G')]])
step('setup',A('(list #$isa *m* #$Microtheory)',UV),A('(list #$genlMt *m* #$BaseKB)',UV),A('(list #$isa *m2* #$Microtheory)',UV),A('(list #$genlMt *m2* *m*)',UV),A('(list #$isa *tt* #$Collection)',UV),A('(list #$genls *tt* #$Individual)',UV),
     A('(list #$isa *p* #$BinaryPredicate)',UV),A('(list #$arg1Isa *p* *tt*)',UV),A('(list #$arg2Isa *p* *tt*)',UV),A('(list #$isa *q* #$UnaryPredicate)',UV),A('(list #$arg1Isa *q* *tt*)',UV),
     A('(list #$isa *r* #$BinaryPredicate)',UV),A('(list #$arg1Isa *r* *tt*)',UV),A('(list #$arg2Isa *r* *tt*)',UV),A('(list #$isa *g* #$BinaryPredicate)',UV),
     *[A('(list #$isa *t%s* *tt*)'%v) for v in 'abcdef'])
step('facts',A('(list *p* *ta* *tb*)'),A('(list *p* *tb* *tc*)'),A('(list *p* *tc* *td*)'),A('(list *g* *td* *te*)'),
     A("(list #$implies (list *p* '?X '?Y) (list *q* '?X))",'*m*',"(quote (:direction :forward))"),
     A("(list #$implies (list #$and (list *p* '?X '?Y) (list *p* '?Y '?Z)) (list *r* '?X '?Z))"),*state())
# cyc-rename
step('rename',"(nm %s)"%C('cyc-rename','*tb*','"ClycE2Bee"'),'(nm *tb*)',FN('ClycE2B'),FN('ClycE2Bee'),
     "(clet ((r %s)) (list r (equal (nm *tc*) \"ClycE2C\") (equal (nm *tc*) \"ClycE2Bee\")))"%C('cyc-rename','*tc*','"ClycE2Bee"'),
     "(clet ((r %s)) (list r (equal (nm *tc*) \"Clyc E2 bad\")))"%C('cyc-rename','*tc*','"Clyc E2 bad"'),(C('cyc-rename','*tc*','"ClycE2Cee"')),'(nm *tc*)',*state())
# cyc-add-argument, cyc-remove-argument, cyc-remove-all-arguments
step('arg1',C('cyc-add-argument','(list *q* *tf*)','(list (list *g* *td* *te*))','*m*'),Q('(list *q* *tf*)',':y'),*state())
step('arg2',C('cyc-add-argument','(list *q* *tf*)','(list (list *p* *tb* *tc*))','*m*'),C('cyc-remove-argument','(list *q* *tf*)','(list (list *g* *td* *te*))','*m*'),Q('(list *q* *tf*)',':y'),
     C('cyc-remove-argument','(list *q* *tf*)','(list (list *p* *tb* *tc*))','*m*'),Q('(list *q* *tf*)',':y'))
step('arg3',C('cyc-add-argument','(list *q* *tf*)','(list (list *g* *td* *te*))','*m*'),C('cyc-unassert','(list *g* *td* *te*)','*m*'),Q('(list *q* *tf*)',':y'),
     A('(list *g* *td* *te*)'),C('cyc-add-argument','(list *q* *tf*)','(list (list *g* *td* *te*))','*m*'),A('(list *q* *tf*)'),C('cyc-remove-all-arguments','(list *q* *tf*)','*m*'),Q('(list *q* *tf*)',':y'),
     C('cyc-add-argument','(list *q* *tf*)','(list (list *g* *te* *te*))','*m*'),Q('(list *q* *tf*)',':y'),C('cyc-remove-all-arguments','(list *q* *td*)','*m*'))
# cyc-tms-reconsider-sentence
step('tms',C('cyc-tms-reconsider-sentence','(list *q* *tb*)','*m*'),C('cyc-tms-reconsider-sentence','(list *p* *tb* *tc*)','*m*'),C('cyc-tms-reconsider-sentence','(list *p* *tf* *tf*)','*m*'),*state())
# cyc-merge: the facts of the first go to the second
step('merge1',A('(list *p* *td* *tf*)'),A('(list *p* *te* *ta*)'),*state())
step('merge2',C('cyc-merge','*td*','*te*'),FN('ClycE2D'),FN('ClycE2E'),*state())
# cyc-rewrite is left out: the server says it is not implemented yet
# cyc-recreate
step('recreate',C('cyc-recreate','*ta*'),'(list (constant-p *ta*) (nm *ta*) (eq *ta* (find-constant "ClycE2A")))',FN('ClycE2A'),*state())
# cyc-edit, always with :strength and :direction (the server does nothing
# without them, Clyc edits either way): a fact to another
# fact, a fact to another microtheory, one that is not there, a rule
step('edit1p',C('cyc-edit','(list *p* *tc* *te*)','(list *p* *tc* *tf*)','*m*','*m*',PF),*state())
step('edit2',C('cyc-edit','(list *p* *tb* *tc*)','(list *p* *tb* *tc*)','*m*','*m2*',PF),*state())
step('edit3',C('cyc-edit','(list *p* *tf* *tf*)','(list *p* *tf* *tb*)','*m*','*m*',PF),C('cyc-edit','(list *p* *te* *tf*)','(list *p* *te* 7)','*m*','*m*',PF),*state())
step('edit4',C('cyc-edit',"(list #$implies (list *p* '?X '?Y) (list *q* '?X))","(list #$implies (list *p* '?X '?Y) (list *q* '?Y))",'*m*','*m*',PF),*state())
step('kill',*[C('cyc-kill','(find-constant "%s")'%n) for n in ['clycE2G','clycE2R','clycE2Q','clycE2P','ClycE2F','ClycE2E','ClycE2D','ClycE2Cee','ClycE2C','ClycE2Bee','ClycE2B','ClycE2A','ClycE2T','ClycE2M2','ClycE2M']],FN('ClycE2A'))
open(T+name+'-steps.txt','w').write('\n'.join(body)+'\n')
hdr=['(in-package :clyc)',';; The same steps as %s-server.subl, both made from %s-steps.txt. Compare the (:TAG ...) lines.'%(name,name),
'(setf *inference-debug?* nil *print-circle* nil *print-pretty* nil)',
"(defmacro pr (form) `(handler-case (print ,form) (error (e) (print (list :error ',(second form) (remove #\\Newline (princ-to-string e)))))))",
' '.join('(defvar *%s* nil)'%v for v in vars),
"(defun callf (f args) (if (fboundp f) (multiple-value-bind (v e) (ignore-errors (apply f args)) (if (and (null v) (typep e 'condition)) :error (if (or (constant-p v) (assertion-p v) (nart-p v)) :object v))) :undefined))",
"(defun nm (x) (cond ((constant-p x) (constant-name x)) (t x)))"]
open(T+name+'-clyc.lisp','w').write('\n'.join(hdr+body)+'\n')
sub=["(define callf (f args) (clet ((msg nil) (v nil)) (pif (fboundp f) (progn (catch-error-message (msg) (csetq v (apply f args))) (ret (fif msg :error (fif (cor (constant-p v) (assertion-p v) (nart-p v)) :object v)))) (ret :undefined))))",
"(define nm (x) (ret (fif (constant-p x) (constant-name x) x)))"]
def srv(l): return l.replace('(pr ','(print ',1) if l.startswith('(pr ') else l
open(T+name+'-server.subl','w').write('\n'.join(sub+[srv(l) for l in body])+'\n(halt-cyc-image)\n')

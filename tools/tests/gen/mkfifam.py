# fifam: the FI and KE editing interfaces (fi-create, fi-assert, fi-ask, ...,
# ke-create-now, ke-assert-now, ...) on new terms. Every call goes through
# CALLF, which gives :undefined for a name with no function (the server
# stops in its debugger on one) and NIL for an error. On the server the
# fi- calls are made as their -int forms: at its console the plain ones only
# queue the operation (:QUEUED), and fi-complete blocks, so it is left out.
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='fifam'
UV='#$UniversalVocabularyMt'
vars='m a b c d p q k1 k2 r1 r2'.split()
def C(f,*args): return "(callf (quote %s) (list %s))"%(f,' '.join(args))
body=[]
def step(tag,*forms): body.append('(pr (list :%s %s))'%(tag,' '.join(forms)))
def setv(v,form): return '(progn (csetq *%s* %s) (nm *%s*))'%(v,form,v)
step('create',setv('m',C('fi-create','"ClycFiM"')),setv('a',C('fi-create','"ClycFiA"')),'(nm (find-constant "ClycFiA"))',setv('b',C('fi-create','"ClycFiB"')),
     '(clet ((r %s)) (list (constant-p r) (eq r *a*)))'%C('fi-create','"ClycFiA"'),setv('c',C('ke-create-now','"ClycFiC"')),setv('d',C('ke-create-now','"ClycFiD"')),setv('p',C('fi-create','"clycFiP"')),setv('q',C('ke-create-now','"clycFiQ"')))
def FA(s,mt='*m*',*more): return C('fi-assert',s,mt,*more)
def KA(s,mt='*m*',*more): return C('ke-assert-now',s,mt,*more)
step('setup',FA('(list #$isa *m* #$Microtheory)',UV),FA('(list #$genlMt *m* #$BaseKB)',UV),FA('(list #$isa *a* #$Collection)',UV),KA('(list #$genls *a* #$Individual)',UV),
     FA('(list #$isa *p* #$BinaryPredicate)',UV,':monotonic'),KA('(list #$arg1Isa *p* *a*)',UV),KA('(list #$arg2Isa *p* *a*)',UV,':default',':forward'),FA('(list #$isa *q* #$UnaryPredicate)',UV),FA('(list #$arg1Isa *q* *a*)',UV),
     FA('(list #$isa *b* *a*)'),KA('(list #$isa *c* *a*)'),KA('(list #$isa *d* *a*)'))
step('facts',FA('(list *p* *b* *c*)'),KA('(list *p* *c* *d*)'),FA('(list *p* *b* *c*)'),FA("(list #$implies (list *p* '?X '?Y) (list *q* '?X))",'*m*',':default',':forward'),
     KA("(list #$implies (list #$and (list *p* '?X '?Y) (list *p* '?Y '?Z)) (list *p* '?X '?Z))"),FA('(list *p* *b* *m*)'),FA('(list *p* *b*)'),KA('(list *q* 5)'),FA('(list *q* *d*)','*m*',':bogus'))
def FQ(s,*more): return C('fi-ask',s,'*m*',*more)
def cnt(s,d=0): return "(length (new-cyc-query %s *m* (quote (:max-transformation-depth %d))))"%(s,d)
step('edit',C('fi-unassert','(list *p* *c* *d*)','*m*'),cnt("(list *p* '?X '?Y)"),cnt("(list *q* '?X)"),C('fi-unassert','(list *p* *c* *d*)','*m*'),C('ke-unassert-now','(list *p* *b* *c*)','*m*'),cnt("(list *p* '?X '?Y)"),cnt("(list *q* '?X)"),
     FA('(list *p* *b* *c*)'),FA('(list *p* *c* *d*)'),cnt("(list *p* '?X '?Y)",1),cnt("(list *q* '?X)"),C('fi-unassert','(list *p* *a* *a*)','*m*'),C('ke-unassert-now','(list *p* *a* *a*)','*m*'))
def FN(n): return '(nm (find-constant "%s"))'%n
step('rename',FA('(list *p* *b* *c*)'),'(nm %s)'%C('fi-rename','*b*','"ClycFiB2"'),'(nm *b*)',FN('ClycFiB'),FN('ClycFiB2'),
     '(clet ((r %s)) (list (constant-p r) (eq r *d*) (equal (constant-name *d*) "ClycFiB2") (equal (constant-name *d*) "ClycFiD")))'%C('fi-rename','*d*','"ClycFiB2"'),'(clet ((r %s)) (list (constant-p r) (equal (constant-name *d*) "Clyc Fi Bad Name")))'%C('fi-rename','*d*','"Clyc Fi Bad Name"'),cnt("(list *p* '?X '?Y)"),'(nm %s)'%C('fi-create','"ClycFiB"'))
step('kill',C('fi-kill','*d*'),FN('ClycFiD'),cnt("(list *p* '?X '?Y)"),cnt("(list *q* '?X)"),C('fi-kill','*d*'),C('ke-kill-now','*c*'),cnt("(list *q* '?X)"),C('ke-kill-now','*c*'),
     '(cyc-kill (find-constant "ClycFiB"))',*[C('fi-kill','*%s*'%v) for v in 'q p b a m'.split()],FN('ClycFiA'))
open(T+name+'-steps.txt','w').write('\n'.join(body)+'\n')
hdr=['(in-package :clyc)',';; The same steps as %s-server.subl, both made from %s-steps.txt. Compare the (:TAG ...) lines.'%(name,name),
'(setf *inference-debug?* nil *print-circle* nil *print-pretty* nil)',
"(defmacro pr (form) `(handler-case (print ,form) (error (e) (print (list :error ',(second form) (remove #\\Newline (princ-to-string e)))))))",
' '.join('(defvar *%s* nil)'%v for v in vars),
"(defun callf (f args) (if (fboundp f) (multiple-value-bind (v e) (ignore-errors (apply f args)) (if (and (null v) (typep e 'condition)) :error v)) :undefined))",
"(defun nm (x) (cond ((constant-p x) (constant-name x)) (t x)))",
"(defun js1 (s) (cond ((assertion-p s) :as) ((consp s) (if (keywordp (first s)) (first s) (mapcar #'js1 s))) (t s)))",
"(defun js (x) (if (consp x) (mapcar #'js1 x) x))"]
open(T+name+'-clyc.lisp','w').write('\n'.join(hdr+body)+'\n')
sub=["(define callf (f args) (ret (fif (fboundp f) (ignore-errors (apply f args)) :undefined)))",
"(define nm (x) (ret (fif (constant-p x) (constant-name x) x)))",
"(define js1 (s) (ret (fif (assertion-p s) :as (fif (consp s) (fif (keywordp (first s)) (first s) (mapcar #'js1 s)) s))))",
"(define js (x) (ret (fif (consp x) (mapcar #'js1 x) x)))"]
import re
def srv(l):
    l=l.replace('(pr ','(print ',1) if l.startswith('(pr ') else l
    l=re.sub(r"\(quote (fi-[a-z-]+)\)",lambda m:'(quote %s-int)'%m.group(1) if m.group(1) not in ('fi-get-error','fi-get-warning','fi-ask-status') else m.group(0),l)
    return l
open(T+name+'-server.subl','w').write('\n'.join(sub+[srv(l) for l in body])+'\n(halt-cyc-image)\n')

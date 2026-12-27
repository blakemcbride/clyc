# fiscen: the older editing interface in the forms the server carries out at
# once (fi-create-int, fi-assert-int, fi-unassert-int, fi-reassert-int,
# fi-rename-int, fi-kill-int; ke-create-now, ke-assert-now, ke-assert-wff-now,
# ke-unassert-now, ke-unassert-assertion-now, ke-kill-now) and the template
# questions (ask-template, query-template, ask-variable, query-variable,
# cyc-query), on new terms with one forward and one backward rule. The plain
# fi- functions (fi-create, fi-find, fi-assert, fi-ask, fi-lookup, fi-justify,
# fi-complete, fi-get-error ...) are not in the test: at the server's prompt
# each of them answers :QUEUED and is left to its agenda (fi-ask-status
# signals an error), so there is no reference for them; Clyc carries them
# out at once. After every change the facts of
# each predicate are listed. Every call goes through CALLF (:undefined for a
# name with no function, :error for an error).
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='fiscen'
UV='#$UniversalVocabularyMt'
vars='m tt ta tb tc td te p q r x k'.split()
def C(f,*args): return "(callf (quote %s) (list %s))"%(f,' '.join(args))
body=[]
def step(tag,*forms): body.append('(pr (list :%s %s))'%(tag,' '.join(forms)))
def new(v,n): return '(progn (csetq *%s* (fi-create-int "%s")) (nm *%s*))'%(v,n,v)
def A(s,mt='*m*',*more): return C('fi-assert-int',s,mt,*more)
def SQ(f): return "(clet ((v %s)) (fif (listp v) (sort (mapcar (function prin1-to-string) v) (function string<)) v))"%f
def Q(s,tmpl,mt='*m*',d=0): return SQ("(callf (quote new-cyc-query) (list %s %s (quote (:return (:template %s) :max-transformation-depth %d))))"%(s,mt,tmpl,d))
def state(): return [Q("(list *p* '?X '?Y)","(?X ?Y)"),Q("(list *q* '?X)","?X"),Q("(list *r* '?X '?Y)","(?X ?Y)",'*m*',1)]
def FN(n): return '(nm (find-constant "%s"))'%n
ERR="(callf (quote fi-get-error) nil)"
P="(list *p* '?X '?Y)"
step('create',*[new(v,n) for v,n in [('m','ClycFiM'),('tt','ClycFiT'),('ta','ClycFiA'),('tb','ClycFiB'),('tc','ClycFiC'),('td','ClycFiD'),('te','ClycFiE'),('p','clycFiP'),('q','clycFiQ'),('r','clycFiR')]],
     C('fi-create-int','"ClycFiX"'),FN('ClycFiX'),"(nm %s)"%"(callf (quote fi-create-int) (list \"ClycFiX\"))",C('fi-create-int','"Clyc Fi bad"'),C('fi-create-int','7'),'(progn (csetq *x* (find-constant "ClycFiX")) (nm *x*))')
step('setup',A('(list #$isa *m* #$Microtheory)',UV),A('(list #$genlMt *m* #$BaseKB)',UV),A('(list #$isa *tt* #$Collection)',UV),A('(list #$genls *tt* #$Individual)',UV),
     A('(list #$isa *p* #$BinaryPredicate)',UV),A('(list #$arg1Isa *p* *tt*)',UV),A('(list #$arg2Isa *p* *tt*)',UV),A('(list #$isa *q* #$UnaryPredicate)',UV),A('(list #$arg1Isa *q* *tt*)',UV),
     A('(list #$isa *r* #$BinaryPredicate)',UV),A('(list #$arg1Isa *r* *tt*)',UV),A('(list #$arg2Isa *r* *tt*)',UV),
     *[A('(list #$isa *t%s* *tt*)'%v) for v in 'abcde'])
step('facts',A('(list *p* *ta* *tb*)'),A('(list *p* *tb* *tc*)'),A('(list *p* *tc* *td*)',"*m*",":monotonic"),
     A("(list #$implies (list *p* '?X '?Y) (list *q* '?X))",'*m*',":default",":forward"),
     A("(list #$implies (list #$and (list *p* '?X '?Y) (list *p* '?Y '?Z)) (list *r* '?X '?Z))"),*state())
# what is refused
step('bad',A('(list *p* *ta* 7)'),A('(list *p* *ta*)'),A('(list *p* *ta* *tb*)'),A('(list *p* *ta* *tc*)','*x*'),A('(list *p* *ta* *tb*)','*m*',':bogus'),A('(list *p* *ta* *tb*)','*m*',':default',':sideways'),A('7','*m*'),A('(list *p* *ta* *tb*)','7'),*state())
step('look',C('assertion-fi-formula','(find-assertion-cycl (list *p* *ta* *tb*) *m*)'),"(callf (quote assertion-fi-formula) (list (find-assertion-cycl (list #$implies (list *p* '?X '?Y) (list *q* '?X)) *m*)))",
     "(callf (quote assertion-fi-formula) (list (find-assertion-cycl (list #$implies (list #$and (list *p* '?X '?Y) (list *p* '?Y '?Z)) (list *r* '?X '?Z)) *m*)))")
step('unassert',C('fi-unassert-int','(list *p* *tb* *tc*)','*m*'),*state(),C('fi-unassert-int','(list *p* *tb* *tc*)','*m*'),C('fi-unassert-int','(list *q* *ta*)','*m*'),C('fi-unassert-int','(list *p* *ta* 7)','*m*'),C('fi-unassert-int','7','*m*'),*state())
DS="(list (callf (quote assertion-direction) (list (find-assertion-cycl %s *m*))) (callf (quote assertion-strength) (list (find-assertion-cycl %s *m*))))"
def RA(f,*more): return C('fi-reassert-int',f,'*m*',*more)
# fi-reassert-int: all four arguments are needed; it changes what is there
step('reassert',A('(list *p* *tb* *tc*)'),RA('(list *p* *tb* *tc*)'),RA('(list *p* *tb* *tc*)',':default'),RA('(list *p* *tb* *tc*)',':default',':backward'),DS%(('(list *p* *tb* *tc*)',)*2),
     RA('(list *p* *te* *te*)',':default',':forward'),RA('(list *p* *ta* 7)',':default',':forward'),*state(),
     RA('(list *p* *ta* *tb*)',':monotonic',':forward'),DS%(('(list *p* *ta* *tb*)',)*2),RA('(list *q* *ta*)',':default',':backward'),DS%(('(list *q* *ta*)',)*2),
     RA('(list *p* *ta* *tb*)',':bogus',':forward'),RA('(list *p* *ta* *tb*)',':default',':sideways'),RA('7',':default',':forward'),C('fi-reassert-int','(list *p* *ta* *tb*)','7',':default',':forward'),
     RA('(list *p* *tb* *tc*)',':default',':forward'),DS%(('(list *p* *tb* *tc*)',)*2),*state())
step('rename',"(nm %s)"%C('fi-rename-int','*tb*','"ClycFiBee"'),'(nm *tb*)',FN('ClycFiB'),FN('ClycFiBee'),"(nm %s)"%C('fi-rename-int','*tc*','"ClycFiBee"'),'(equal (nm *tc*) "ClycFiC")',C('fi-rename-int','*tc*','"Clyc Fi bad"'),'(equal (nm *tc*) "ClycFiC")',C('fi-rename-int','7','"ClycFiSeven"'),"(nm %s)"%C('fi-rename-int','*tc*','"ClycFiCee"'),*state())
# the KE layer
step('ke',FN('ClycFiK'),C('ke-create-now','"ClycFiK"'),'(progn (csetq *k* (find-constant "ClycFiK")) (nm *k*))',"(nm %s)"%"(callf (quote ke-create-now) (list \"ClycFiK\"))",
     C('ke-assert-now','(list #$isa *k* *tt*)','*m*'),C('ke-assert-now','(list *p* *k* *ta*)','*m*',':default',':forward'),C('ke-assert-now','(list *p* *k* 7)','*m*'),C('ke-assert-wff-now','(list *p* *ta* *k*)','*m*'),C('ke-assert-wff-now','(list *p* *ta* 7)','*m*'),*state())
step('ke2',C('ke-unassert-now','(list *p* *k* *ta*)','*m*'),C('ke-unassert-now','(list *p* *k* *ta*)','*m*'),*state(),C('ke-unassert-assertion-now','(find-assertion-cycl (list *p* *ta* *k*) *m*)'),*state(),C('ke-kill-now','*k*'),FN('ClycFiK'),*state())
# the template questions. cyc-query is asked without properties only: the
# server's ignores them (a rule depth, :max-number and :return all change
# nothing there), Clyc's uses them.
D1="(quote (:max-transformation-depth 1))"
step('tmpl',SQ(C('ask-template',"'?X",P,'*m*')),SQ(C('ask-template',"'(?Y ?X)",P,'*m*')),SQ(C('ask-template',"'(?X :is ?Y)","(list *r* '?X '?Y)",'*m*','1')),"(length %s)"%C('ask-template',"'?X",P,'*m*','nil','1'),
     SQ(C('ask-variable',"'?X",P,'*m*')),SQ(C('ask-variable',"'?Y","(list *r* '?X '?Y)",'*m*','1')),SQ(C('query-variable',"'?X",P,'*m*')),SQ(C('query-template',"'(?X)",P,'*m*')),
     SQ(C('query-template',"'(?Y ?X)","(list *r* '?X '?Y)",'*m*',D1)),SQ(C('query-variable',"'?X","(list *r* '?X '?Y)",'*m*',D1)),SQ(C('query-template',"'?X","(list *q* '?X)",'*m*')),
     SQ(C('cyc-query',"(list *r* '?X '?Y)",'*m*')),SQ(C('cyc-query',P,'*m*')),C('cyc-query','(list *p* *ta* *ta*)','*m*'),C('cyc-query','(list *p* *ta* *tb*)','*m*'),SQ(C('ask-template',"'?X",'(list *p* *ta* *tb*)','*m*')),SQ(C('ask-template',"'(#$isa ?X ?Y)",P,'*m*')))
step('kill',*[C('fi-kill-int','(find-constant "%s")'%n) for n in ['clycFiR','clycFiQ','clycFiP','ClycFiE','ClycFiD','ClycFiCee','ClycFiBee','ClycFiA','ClycFiT','ClycFiX','ClycFiM']],FN('ClycFiA'),C('fi-kill-int','(find-constant "ClycFiA")'),C('fi-kill-int','7'))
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

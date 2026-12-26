# mksampkillnart.py [SEED [NAME]]: kill stored function terms (steps test
# NAME, default sampkillnart). 100 stored terms with constant arguments only
# are killed one after another with (cyc-kill (find-nart ...)); printed: the
# result and the changes in assertions, deductions, function terms and
# constants. Only constants reach the server.
import re,sys,random
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
seed=int(sys.argv[1]) if len(sys.argv)>1 else 1
name=sys.argv[2] if len(sys.argv)>2 else 'sampkillnart'
pat=re.compile(r"^\(ke-assert '\(#\$termOfUnit \((#\$[A-Za-z0-9_-]+)((?: #\$[A-Za-z0-9_-]+)+)\) \(")
terms=[]
for line in open('/home/blake/Backup/Cyc/opencyc-4.0-kb.lisp',encoding='latin-1'):
    if not line.startswith("(ke-assert '(#$termOfUnit (#$"): continue
    m=pat.match(line)
    if m: terms.append('(%s%s)'%(m.group(1),m.group(2)))
terms=sorted(set(terms)); r=random.Random(seed); r.shuffle(terms)
steps=['(csetq *a0* 0)','(csetq *d0* 0)','(csetq *n0* 0)','(csetq *c0* 0)']
for k,t in enumerate(terms[:100],1):
    steps+=['(csetq *a0* (assertion-count))','(csetq *d0* (deduction-count))','(csetq *n0* (nart-count))','(csetq *c0* (constant-count))',
      '(pr (list :k%d (quote %s) (fif (find-nart (quote %s)) (cyc-kill (find-nart (quote %s))) :gone) (- (assertion-count) *a0*) (- (deduction-count) *d0*) (- (nart-count) *n0*) (- (constant-count) *c0*)))'%(k,t,t,t)]
open(T+name+'-steps.txt','w').write('\n'.join(steps)+'\n')
hdr=['(in-package :clyc)',';; The same steps as %s-server.subl, both made from %s-steps.txt. Compare the (:TAG ...) lines.'%(name,name),
'(setf *inference-debug?* nil *print-circle* nil *print-pretty* nil *read-default-float-format* (quote double-float))',
"(defmacro pr (form) `(handler-case (print ,form) (error (e) (print (list :error ',(second form) (remove #\\Newline (princ-to-string e)))))))",
'(defvar *a0* 0) (defvar *d0* 0) (defvar *n0* 0) (defvar *c0* 0)']
open(T+name+'-clyc.lisp','w').write('\n'.join(hdr+steps)+'\n')
open(T+name+'-server.subl','w').write('\n'.join(l.replace('(pr ','(print ',1) if l.startswith('(pr ') else l for l in steps)+'\n(halt-cyc-image)\n')
print(len(terms),'terms; 100 kills written')

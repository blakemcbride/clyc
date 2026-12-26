# mksampkill.py [SEED [NAME [LO HI [any]]]]: kill stored constants one after another and print
# the change in the numbers of assertions, deductions, function terms and
# constants after each (steps test NAME, default sampkill). It compares what a
# kill takes with it on the two systems without naming any of it. The terms
# are drawn from the constants with 5 to 80 mentions in the KB text.
import re,sys,random,collections
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
seed=int(sys.argv[1]) if len(sys.argv)>1 else 1
LO=int(sys.argv[3]) if len(sys.argv)>3 else 5
HI=int(sys.argv[4]) if len(sys.argv)>4 else 80
name=sys.argv[2] if len(sys.argv)>2 else 'sampkill'
count=collections.Counter()
tok=re.compile(r'#\$[A-Za-z0-9_-]+')
strings=re.compile(r'"(?:[^"\\]|\\.)*"')
for line in open('/home/blake/Backup/Cyc/opencyc-4.0-kb.lisp',encoding='latin-1'):
    for t in tok.findall(strings.sub('""',line)): count[t]+=1
KIND=sys.argv[5] if len(sys.argv)>5 else 'plain'   # 'any': predicates, functions and microtheories too
cands=sorted(t for t,n in count.items() if LO<=n<=HI and (KIND=='any' or (re.match(r'#\$[A-Z]',t) and not t.endswith('Mt') and not t.endswith('Fn'))))
r=random.Random(seed); r.shuffle(cands)
steps=['(csetq *a0* 0)','(csetq *d0* 0)','(csetq *n0* 0)','(csetq *c0* 0)']
for k,t in enumerate(cands[:120],1):
    steps+=['(csetq *a0* (assertion-count))','(csetq *d0* (deduction-count))','(csetq *n0* (nart-count))','(csetq *c0* (constant-count))',
            '(pr (list :k%d (quote %s) (cyc-kill (find-constant "%s")) (- (assertion-count) *a0*) (- (deduction-count) *d0*) (- (nart-count) *n0*) (- (constant-count) *c0*)))'%(k,t[2:],t[2:])]
open(T+name+'-steps.txt','w').write('\n'.join(steps)+'\n')
hdr=['(in-package :clyc)',';; The same steps as %s-server.subl, both made from %s-steps.txt. Compare the (:TAG ...) lines.'%(name,name),
'(setf *inference-debug?* nil *print-circle* nil *print-pretty* nil *read-default-float-format* (quote double-float))',
"(defmacro pr (form) `(handler-case (print ,form) (error (e) (print (list :error ',(second form) (remove #\\Newline (princ-to-string e)))))))",
'(defvar *a0* 0) (defvar *d0* 0) (defvar *n0* 0) (defvar *c0* 0)']
open(T+name+'-clyc.lisp','w').write('\n'.join(hdr+steps)+'\n')
open(T+name+'-server.subl','w').write('\n'.join(l.replace('(pr ','(print ',1) if l.startswith('(pr ') else l for l in steps)+'\n(halt-cyc-image)\n')
print(len(cands), 'candidates; 120 kills written')

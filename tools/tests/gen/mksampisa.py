# mksampisa.py [SEED [NAME]]: a fresh constant is made an instance of a
# stored collection, and what follows is counted (steps test NAME, default
# sampisa). For 100 collections (constants that are the first argument of a
# stored #$genls fact): create a constant, assert (#$isa <new> <collection>)
# in #$BaseKB, print the result, the change in assertions and deductions, the
# number of #$isa answers for the new term, then kill it and print the
# changes again. It compares the forward rules and hooks that an #$isa fact
# sets off on the two systems. Only constants reach the server.
import re,sys,random
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
seed=int(sys.argv[1]) if len(sys.argv)>1 else 1
name=sys.argv[2] if len(sys.argv)>2 else 'sampisa'
PRED={'genls':'#$genls','genlMt':'#$genlMt','genlPreds':'#$genlPreds'}.get(sys.argv[3] if len(sys.argv)>3 else '','#$isa')   # third argument genls, genlMt or genlPreds: a fresh spec of a stored collection, microtheory or predicate
POOL=PRED if PRED!='#$isa' else '#$genls'
pat=re.compile(r"^\(ke-assert '\(%s (#\$[A-Za-z0-9_-]+) #\$[A-Za-z0-9_-]+\) "%re.escape(POOL))
cols=set()
for line in open('/home/blake/Backup/Cyc/opencyc-4.0-kb.lisp',encoding='latin-1'):
    if line.startswith("(ke-assert '(%s #$"%POOL):
        m=pat.match(line)
        if m: cols.add(m.group(1))
cols=sorted(cols); r=random.Random(seed); r.shuffle(cols)
steps=['(csetq *a0* 0)','(csetq *d0* 0)','(csetq *c* nil)']
d='(- (assertion-count) *a0*) (- (deduction-count) *d0*)'
for k,c in enumerate(cols[:100],1):
    steps+=['(csetq *c* (cyc-create-new-ephemeral "ClycSampIsa%d"))'%k,'(csetq *a0* (assertion-count))','(csetq *d0* (deduction-count))',
      '(pr (list :i%d (quote %s) (cyc-assert (list %s *c* %s) #$BaseKB) %s (length (new-cyc-query (list %s *c* (quote ?X)) #$EverythingPSC)) (cyc-kill *c*) %s))'%(k,c,PRED,c,d,PRED,d)]
open(T+name+'-steps.txt','w').write('\n'.join(steps)+'\n')
hdr=['(in-package :clyc)',';; The same steps as %s-server.subl, both made from %s-steps.txt. Compare the (:TAG ...) lines.'%(name,name),
'(setf *inference-debug?* nil *print-circle* nil *print-pretty* nil *read-default-float-format* (quote double-float))',
"(defmacro pr (form) `(handler-case (print ,form) (error (e) (print (list :error ',(second form) (remove #\\Newline (princ-to-string e)))))))",
'(defvar *a0* 0) (defvar *d0* 0) (defvar *c* nil)']
open(T+name+'-clyc.lisp','w').write('\n'.join(hdr+steps)+'\n')
open(T+name+'-server.subl','w').write('\n'.join(l.replace('(pr ','(print ',1) if l.startswith('(pr ') else l for l in steps)+'\n(halt-cyc-image)\n')
print(len(cols),'collections; 100 written')

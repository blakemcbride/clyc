# mksampmerge.py [SEED [NAME]]: merge pairs of stored constants and count
# what changes (steps test NAME, default sampmerge). A pair is two instances
# of one stored collection (asserted #$isa), each with 5 to 60 mentions in
# the KB text. For 80 pairs: (cyc-merge A B), then the changes in assertions,
# deductions, function terms and constants, whether A is gone, and the number
# of #$isa answers for B. Only constants reach the server.
import re,sys,random,collections
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
seed=int(sys.argv[1]) if len(sys.argv)>1 else 1
name=sys.argv[2] if len(sys.argv)>2 else 'sampmerge'
count=collections.Counter(); inst=collections.defaultdict(list)
tok=re.compile(r'#\$[A-Za-z0-9_-]+'); strings=re.compile(r'"(?:[^"\\]|\\.)*"')
PREDS=len(sys.argv)>3 and sys.argv[3]=='preds'   # third argument 'preds': pairs of predicates
pat=re.compile(r"^\(ke-assert '\(#\$isa (#\$[%s][A-Za-z0-9_-]*) (#\$[A-Z][A-Za-z0-9_-]*)\) "%('a-z' if PREDS else 'A-Z'))
for line in open('/home/blake/Backup/Cyc/opencyc-4.0-kb.lisp',encoding='latin-1'):
    for t in tok.findall(strings.sub('""',line)): count[t]+=1
    m=pat.match(line)
    if m: inst[m.group(2)].append(m.group(1))
r=random.Random(seed)
cols=sorted(c for c,l in inst.items() if 2<=len(set(l))<=40); r.shuffle(cols)
used=set(); pairs=[]
for c in cols:
    cand=[t for t in sorted(set(inst[c])) if 5<=count[t]<=60 and t not in used and not t.endswith('Mt') and not t.endswith('Fn')]
    if len(cand)<2: continue
    a,b=r.sample(cand,2); used.update((a,b)); pairs.append((a,b,c))
    if len(pairs)>=80: break
steps=['(csetq *a0* 0)','(csetq *d0* 0)','(csetq *n0* 0)','(csetq *c0* 0)']
for k,(a,b,c) in enumerate(pairs,1):
    steps+=['(csetq *a0* (assertion-count))','(csetq *d0* (deduction-count))','(csetq *n0* (nart-count))','(csetq *c0* (constant-count))',
      '(pr (list :m%d (quote (%s %s)) (cyc-merge (find-constant "%s") (find-constant "%s")) (- (assertion-count) *a0*) (- (deduction-count) *d0*) (- (nart-count) *n0*) (- (constant-count) *c0*) (null (find-constant "%s")) (length (new-cyc-query (list #$isa (find-constant "%s") (quote ?X)) #$EverythingPSC))))'%(k,a,b,a[2:],b[2:],a[2:],b[2:])]
open(T+name+'-steps.txt','w').write('\n'.join(steps)+'\n')
hdr=['(in-package :clyc)',';; The same steps as %s-server.subl, both made from %s-steps.txt. Compare the (:TAG ...) lines.'%(name,name),
'(setf *inference-debug?* nil *print-circle* nil *print-pretty* nil *read-default-float-format* (quote double-float))',
"(defmacro pr (form) `(handler-case (print ,form) (error (e) (print (list :error ',(second form) (remove #\\Newline (princ-to-string e)))))))",
'(defvar *a0* 0) (defvar *d0* 0) (defvar *n0* 0) (defvar *c0* 0)']
open(T+name+'-clyc.lisp','w').write('\n'.join(hdr+steps)+'\n')
open(T+name+'-server.subl','w').write('\n'.join(l.replace('(pr ','(print ',1) if l.startswith('(pr ') else l for l in steps)+'\n(halt-cyc-image)\n')
print(len(cols),'collections;',len(pairs),'pairs written')

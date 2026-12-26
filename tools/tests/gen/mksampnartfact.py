# mksampnartfact.py [SEED [NAME]]: remove and re-assert a stored fact about a
# function term (steps test NAME, default sampnartfact). 100 stored facts
# (P (F a ...) c) with constant arguments only, P any predicate but
# #$termOfUnit: cyc-unassert in its microtheory, the changes in assertions,
# deductions and function terms, cyc-assert again, the changes again. Only
# constants reach the server.
import re,sys,random
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
seed=int(sys.argv[1]) if len(sys.argv)>1 else 1
name=sys.argv[2] if len(sys.argv)>2 else 'sampnartfact'
c=r'#\$[A-Za-z0-9_-]+'
pat=re.compile(r"^\(ke-assert '\((%s) \((%s)((?: %s)+)\) (%s)\) (%s) :(\w+) :(\w+)\)$"%(c,c,c,c,c))
facts=[]
for line in open('/home/blake/Backup/Cyc/opencyc-4.0-kb.lisp',encoding='latin-1'):
    if not line.startswith("(ke-assert '(#$") or '(#$' not in line[15:60]: continue
    m=pat.match(line.rstrip())
    if m and m.group(1)!='#$termOfUnit' and m.group(7)=='forward': facts.append(m.groups())
r=random.Random(seed); r.shuffle(facts)
seen=set(); steps=['(csetq *a0* 0)','(csetq *d0* 0)','(csetq *n0* 0)']
d='(- (assertion-count) *a0*) (- (deduction-count) *d0*) (- (nart-count) *n0*)'
k=0
first=[]; rest=[]
for fact in facts:
    (rest if fact[0] in seen else first).append(fact); seen.add(fact[0])
for p,f,args,v,mt,strength,direction in first+rest:      # one fact of each predicate first
    k+=1
    s='(list %s (list %s%s) %s)'%(p,f,args,v)
    steps+=['(csetq *a0* (assertion-count))','(csetq *d0* (deduction-count))','(csetq *n0* (nart-count))',
      '(pr (list :t%d (quote (%s (%s%s) %s)) (cyc-unassert %s %s) %s (cyc-assert %s %s (quote (:strength :%s))) %s))'%(k,p,f,args,v,s,mt,d,s,mt,strength,d)]
    if k>=100: break
open(T+name+'-steps.txt','w').write('\n'.join(steps)+'\n')
hdr=['(in-package :clyc)',';; The same steps as %s-server.subl, both made from %s-steps.txt. Compare the (:TAG ...) lines.'%(name,name),
'(setf *inference-debug?* nil *print-circle* nil *print-pretty* nil *read-default-float-format* (quote double-float))',
"(defmacro pr (form) `(handler-case (print ,form) (error (e) (print (list :error ',(second form) (remove #\\Newline (princ-to-string e)))))))",
'(defvar *a0* 0) (defvar *d0* 0) (defvar *n0* 0)']
open(T+name+'-clyc.lisp','w').write('\n'.join(hdr+steps)+'\n')
open(T+name+'-server.subl','w').write('\n'.join(l.replace('(pr ','(print ',1) if l.startswith('(pr ') else l for l in steps)+'\n(halt-cyc-image)\n')
print(len(facts),'facts;',k,'written;',len(seen),'predicates')

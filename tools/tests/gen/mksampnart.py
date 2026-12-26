# mksampnart.py [SEED [NAME]]: make new function terms and print what comes
# with each (steps test NAME, default sampnart). For 100 reifiable functions
# that have two stored terms with constant arguments only, a new term is made
# from the arguments of one with one argument taken from the other, by
# asserting a comment on it in #$BaseKB. Printed: the assert's result, the
# change in assertions, deductions and function terms, the numbers of #$isa
# and #$genls answers for the term, and the same changes after the comment is
# removed again. Only constants and plain function names reach the server.
# With a third argument 'wild' the replaced argument is any constant that
# occurs in some stored term, so most of the new terms are ill-typed.
import re,sys,random,collections
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
seed=int(sys.argv[1]) if len(sys.argv)>1 else 1
name=sys.argv[2] if len(sys.argv)>2 else 'sampnart'
WILD=len(sys.argv)>3 and sys.argv[3]=='wild'   # the replaced argument comes from a term of any function
pat=re.compile(r"^\(ke-assert '\(#\$termOfUnit \((#\$[A-Za-z0-9_-]+)((?: #\$[A-Za-z0-9_-]+)+)\) \(")
byfn=collections.defaultdict(list)
for line in open('/home/blake/Backup/Cyc/opencyc-4.0-kb.lisp',encoding='latin-1'):
    if not line.startswith("(ke-assert '(#$termOfUnit (#$"): continue
    m=pat.match(line)
    if m: byfn[m.group(1)].append(tuple(m.group(2).split()))
r=random.Random(seed)
pool=sorted({a for l in byfn.values() for t in l for a in t})
fns=sorted(f for f,l in byfn.items() if len(l)>=2); r.shuffle(fns)
steps=['(csetq *a0* 0)','(csetq *d0* 0)','(csetq *n0* 0)']
made=0
for f in fns:
    if made>=100: break
    have=set(byfn[f]); new=None
    for _ in range(30):
        a,b=r.sample(byfn[f],2)
        if len(a)!=len(b): continue
        i=r.randrange(len(a)); c=list(a); c[i]=r.choice(pool) if WILD else b[i]; c=tuple(c)
        if c not in have: new=c; break
    if not new: continue
    made+=1
    nat='(list %s %s)'%(f,' '.join(new))
    d='(- (assertion-count) *a0*) (- (deduction-count) *d0*) (- (nart-count) *n0*)'
    steps+=['(csetq *a0* (assertion-count))','(csetq *d0* (deduction-count))','(csetq *n0* (nart-count))',
      '(pr (list :n%d (quote (%s %s)) (cyc-assert (list #$comment %s "Clyc sample term.") #$BaseKB) %s (length (new-cyc-query (list #$isa %s (quote ?X)) #$EverythingPSC)) (length (new-cyc-query (list #$genls %s (quote ?X)) #$EverythingPSC)) (cyc-unassert (list #$comment %s "Clyc sample term.") #$BaseKB) %s))'%(made,f,' '.join(new),nat,d,nat,nat,nat,d)]
open(T+name+'-steps.txt','w').write('\n'.join(steps)+'\n')
hdr=['(in-package :clyc)',';; The same steps as %s-server.subl, both made from %s-steps.txt. Compare the (:TAG ...) lines.'%(name,name),
'(setf *inference-debug?* nil *print-circle* nil *print-pretty* nil *read-default-float-format* (quote double-float))',
"(defmacro pr (form) `(handler-case (print ,form) (error (e) (print (list :error ',(second form) (remove #\\Newline (princ-to-string e)))))))",
'(defvar *a0* 0) (defvar *d0* 0) (defvar *n0* 0)']
open(T+name+'-clyc.lisp','w').write('\n'.join(hdr+steps)+'\n')
open(T+name+'-server.subl','w').write('\n'.join(l.replace('(pr ','(print ',1) if l.startswith('(pr ') else l for l in steps)+'\n(halt-cyc-image)\n')
print(len(fns),'functions;',made,'terms written')

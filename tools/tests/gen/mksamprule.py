import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name=sys.argv[2] if len(sys.argv)>2 else 'samprule'
terms=[]
def tok(s): return re.findall(r'\(|\)|"[^"]*"|[^\s()]+',s)
def parse(ts):
    t=ts.pop(0)
    if t=='(':
        l=[]
        while ts[0]!=')': l.append(parse(ts))
        ts.pop(0); return l
    return t
def emit(x):
    if isinstance(x,list): return '(list '+' '.join(emit(y) for y in x)+')'
    if x.startswith('?') or x.startswith(':'): return '(quote %s)'%x if x.startswith('?') else x
    if x.startswith('#$') or x.startswith('"') or re.match(r'^-?\d',x): return x
    if x.startswith('`'): return '(quote %s)'%x[1:]
    return '*%s*'%x
def S(s): return emit(parse(tok(s)))
def A(s,mt='m',props=''): return '(cyc-assert %s %s%s)'%(S(s),emit(mt), ' (quote %s)'%props if props else '')
def U(s,mt='m'): return '(cyc-unassert %s %s)'%(S(s),emit(mt))
def Q(s,mt='m',props=''): return '(length (new-cyc-query %s %s%s))'%(S(s),(S(mt) if mt.startswith('(') else emit(mt)),' (quote %s)'%props if props else '')
steps=[]
def step(tag,*forms): steps.append('(pr (list :%s %s))'%(tag,' '.join(forms)))
UV='#$UniversalVocabularyMt'
D1='(:max-transformation-depth 1)'
FW='(:direction :forward)'
def N(pred,mt='m'): return Q('(%s ?X ?Y)'%pred,mt)
D0='(:max-transformation-depth 0)'
def props(t,d=0): return '(quote (:return (:template %s) :max-transformation-depth %d))'%(t,d)
def R(q,t='?X',d=0,mt='m'): return '(sort (mapcar (function prin1-to-string) (new-cyc-query %s %s %s)) (function string<))'%(S(q),emit(mt),props(t,d))
# mksamprule.py [SEED [NAME]]: stored forward rules removed and asserted again,
# with the change in the numbers of assertions and deductions after each (steps
# test NAME, default samprule). It compares what goes with a rule and what
# forward inference draws again from it.
import random
seed=int(sys.argv[1]) if len(sys.argv)>1 else 1
pat=re.compile(r"^\(ke-assert '(\(#\$implies .*\)) (#\$[A-Za-z0-9_-]+) :(default|monotonic) :forward\)$")
rules=[]
for line in open('/home/blake/Backup/Cyc/opencyc-4.0-kb.lisp',encoding='latin-1'):
    m=pat.match(line.rstrip('\n'))
    if not m: continue
    f=m.group(1)
    if '"' in f or '`' in f or ',' in f or ' . ' in f or len(f)>400: continue
    if f.count('(')!=f.count(')'): continue
    # every token must be a parenthesis, a constant, a variable or a number: a
    # bare symbol (the function name in a #$SubLQuoteFn term) would be written
    # as a variable, which is unbound on the server and sends it into an error
    # loop (47 GB of output on 2026-12-25)
    if any(not re.match(r'^(\(|\)|#\$[A-Za-z0-9_-]+|\?[A-Za-z0-9_-]+|-?\d+(\.\d+)?)$',t) for t in tok(f)): continue
    rules.append((f,m.group(2),m.group(3)))
r=random.Random(seed); r.shuffle(rules)
k=0
for fact,mt,strength in rules[:70]:
    k+=1
    steps.append('(csetq *a0* (assertion-count))')
    steps.append('(csetq *d0* (deduction-count))')
    DA='(- (assertion-count) *a0*)'; DD='(- (deduction-count) *d0*)'
    step('r%d'%k, S(fact), U(fact,mt), DA, DD, A(fact,mt,'(:strength :%s :direction :forward)'%strength), DA, DD)
creates=['(csetq *%s* (cyc-create-new-ephemeral "%s"))'%t for t in terms]
body=creates+steps
open(T+name+'-steps.txt','w').write('\n'.join(body)+'\n')
hdr=['(in-package :clyc)',';; The same steps as %s-server.subl, both made from %s-steps.txt. Compare the (:TAG ...) lines.'%(name,name),
'(setf *inference-debug?* nil *print-circle* nil *print-pretty* nil *read-default-float-format* (quote double-float))',
"(defmacro pr (form) `(handler-case (print ,form) (error (e) (print (list :error ',(second form) (remove #\\Newline (princ-to-string e)))))))",
' '.join('(defvar *%s* nil)'%v for v,_ in terms)+' (defvar *a0* 0) (defvar *d0* 0)']
open(T+name+'-clyc.lisp','w').write('\n'.join(hdr+body)+'\n')
open(T+name+'-server.subl','w').write('\n'.join(l.replace('(pr ','(print ',1) if l.startswith('(pr ') else l for l in body)+'\n(halt-cyc-image)\n')


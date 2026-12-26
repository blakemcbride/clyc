# mksampas.py [SEED [NAME]]: forms test NAME (default sampas) that finds
# stored assertions drawn at random from the KB text and calls the assertion
# accessor functions on them: facts with constant arguments, facts with
# function terms, and rules. Only constants and variables reach the server.
import re,sys,random
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
seed=int(sys.argv[1]) if len(sys.argv)>1 else 1
name=sys.argv[2] if len(sys.argv)>2 else 'sampas'
line=re.compile(r"^\(ke-assert '(\(.*\)) (#\$[A-Za-z][A-Za-z0-9_-]*) :(default|monotonic) :(forward|backward|code)\)$")
ok=re.compile(r"^[A-Za-z0-9_#$?() .:-]*$")
flat=[]; nat=[]; rule=[]; known=set()
isa=re.compile(r"^\(ke-assert '\(#\$isa (#\$[A-Za-z][A-Za-z0-9_-]*) ")
for l in open('/home/blake/Backup/Cyc/opencyc-4.0-kb.lisp',errors='replace'):
    k=isa.match(l)
    if k: known.add(k.group(1))
    m=line.match(l.rstrip('\n'))
    if not m or '"' in l: continue
    f,mt=m.group(1),m.group(2)
    if not ok.match(f) or len(f)>400: continue
    if f.startswith('(#$implies'): rule.append((f,mt))
    elif '?' in f: continue
    elif f.count('(')==1: flat.append((f,mt))
    elif f.count('(')<=3: nat.append((f,mt))
r=random.Random(seed)
name_=re.compile(r'#\$[A-Za-z][A-Za-z0-9_-]*')
def draw(pool,n):
    got=[]
    for x in r.sample(pool,min(len(pool),n*2)):
        if all(c in known for c in name_.findall(x[0]+' '+x[1])): got.append(x)
        if len(got)==n: break
    return got
out=[]
def f(s): out.append(s)
for f_,mt in draw(flat,150)+draw(nat,80)+draw(rule,80):
    q="(quote %s)"%f_
    a='(find-assertion-cycl %s %s)'%(q,mt)
    f('(clet ((a %s)) (list (list 1 (assertion-p a)) (list 2 (assertion-direction a)) (list 3 (assertion-truth a)) (list 4 (assertion-strength a)) (list 5 (asserted-assertion? a)) (list 6 (deduced-assertion? a)) (list 7 (forward-assertion? a)) (list 8 (backward-assertion? a)) (list 9 (code-assertion? a)) (list 10 (assertion-has-dependents-p a)) (list 11 (assertion-has-meta-assertions? a)) (list 12 (valid-assertion? a)) (list 13 (length (assertion-arguments a)))))'%a)
    f('(assertion-id %s)'%a)
    f('(clet ((a %s)) (list (list 1 (asserted-by a)) (list 2 (asserted-when a)) (list 3 (asserted-why a)) (list 4 (asserted-second a))))'%a)
    f('(list 1 (assertion-el-formula %s))'%a)
    f('(list 1 (assertion-formula %s))'%a)
    f('(list 1 (assertion-hl-formula %s))'%a)
    f('(list 1 (assertion-fi-formula %s))'%a)
    f('(list 1 (assertion-el-ist-formula %s))'%a)
    f('(list 1 (assertion-cnf %s))'%a)
    f('(list 1 (assertion-cons %s))'%a)
    f('(list 1 (assertion-variable-names %s))'%a)
    f('(assertion-mt %s)'%a)
    f('(clet ((a %s)) (list (list 1 (eq a (find-assertion-any-mt %s))) (list 2 (eq a (find-gaf %s %s))) (list 3 (cnot (null (find-gaf-any-mt %s)))) (list 4 (eq a (find-assertion-by-id (assertion-id a))))))'%(a,q,q,mt,q))
    f('(list (list 1 (el-wff? %s %s)) (list 2 (cycl-sentence? %s)) (list 3 (el-wff-syntax? %s)))'%(q,mt,q,q))
    f('(sentence-free-variables %s)'%q)   # alone: the order differs and does not matter
    f('(list 1 (cnf-formula (assertion-cnf %s)))'%a)
    f('(clet ((a %s)) (list (list 1 (gaf-predicate a)) (list 2 (gaf-arg1 a)) (list 3 (gaf-arg a 2)) (list 4 (gaf-formula a))))'%a)
    c=re.findall(r'#\$[A-Za-z][A-Za-z0-9_-]*',f_)
    f('(clet ((a %s)) (list (list 1 (assertion-mentions-term? a %s)) (list 2 (assertion-mentions-term? a #$Dog)) (list 3 (assertion-mentions-term? a %s))))'%(a,c[-1],mt))
open(T+name+'-forms.txt','w').write('\n'.join(out)+'\n')
print(len(out),'forms',len(flat),len(nat),len(rule))

# tms-mkprobe.py NAME OUT < lines "TAG | form form ..." : a probe on the terms of test NAME after its setup step. Forms: +(s) assert, +F(s) forward, -(s) unassert, ?(s) ask at depth 0, ?N(s) at depth N, E the last error, D the assertions on the predicates; +@ma(s) and ?@MtName(s) name the microtheory
import sys,re
T='/home/blake/Backup/Cyc/clyc/tools/tests/'; import os; S=os.environ.get('TMS_SCRATCH','/tmp/tms-scratch')+'/'
name,out=sys.argv[1:3]
spec=[l.rstrip('\n') for l in sys.stdin if l.strip()]
def E(s,terms):
    toks=re.split(r'(\(|\)|\s+)',s); res=[]
    for t in toks:
        if t in terms: res.append('*%s*'%t)
        elif t.startswith('?'): res.append("(quote %s)"%t)
        elif t=='(': res.append('(list ')
        else: res.append(t)
    return ''.join(res)
for kind,ext,pr in (('server','subl','print'),('clyc','lisp','pr')):
    L=open(T+'%s-%s.%s'%(name,kind,ext)).read().split('\n')
    k=[i for i,l in enumerate(L) if '(list :setup ' in l][0]
    kill=[l for l in L if '(list :kill ' in l][0]
    terms=set(re.findall(r'\(csetq \*(\w+)\* \(cyc-create',' '.join(L)))
    res=L[:k+1]
    for line in spec:
        tag,rest=line.split('|',1); forms=[]
        for m in re.finditer(r'(\+F|\+|-|\?(\d?)|E|D)(?:@(\w+))?(?:\s*(\((?:[^()]|\((?:[^()]|\((?:[^()]|\([^()]*\))*\))*\))*\)))?',rest):
            op,d,mt,s=m.group(1),m.group(2),m.group(3),m.group(4); mt=('#$'+mt if mt and mt[0].isupper() else '*%s*'%(mt or 'm'))
            if op=='E': forms.append("(fif (boundp (quote *fi-error*)) *fi-error* :unbound)")
            elif op=='D': forms.append("(clet ((r nil)) (cdolist (tm (list *p0* *p1* *p2* *p3* *r0* *r1*)) (cdolist (a (all-term-assertions tm)) (pwhen (cor (atom (assertion-el-formula a)) (cnot (member (car (assertion-el-formula a)) (list #$isa #$arity)))) (cpush (list (assertion-el-formula a) (assertion-mt a) (length (assertion-arguments a))) r)))) r)" if kind=='server' else "(let ((r nil)) (dolist (tm (list *p0* *p1* *p2* *p3* *r0* *r1*)) (dolist (a (all-term-assertions tm)) (unless (member (car (assertion-el-formula a)) (list #$isa #$arity)) (pushnew (list (assertion-el-formula a) (assertion-mt a) (length (assertion-arguments a))) r :test (function equal))))) r)")
            elif op=='+': forms.append("(callf (quote cyc-assert) (list %s %s))"%(E(s,terms),mt))
            elif op=='+F': forms.append("(callf (quote cyc-assert) (list %s %s (quote (:direction :forward))))"%(E(s,terms),mt))
            elif op=='-': forms.append("(callf (quote cyc-unassert) (list %s %s))"%(E(s,terms),mt))
            else: forms.append("(callf (quote new-cyc-query) (list %s %s (quote (:max-transformation-depth %s))))"%(E(s,terms),mt,d or '0'))
        res.append('(%s (list :Q%s %s))'%(pr,tag.strip(),' '.join(forms)))
    res+=[kill]+(['(halt-cyc-image)'] if kind=='server' else [])
    open(S+out+'.'+ext,'w').write('\n'.join(res)+'\n')

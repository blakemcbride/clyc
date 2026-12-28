# mkprobe.py NAME OUT < lines "TAG | form form ..." using A(..) U(..) N(..) shorthand:  +(s) assert, +F(s) forward, -(s) unassert, ?(s) ask depth 0, ?1(s) depth 1, E error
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
        for m in re.finditer(r'(\+F|\+|-|\?(\d?)|E)(?:\s*(\((?:[^()]|\((?:[^()]|\((?:[^()]|\([^()]*\))*\))*\))*\)))?',rest):
            op,d,s=m.group(1),m.group(2),m.group(3)
            if op=='E': forms.append("(fif (boundp (quote *fi-error*)) *fi-error* :unbound)")
            elif op=='+': forms.append("(callf (quote cyc-assert) (list %s *m*))"%E(s,terms))
            elif op=='+F': forms.append("(callf (quote cyc-assert) (list %s *m* (quote (:direction :forward))))"%E(s,terms))
            elif op=='-': forms.append("(callf (quote cyc-unassert) (list %s *m*))"%E(s,terms))
            else: forms.append("(callf (quote new-cyc-query) (list %s *m* (quote (:max-transformation-depth %s))))"%(E(s,terms),d or '0'))
        res.append('(%s (list :Q%s %s))'%(pr,tag.strip(),' '.join(forms)))
    res+=[kill]+(['(halt-cyc-image)'] if kind=='server' else [])
    open(S+out+'.'+ext,'w').write('\n'.join(res)+'\n')

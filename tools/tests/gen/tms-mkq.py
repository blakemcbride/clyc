# mkq.py CUT QTAG OUT < lines "TAG DEPTH QUERY-with-terms" : replace question QTAG of a cut by the given questions (terms p0.. a.. as names, ?X variables)
import sys,re
import os; S=os.environ.get('TMS_SCRATCH','/tmp/tms-scratch')+'/'
cut,qt,out=sys.argv[1:4]
spec=[l.split(None,2) for l in sys.stdin if l.strip()]
def E(s,terms):
    toks=re.split(r'(\(|\)|\s+)',s); res=[]
    for t in toks:
        if t in terms: res.append('*%s*'%t)
        elif t.startswith('?'): res.append("(quote %s)"%t)
        elif t=='(': res.append('(list ')
        else: res.append(t)
    return ''.join(res)
for ext,pr in (('subl','print'),('lisp','pr')):
    L=open(S+cut+'.'+ext).read().split('\n')
    terms=set(re.findall(r'\(csetq \*(\w+)\* \(cyc-create',' '.join(L)))
    k=[i for i,l in enumerate(L) if '(list :%s '%qt in l][0]
    new=[]
    for tag,d,q in spec:
        if ext=='lisp': new.append('(clear-all-transformation-rule-statistics)')
        new.append('(%s (list :Q%s %s (multiple-value-list (new-cyc-query %s *m* (quote (:max-transformation-depth %s :max-time 20))))))'%(pr,tag,d,E(q,terms),d))
    L[k:k+1]=new
    open(S+out+'.'+ext,'w').write('\n'.join(L)+'\n')

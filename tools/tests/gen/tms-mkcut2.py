# mkcut2.py NAME TAG OUT IDX... : the test up to step TAG, then the questions of that step at the given indexes (as dirdiff prints them) with their answers
import sys,re
T='/home/blake/Backup/Cyc/clyc/tools/tests/'; import os; S=os.environ.get('TMS_SCRATCH','/tmp/tms-scratch')+'/'
name,tag,out=sys.argv[1:4]; idx=[int(x) for x in sys.argv[4:]]
for kind,ext in (('server','subl'),('clyc','lisp')):
    L=open(T+'%s-%s.%s'%(name,kind,ext)).read().split('\n')
    k=[i for i,l in enumerate(L) if ('(list :%s '%tag.lower()) in l.lower()][0]
    kill=[l for l in L if '(list :kill ' in l][0]
    line=L[k]
    qs=re.findall(r"\(clet \(\(r \(callf \(quote new-cyc-query\) \(list (.*?) (\*m[ab]?\*) \(quote \(:max-transformation-depth (\d) :max-time 20\)\)\)\)\)\) \(fif \(listp r\) \(length r\) r\)\)",line)
    first=line.index('(clet ((r (callf (quote new-cyc-query)')
    ops=line[:first].rstrip()+'))'
    nops=len(re.findall(r"\(callf \(quote cyc-(?:un)?assert\)",ops))
    pr='print' if kind=='server' else 'pr'
    res=L[:k]+[ops]
    for i in idx:
        q,mt,d=qs[i-1-nops]
        if kind=='clyc': res.append('(clear-all-transformation-rule-statistics)')
        res.append('(%s (list :Q%d (quote %s) (quote %s) %s (callf (quote new-cyc-query) (list %s %s (quote (:max-transformation-depth %s :max-time 20))))))'%(pr,i,q,mt,d,q,mt,d))
    res+=[kill]+(['(halt-cyc-image)'] if kind=='server' else [])
    open(S+out+'.'+ext,'w').write('\n'.join(res)+'\n')

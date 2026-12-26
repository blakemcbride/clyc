# mksampri2.py: stage 2 of the sample of rules that conclude #$isa or #$genls.
# Puts each binding list of samprix-server.txt into the conclusion on the same
# line of samprix-concl.txt and writes the closed sentences to
# sampri-queries.txt (asked with one rule step).
import re
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
def parse(s):
    out=[];stack=[out];i=0;n=len(s)
    while i<n:
        c=s[i]
        if c=='(': l=[];stack[-1].append(l);stack.append(l);i+=1
        elif c==')': stack.pop();i+=1
        elif c=='"':
            j=i+1
            while s[j]!='"': j+=2 if s[j]=='\\' else 1
            stack[-1].append(s[i:j+1]);i=j+1
        elif c.isspace(): i+=1
        else:
            j=i
            while j<n and not s[j].isspace() and s[j] not in '()': j+=1
            stack[-1].append(s[i:j]);i=j
    return out[0]
def show(x): return x if isinstance(x,str) else '('+' '.join(show(y) for y in x)+')'
concl=open(T+'samprix-concl.txt').read().split('\n')
out=[]
for k,line in enumerate(open(T+'samprix-server.txt',encoding='latin-1')):
    p=parse(line.rstrip('\n'))
    if len(p)<3 or not isinstance(p[2],list): continue
    for b in p[2]:
        sub={}
        for pair in b:
            sub[pair[0]]=show(pair[2]) if len(pair)==3 and pair[1]=='.' else show(pair[1:])
        q=re.sub(r'\?V[0-9]+',lambda m: sub.get(m.group(0),m.group(0)),concl[k])
        if '?' not in q and q not in out: out.append(q)
open(T+'sampri-queries.txt','w').write('\n'.join(out)+'\n')
open(T+'sampri-props.txt','w').write('(:max-transformation-depth 1 :max-time 20)\n')
print(len(out))

# mksampr2.py [FILE...]: stage 2 of the rule sample. Reads answer lines
# "(:A QUERY ANSWERS)" (the server's samprx-server.txt, and any other files
# given, such as Clyc's answers), puts each binding list into its query and
# writes the closed sentences to sampr-queries.txt.
import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
def parse(s):
    toks=re.findall(r'\(|\)|"(?:[^"\\]|\\.)*"|[^\s()]+',s); pos=[0]
    def rd():
        t=toks[pos[0]]; pos[0]+=1
        if t=='(':
            l=[]
            while toks[pos[0]]!=')': l.append(rd())
            pos[0]+=1; return l
        return t
    return rd()
def show(x): return '('+' '.join(show(y) for y in x)+')' if isinstance(x,list) else x
def subst(x,b): return [subst(y,b) for y in x] if isinstance(x,list) else b.get(x,x)
out=[]
for f in [T+'samprx-server.txt']+sys.argv[1:]:
    for line in open(f,encoding='latin-1'):
        line=line.strip()
        if line[:2] in ('S ','C '): line=line[2:]
        if not line.startswith('(:A '): continue
        try: a=parse(line)
        except Exception: continue
        if len(a)<3 or not isinstance(a[2],list): continue
        for ans in a[2]:
            if not isinstance(ans,list): continue
            b={}
            for pair in ans:
                # (?V . value) reads as [?V . value] or [?V f a b] for a function term
                if isinstance(pair,list) and len(pair)>=3 and pair[1]=='.': b[pair[0]]=pair[2]
                elif isinstance(pair,list) and len(pair)>=2: b[pair[0]]=pair[1:]
            s=show(subst(a[1],b))
            if '?' not in s and '\\n' not in s: out.append(s)
out=list(dict.fromkeys(out))
open(T+'sampr-queries.txt','w').write('\n'.join(out)+'\n')
open(T+'sampr-props.txt','w').write('(:max-transformation-depth 1 :max-time 20 :max-number 1)\n')
print(len(out))

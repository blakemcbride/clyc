#!/usr/bin/env python3
"""List IF forms that have no else branch, where the last form inside the then
branch is indented exactly like the then branch itself. That layout usually
means a closing parenthesis is misplaced and the last form was meant to be the
else branch."""
import sys,re,glob
exec(open(__file__.replace('iflint.py','letfix.py')).read().split('def main')[0])
def children(s,a,b,byopen):
    out=[];i=a+1
    while i<b:
        c=s[i]
        if c.isspace(): i+=1
        elif c==';': 
            j=s.find('\n',i); i=b if j<0 else j
        elif c=='(' and i in byopen: out.append((i,byopen[i])); i=byopen[i]+1
        elif c in '"':
            j=i+1
            while j<b and s[j]!='"': j+=2 if s[j]=='\\' else 1
            out.append((i,j)); i=j+1
        elif s.startswith("#'",i) or c in "'`,@": i+=1
        else:
            j=i
            while j<b and not s[j].isspace() and s[j] not in '()': j+=1
            out.append((i,j-1)); i=max(j,i+1)
    return out
def col(s,i): return i-(s.rfind('\n',0,i)+1)
n=0
for f in sorted(sys.argv[1:]):
    s=open(f).read(); forms=scan(s); byopen={a:b for a,b,_ in forms}
    for a,b,_ in forms:
        if not re.match(r'\(if\s',s[a:a+4]): continue
        ch=children(s,a,b,byopen)
        if len(ch)!=3: continue      # if, test, then  (no else)
        ta,tb=ch[2]
        if s[ta]!='(' : continue
        sub=children(s,ta,tb,byopen)
        if len(sub)<3: continue
        la,lb=sub[-1]
        if col(s,la)==col(s,ta) and s.count('\n',ta,la)>0:
            n+=1; print('%s:%d: %s'%(f,s.count('\n',0,a)+1,' '.join(s[a:a+70].split())))
print('TOTAL',n)

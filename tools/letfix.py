#!/usr/bin/env python3
"""Find (and with --apply, fix) LET forms that should be LET*: a special
variable is bound, and a later binding's init form is not a constant, so it may
read that special directly or through a function call; or a later init names an
earlier lexical variable of the same LET that the function has not mentioned
before. Java (SubL) binds variables sequentially."""
import sys,re,os
SYM=r"A-Za-z0-9\-\?\*\+<>=/!\$%&_\.~\^:"
def scan(s):
    """yield (start,end) spans of code skipping strings/comments -> returns list of token events for parens"""
    i=0;n=len(s);stack=[];forms=[]
    while i<n:
        c=s[i]
        if c==';':
            j=s.find('\n',i); i=n if j<0 else j
        elif c=='#' and i+1<n and s[i+1]=='|':
            d=1;i+=2
            while i<n and d:
                if s.startswith('|#',i): d-=1;i+=2
                elif s.startswith('#|',i): d+=1;i+=2
                else: i+=1
        elif c=='#' and i+1<n and s[i+1]=='\\':
            i+=3
            while i<n and (s[i].isalnum() or s[i] in '-_'): i+=1
        elif c=='"':
            i+=1
            while i<n and s[i]!='"':
                i+=2 if s[i]=='\\' else 1
            i+=1
        elif c=='|':
            i=s.find('|',i+1)+1
        elif c=='(':
            stack.append(i); i+=1
        elif c==')':
            if stack:
                a=stack.pop(); forms.append((a,i,len(stack)))
            i+=1
        else: i+=1
    return forms
def main():
    apply='--apply' in sys.argv; files=[a for a in sys.argv[1:] if not a.startswith('--')]
    total=0
    for f in files:
        s=open(f).read(); forms=scan(s); byopen={a:b for a,b,_ in forms}
        children={}
        edits=[]
        for a,b,_ in forms:
            if not re.match(r'\(let\s+\(',s[a:a+12]): continue
            m=re.match(r'\(let\s+',s[a:]); bl=a+m.end()
            if s[bl]!='(' or bl not in byopen: continue
            be=byopen[bl]
            # direct child binding forms
            binds=[];i=bl+1
            while i<be:
                if s[i]=='(' and i in byopen:
                    binds.append((i,byopen[i])); i=byopen[i]+1
                elif s[i]==';':
                    i=s.find('\n',i)
                    if i<0: break
                elif s[i].isspace(): i+=1
                else:
                    j=i
                    while j<be and not s[j].isspace() and s[j] not in '()': j+=1
                    binds.append((i,j-1)); i=j
            if len(binds)<2: continue
            seen_special=False; need=False; earlier=[]
            # start of the enclosing top-level form
            top=s.rfind('\n(',0,a)+1
            # Only the binding or parameter list of each enclosing form counts
            # (its first list child): a mention inside an earlier, closed form
            # binds nothing here.
            ctx=[]
            for (x,y,_d) in forms:
                if x>=a: break
                if x<top or y<a: continue
                i=x+1
                while i<a and not (s[i]=='(' and i in byopen):
                    if s[i]==';':
                        i=s.find('\n',i)
                        if i<0: i=a
                    i+=1
                if i<a and byopen[i]<a: ctx.append(s[i:byopen[i]+1])
            before=re.sub(r'"(?:\\.|[^"\\])*"|;[^\n]*','',' '.join(ctx))
            for (x,y) in binds:
                t=s[x:y+1]
                mm=re.match(r'\(\s*(\S+)\s*(.*)\)\s*$',t,re.S)
                var,init=(mm.group(1),mm.group(2).strip()) if mm else (t,'')
                if seen_special and init and ('(' in init and not init.startswith("'") and not init.startswith('#\'')):
                    need=True
                # lexical rule: a later init names an earlier variable of this
                # LET that is not mentioned anywhere earlier in the function
                for e in earlier:
                    pat=r'(?<![%s])%s(?![%s])'%(SYM,re.escape(e),SYM)
                    if re.search(pat,init) and not re.search(pat,before):
                        need=True
                if re.match(r'\*.+\*$',var): seen_special=True
                else: earlier.append(var)
            if need: edits.append((a,bl,be))
        total+=len(edits)
        if apply and edits:
            lines_extra=set()
            out=s
            for a,bl,be in sorted(edits,reverse=True):
                seg=out[a:be+1]
                first,_,rest=seg.partition('\n')
                rest=re.sub(r'(?m)^(?=[ \t]*\S)',' ',rest) if rest else rest
                seg=first.replace('(let','(let*',1)+('\n'+rest if _ else '')
                out=out[:a]+seg+out[be+1:]
            open(f,'w').write(out)
        if edits: print(len(edits),f)
    print('TOTAL',total)
main()

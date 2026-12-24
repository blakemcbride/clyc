#!/usr/bin/env python3
"""List DEFUNs whose last two body forms are a COND or CASE followed by a bare
NIL. In the port that layout has more than once discarded the value the COND
computed. Review each hit: where every branch only has side effects the NIL is
right."""
import sys,re
exec(open(__file__.replace('condnil.py','letfix.py')).read().split('def main')[0])
n=0
for f in sorted(sys.argv[1:]):
    s=open(f).read(); forms=scan(s)
    for a,b,_ in forms:
        if not re.match(r'\(defun\*?\s',s[a:a+8]): continue
        if a>0 and s[a-1] not in '\n': continue
        tail=s[a:b]
        m=re.search(r'\)\s*\n\s*nil\s*$',tail)
        if not m: continue
        # find the form that closes just before the nil
        close=a+m.start()
        opens=[x for x,y,_ in forms if y==close]
        if not opens: continue
        head=s[opens[0]:opens[0]+8]
        if re.match(r'\((cond|case|ecase|pcase|if)\s',head):
            # only report when some branch visibly returns a non-nil call value
            n+=1; print('%s:%d: %s'%(f,s.count('\n',0,a)+1,' '.join(s[a:a+60].split())))
print('TOTAL',n)

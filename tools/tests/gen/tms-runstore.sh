#!/bin/bash
# runstore.sh OUT TAGNAME : run both, print normalized problem lists side by side keyed by query
S=${TMS_SCRATCH:-/tmp/tms-scratch}
cd /home/blake/Backup/Cyc/clyc/tools/tests
(timeout 300 /home/blake/Backup/Cyc/opencyc-4.0/start.sh --isolated < $S/$1.subl > $S/$1.sout 2>&1) &
timeout 300 ../run-forms.sh $S/$1.lisp 280 3000 > $S/$1.cout 2>&1
wait
grep -a '^(:ANS\|^(:PROB' $S/$1.sout | sed "s/ *\[Time.*//; s/#\\\$ClycT$2//g; s/#\\\$clycT$2//g; s/(M //g; s/PROBLEM [0-9]*\.[0-9]*://; s/(?X \. \([A-Z]\))/\1/g" | awk '!s[$0]++' > $S/$1.sp
grep -a '^(:ANS\|^(:PROB' $S/$1.cout | sed "s/#\\\$ClycT$2//g; s/#\\\$clycT$2//g; s/(M //g; s/(?X \. \([A-Z]\))/\1/g" > $S/$1.cp
grep -a '^(:TAC' $S/$1.sout | sed "s/ *\[Time.*//; s/#\\\$ClycT$2//g; s/#\\\$clycT$2//g" | awk '!s[$0]++' > $S/$1.st
grep -a '^(:TAC' $S/$1.cout | sed "s/#\\\$ClycT$2//g; s/#\\\$clycT$2//g" > $S/$1.ct
python3 - "$1" <<'Q'
import sys,re
import os; S=os.environ.get("TMS_SCRATCH","/tmp/tms-scratch")+"/"; n=sys.argv[1]
def rd(f,server):
    d={}
    for l in open(f,errors='replace'):
        if l.startswith('(:ANS'): print(('S ' if server else 'C ')+l.strip()[:150]); continue
        if server:
            m=re.match(r'\(:PROB (\d+) <(\S+) (.*)> (\d+) (\S+)\)',l.strip())
            if m: d[m.group(3)]=(m.group(1),m.group(2),m.group(4),m.group(5))
        else:
            m=re.match(r'\(:PROB (\d+) :(\S+) "(.*)" (\d+) (\S+) ',l.strip())
            if m: d[m.group(3)]=(m.group(1),m.group(2),m.group(4),m.group(5))
    return d
s=rd(S+n+'.sp',True); c=rd(S+n+'.cp',False)
print('problems server',len(s),'clyc',len(c),'both',len(set(s)&set(c)))
for q in sorted(set(s)|set(c),key=lambda q:(int(s[q][0]) if q in s else 999,int(c[q][0]) if q in c else 999)):
    a=s.get(q); b=c.get(q)
    flag='' if (a and b and a[2]==b[2]) else ' <<<'
    print('%-34s %-34s %s%s'%('S#%s %s pf%s d%s'%a if a else 'S -', 'C#%s %s pf%s d%s'%b if b else 'C -', q[:90], flag))
Q

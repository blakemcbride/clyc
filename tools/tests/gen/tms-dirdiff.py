# tms-dirdiff.py NAME ...: for each steps-test output $TMS_SCRATCH/NAME.out, where the lines differ and on which side (S the server, C Clyc)
import sys,re
for name in sys.argv[1:]:
    L=[l.rstrip() for l in open(__import__('os').environ.get('TMS_SCRATCH','/tmp/tms-scratch')+'/%s.out'%name,errors='replace') if l.startswith(('S ','C '))]
    less=more=0; det=[]
    for i in range(0,len(L),2):
        s=L[i][3:].strip('()').split(); c=L[i+1][3:].strip('()').split()
        for j,(a,b) in enumerate(zip(s,c)):
            if a!=b:
                try:
                    if int(b)<int(a): less+=1
                    else: more+=1
                except: pass
                det.append('%s[%d] S%s C%s'%(s[0],j,a,b))
    print(name,'lines',len(L)//2,'clyc-fewer',less,'clyc-more',more,'|',' ; '.join(det[:14]))

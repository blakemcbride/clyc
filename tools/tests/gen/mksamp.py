# mksamp.py [SEED [NAME]]: (samp is seed 1, sampnat is seed 2) a random sample of the KB's simple facts, each asked
# (samp-queries.txt was made before function terms were admitted: rerunning with name samp gives another sample.)
# closed and with each argument open in turn (answers test NAME, default samp).
import re,random,sys
seed=int(sys.argv[1]) if len(sys.argv)>1 else 1
name=sys.argv[2] if len(sys.argv)>2 else 'samp'
nat=name.endswith('nat')   # only facts with a function term as an argument
pat=re.compile(r"^\(ke-assert '\((#\$[A-Za-z0-9_?-]+)((?: (?:#\$[A-Za-z0-9_?-]+|-?\d+(?:\.\d+)?|\"[^\"\\]{0,40}\"|\(#\$[A-Za-z0-9_?-]+(?: (?:#\$[A-Za-z0-9_?-]+|-?\d+(?:\.\d+)?|\"[^\"\\]{0,40}\"))+\)))+)\) #\$[A-Za-z0-9_-]+ :(?:default|monotonic) :(?:forward|backward)\)$")
skip={'#$comment','#$termOfUnit'}
by={}
for line in open('/home/blake/Backup/Cyc/opencyc-4.0-kb.lisp',encoding='latin-1'):
    m=pat.match(line.rstrip('\n'))
    if not m or m.group(1) in skip: continue
    if nat and '(' not in m.group(2): continue
    by.setdefault(m.group(1),[]).append(m.group(2).strip())
r=random.Random(seed)
preds=sorted(by); r.shuffle(preds)
out=[]
argpat=re.compile(r'\([^()]*\)|#\$[A-Za-z0-9_?-]+|-?\d+(?:\.\d+)?|"[^"]*"')
for p in preds:
  for fact in r.sample(by[p],min(2,len(by[p]))):
    args=argpat.findall(fact)
    out.append('(%s %s)'%(p,' '.join(args)))
    for i in range(len(args)):
        a=list(args); a[i]='?X'
        out.append('(%s %s)'%(p,' '.join(a)))
open('/home/blake/Backup/Cyc/clyc/tools/tests/%s-queries.txt'%name,'w').write('\n'.join(out)+'\n')
print(len(by),len(out))

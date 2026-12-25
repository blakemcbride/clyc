# mksampr.py [SEED [N]]: stage 1 of the rule sample. Draws N backward rules of
# the KB whose conclusion is one plain literal and writes that literal, open,
# to samprx-queries.txt (asked with samprx-props.txt). Stage 2 (mksampr2.py)
# turns the server's answers into the closed questions of test sampr.
import re,random,sys
seed=int(sys.argv[1]) if len(sys.argv)>1 else 1
n=int(sys.argv[2]) if len(sys.argv)>2 else 400
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
lit=r"\((#\$[A-Za-z0-9_-]+)((?: (?:#\$[A-Za-z0-9_?-]+|\?[A-Za-z0-9-]+|-?\d+))+)\)"
pat=re.compile(r"^\(ke-assert '\(#\$implies (.*) "+lit+r"\) #\$[A-Za-z0-9_-]+ :(?:default|monotonic) :backward\)$")
skip={'#$isa','#$genls','#$not','#$and','#$or','#$implies','#$equals','#$different','#$evaluate','#$termOfUnit','#$ist','#$trueSentence','#$knownSentence','#$unknownSentence','#$abnormal','#$meetsPragmaticRequirement'}
seen={}
for line in open('/home/blake/Backup/Cyc/opencyc-4.0-kb.lisp',encoding='latin-1'):
    m=pat.match(line.rstrip('\n'))
    if not m or m.group(2) in skip: continue
    args=m.group(3).split()
    vars_=[a for a in args if a.startswith('?')]
    if not vars_: continue
    # rename the variables ?A ?B ... so equal conclusions coincide
    names={}
    out=[]
    for a in args:
        if a.startswith('?'):
            names.setdefault(a,'?V%d'%len(names)); out.append(names[a])
        else: out.append(a)
    seen.setdefault('(%s %s)'%(m.group(2),' '.join(out)),0)
qs=sorted(seen); random.Random(seed).shuffle(qs)
open(T+'samprx-queries.txt','w').write('\n'.join(qs[:n])+'\n')
open(T+'samprx-props.txt','w').write('(:max-transformation-depth 1 :max-time 10 :max-number 3)\n')
print(len(seen),min(n,len(qs)))

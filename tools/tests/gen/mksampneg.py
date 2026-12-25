# mksampneg.py [SEED [NAME [REPS]]]: (sampneg is seed 3; sampneg2 is 7 sampneg2 3) from a random sample of the KB's simple facts,
# questions that are not plain lookups: the negation of a fact, a fact with an
# argument taken from another fact of the predicate (asked plain, negated and
# as #$unknownSentence), the arguments of a binary fact swapped, and the fact
# with an argument open asked through #$ist in its own microtheory.
import re,random,sys
seed=int(sys.argv[1]) if len(sys.argv)>1 else 3
name=sys.argv[2] if len(sys.argv)>2 else 'sampneg'
natonly=name.endswith('nat')   # only facts with a function term as an argument
pat=re.compile(r"^\(ke-assert '\((#\$[A-Za-z0-9_?-]+)((?: (?:#\$[A-Za-z0-9_?-]+|-?\d+(?:\.\d+)?|\"[^\"\\()]{0,40}\"|\(#\$[A-Za-z0-9_?-]+(?: (?:#\$[A-Za-z0-9_?-]+|-?\d+(?:\.\d+)?|\"[^\"\\()]{0,40}\"))+\)))+)\) (#\$[A-Za-z0-9_-]+) :(?:default|monotonic) :(?:forward|backward)\)$")
skip={'#$comment','#$termOfUnit'}
by={}
for line in open('/home/blake/Backup/Cyc/opencyc-4.0-kb.lisp',encoding='latin-1'):
    m=pat.match(line.rstrip('\n'))
    if not m or m.group(1) in skip: continue
    if natonly != ('(' in m.group(2)): continue
    by.setdefault(m.group(1),[]).append((m.group(2).strip(),m.group(3)))
r=random.Random(seed)
argpat=re.compile(r'\([^()]*\)|#\$[A-Za-z0-9_?-]+|-?\d+(?:\.\d+)?|"[^"]*"')
out=[]
reps=int(sys.argv[3]) if len(sys.argv)>3 else 1
for p in sorted(by)*reps:
    facts=by[p]
    f1,mt=r.choice(facts); f2,_=r.choice(facts)
    a=argpat.findall(f1); b=argpat.findall(f2)
    s='(%s %s)'%(p,' '.join(a))
    out.append('(#$not %s)'%s)
    if len(a)==len(b) and a!=b:
        i=r.randrange(len(a)); c=list(a); c[i]=b[i]
        if c!=a:
            t='(%s %s)'%(p,' '.join(c))
            out+= [t,'(#$not %s)'%t,'(#$unknownSentence %s)'%t]
    if len(a)==2 and a[0]!=a[1]:
        out.append('(%s %s %s)'%(p,a[1],a[0]))
    i=r.randrange(len(a)); c=list(a); c[i]='?X'
    out.append('(#$ist %s (%s %s))'%(mt,p,' '.join(c)))
out=list(dict.fromkeys(out))
open('/home/blake/Backup/Cyc/clyc/tools/tests/%s-queries.txt'%name,'w').write('\n'.join(out)+'\n')
print(len(by),len(out))

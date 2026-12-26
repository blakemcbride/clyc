# mksampri.py: stage 1 of the sample of rules that conclude #$isa or #$genls.
# For each backward rule of the KB with such a conclusion the antecedent is
# written, open, to samprix-queries.txt (asked at depth 0, five answers), and
# the conclusion to samprix-concl.txt on the same line number. Stage 2
# (mksampri2.py) puts the server's bindings into the conclusions: the closed
# questions of test sampri, asked with one rule step.
import re
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
pat=re.compile(r"^\(ke-assert '\(#\$implies (.*) (\(#\$(?:isa|genls) [^()]*\))\) #\$[A-Za-z0-9_-]+ :(?:default|monotonic) :backward\)$")
qs=[];cs=[];seen=set()
for line in open('/home/blake/Backup/Cyc/opencyc-4.0-kb.lisp',encoding='latin-1'):
    m=pat.match(line.rstrip('\n'))
    if not m: continue
    ante,concl=m.group(1),m.group(2)
    if '?' not in concl or (ante,concl) in seen: continue
    if not set(re.findall(r'\?[A-Za-z0-9-]+',concl))<=set(re.findall(r'\?[A-Za-z0-9-]+',ante)): continue
    seen.add((ante,concl)); qs.append(ante); cs.append(concl)
open(T+'samprix-queries.txt','w').write('\n'.join(qs)+'\n')
open(T+'samprix-concl.txt','w').write('\n'.join(cs)+'\n')
open(T+'samprix-props.txt','w').write('(:max-transformation-depth 0 :max-time 10 :max-number 5)\n')
print(len(qs))

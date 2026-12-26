# mksampacc.py [SEED [NAME]]: forms test NAME (default sampacc) that calls the
# KB accessor functions (hierarchy, argument types, indexes) on stored
# constants drawn at random: collections, predicates, functions,
# microtheories and individuals. Only constants reach the server.
# A third argument 'more' gives a second set of functions (closures, the
# -among functions, index keys, values of a predicate); 'nart' calls the
# hierarchy functions on function terms found in the KB text, each both as
# a list and as the stored term; 'ids' calls the identity functions (ids,
# guids, external id strings, name completion) on constants and stored
# function terms.
import re,sys,random
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
seed=int(sys.argv[1]) if len(sys.argv)>1 else 1
name=sys.argv[2] if len(sys.argv)>2 else 'sampacc'
N=r'#\$[A-Za-z][A-Za-z0-9_-]*'
isa=re.compile(r"^\(ke-assert '\(#\$isa (%s) (%s)\) "%(N,N))
gen=re.compile(r"^\(ke-assert '\(#\$genls (%s) (%s)\) "%(N,N))
cols=set(); preds=set(); fns=set(); mts=set(); inds=set(); ofcol={}
for l in open('/home/blake/Backup/Cyc/opencyc-4.0-kb.lisp',errors='replace'):
    m=gen.match(l)
    if m: cols.add(m.group(1)); cols.add(m.group(2)); continue
    m=isa.match(l)
    if not m: continue
    a,b=m.groups()
    if b in('#$Microtheory','#$GeneralMicrotheory','#$VocabularyMicrotheory','#$DataMicrotheory'): mts.add(a)
    elif a[2].islower(): preds.add(a)
    elif a.endswith('Fn'): fns.add(a)
    else: inds.add(a); ofcol[a]=b
inds-=cols; inds-=mts
r=random.Random(seed)
def pick(s,n): return r.sample(sorted(s),n)
MTS=['#$EverythingPSC','#$BaseKB','#$UniversalVocabularyMt','#$CurrentWorldDataCollectorMt-NonHomocentric','#$InferencePSC']
out=[]
def f(s): out.append(s)
# The server reads a PSC microtheory as an ordinary one in COMMENT, the
# format functions and RESULT-ISA; those get an ordinary microtheory.
def plain(m): return '#$BaseKB' if m.endswith('PSC') else m
if len(sys.argv)>3 and sys.argv[3]=='nart':
    nat=re.compile(r'\((#\$[A-Z][A-Za-z0-9_-]*Fn)((?: #\$[A-Za-z][A-Za-z0-9_-]*){1,3})\)')
    seen=set()
    for l in open('/home/blake/Backup/Cyc/opencyc-4.0-kb.lisp',errors='replace'):
        if '"' in l: continue
        for m_ in nat.finditer(l): seen.add((m_.group(1),m_.group(2).strip()))
    byfn={}
    known=cols|preds|fns|mts|inds
    for fn,args in sorted(seen):
        if all(a in known for a in args.split()): byfn.setdefault(fn,[]).append(args)
    fl=sorted(byfn); r.shuffle(fl)
    for fn in fl[:150]:
        args=r.choice(byfn[fn]); m=r.choice(MTS)
        n='(list %s %s)'%(fn,args); k='(find-nart %s)'%n
        f('(list (cnot (null %s)) (reifiable-function? %s))'%(k,fn) if False else '(cnot (null %s))'%k)
        for t in(n,k):
            f('(min-isa %s %s)'%(t,m)); f('(length (all-isa %s %s))'%(t,m))
            f('(min-genls %s %s)'%(t,m)); f('(length (all-genls %s %s))'%(t,m))
            f('(list (isa? %s #$Collection %s) (isa? %s #$Individual %s) (genl? %s #$Individual %s) (isa? %s #$Thing %s))'%(t,m,t,m,t,m,t,m))
            f('(isa %s %s)'%(t,m)); f('(genls %s %s)'%(t,m))
            f('(length (instances %s %s))'%(t,m)); f('(max-specs %s %s)'%(t,m))
        f('(list (num-index %s) (num-gaf-arg-index %s 1) (num-gaf-arg-index %s 2))'%(k,k,k))
    open(T+name+'-forms.txt','w').write('\n'.join(out)+'\n')
    print(len(out),'forms'); sys.exit()
if len(sys.argv)>3 and sys.argv[3]=='ids':
    for c in pick(cols|preds|fns|mts|inds,150):
        nm=c[2:]
        f('(list 1 (constant-internal-id %s) (constant-suid %s))'%(c,c))
        f('(list 1 (guid-to-string (constant-external-id %s)) (guid-to-string (constant-guid %s)))'%(c,c))
        f('(list 1 (eq %s (find-constant-by-internal-id (constant-internal-id %s))) (eq %s (find-constant-by-guid (constant-guid %s))) (eq %s (find-constant-by-external-id (constant-external-id %s))) (eq %s (find-constant "%s")))'%(c,c,c,c,c,c,c,nm))
        f('(compact-hl-external-id-string %s)'%c)
        f('(eq %s (find-cycl-object-by-compact-hl-external-id-string (compact-hl-external-id-string %s)))'%(c,c))
        f('(hl-external-id-string %s)'%c)
        f('(eq %s (find-object-by-hl-external-id-string (hl-external-id-string %s)))'%(c,c))
        f('(constant-complete "%s")'%nm[:max(4,len(nm)-2)])
        f('(constant-complete-exact "%s")'%nm)
        f('(list 1 (valid-constant? %s) (valid-constant-name-p "%s") (fort-p %s) (el-fort-p %s) (constant-p %s) (nart-p %s))'%(c,nm,c,c,c,c))
        f('(clet ((u (uniquify-constant-name "%s"))) (list 1 (stringp u) (null (find-constant u))))'%nm)   # the number is random
        f('(list 1 (hl-to-el %s) (el-to-hl %s) (canonicalize-term %s))'%(c,c,c))
    nat=re.compile(r'\((#\$[A-Z][A-Za-z0-9_-]*Fn)((?: #\$[A-Za-z][A-Za-z0-9_-]*){1,3})\)')
    seen=set()
    for l in open('/home/blake/Backup/Cyc/opencyc-4.0-kb.lisp',errors='replace'):
        if '"' in l: continue
        for m_ in nat.finditer(l): seen.add((m_.group(1),m_.group(2).strip()))
    known=cols|preds|fns|mts|inds
    pool=sorted(x for x in seen if all(a in known for a in x[1].split()))
    for fn,args in r.sample(pool,120):
        n='(list %s %s)'%(fn,args); k='(find-nart %s)'%n
        f('(clet ((k %s)) (list 1 (cnot (null k)) (fif k (nart-id k) nil) (fif k (eq k (find-nart-by-id (nart-id k))) nil)))'%k)
        f('(list 1 (nart-hl-formula %s))'%k); f('(list 1 (nart-el-formula %s))'%k); f('(list 1 (fort-el-formula %s))'%k)
        f('(compact-hl-external-id-string %s)'%k)
        f('(clet ((k %s)) (eq k (find-cycl-object-by-compact-hl-external-id-string (compact-hl-external-id-string k))))'%k)
        f('(hl-external-id-string %s)'%k)
        f('(clet ((k %s)) (eq k (find-object-by-hl-external-id-string (hl-external-id-string k))))'%k)
        f('(clet ((k %s)) (list 1 (eq k (el-to-hl %s)) (eq k (naut-to-nart %s)) (eq k (canonicalize-term %s)) (equal (hl-to-el k) %s)))'%(k,n,n,n,n))
        f('(list 1 (hl-to-el %s))'%k)
        f('(clet ((k %s)) (list 1 (nat-functor k) (skolem-nart? k) (fort-p k) (el-fort-p k) (nart-p k) (el-fort-p %s) (fort-p %s) (reifiable-functor? %s)))'%(k,n,n,fn))
        f('(compact-hl-external-id-string %s)'%n)
        f('(hl-external-id-string %s)'%n)
    f('(list 1 (constant-count) (nart-count) (kb-loaded))')
    open(T+name+'-forms.txt','w').write('\n'.join(out)+'\n')
    print(len(out),'forms'); sys.exit()
MORE=len(sys.argv)>3 and sys.argv[3]=='more'
if MORE:
    C=pick(cols,80)
    for c in C:
        m=r.choice(MTS); o=r.sample(C,4)
        f('(length (all-specs %s %s))'%(c,m)); f('(length (all-instances %s %s))'%(c,m))
        f('(all-specs-among %s (list %s) %s)'%(c,' '.join(o),m))
        f('(all-genls-among %s (list %s #$Individual #$PartiallyTangible #$Event #$Collection) %s)'%(c,' '.join(o),m))
        f('(key-gaf-arg-index %s 1)'%c)
        f('(length (pred-values-in-any-mt %s #$genls 2 1))'%c)
        f('(pred-values-in-any-mt %s #$genls)'%c)
        f('(pred-values-in-any-mt %s #$disjointWith)'%c)
        f('(list (length (genls %s %s)) (length (specs %s %s)) (length (isa %s %s)))'%(c,m,c,m,c,m))
        f('(list (genl? %s #$Individual %s) (genl? %s #$Collection %s) (isa? %s #$Collection %s) (isa? %s #$FirstOrderCollection %s))'%(c,m,c,m,c,m,c,m))
        f('(length (all-isa %s %s))'%(c,m))
    for p in pick(preds,80):
        m=r.choice(MTS)
        f('(key-predicate-extent-index %s)'%p)
        f('(key-gaf-arg-index %s 1)'%p)
        f('(list (genl-predicate? %s #$conceptuallyRelated %s) (genl-inverse? %s #$conceptuallyRelated %s))'%(p,m,p,m))
        f('(pred-values-in-any-mt %s #$genlPreds)'%p)
        f('(pred-values-in-any-mt %s #$arg1Isa)'%p)
        f('(pred-values-in-any-mt %s #$arity)'%p)
        f('(length (all-isa %s %s))'%(p,m))
        f('(list (isa? %s #$BinaryPredicate %s) (isa? %s #$FunctionalPredicate %s) (isa? %s #$TransitiveBinaryPredicate %s))'%(p,m,p,m,p,m))
    M=pick(mts,60)
    for x in M:
        f('(min-genl-mts %s)'%x)
        f('(pred-values-in-any-mt %s #$genlMt)'%x)
        f('(length (pred-values-in-any-mt %s #$genlMt 2 1))'%x)
    for x in pick(inds,80):
        m=r.choice(MTS); c=ofcol[x]
        f('(isa %s %s)'%(x,m)); f('(min-isa %s %s)'%(x,m))
        f('(all-isa-among %s (list %s #$Individual #$PartiallyTangible #$Agent-Generic #$Event #$Place) %s)'%(x,c,m))
        f('(list (not-isa? %s #$Event %s) (not-isa? %s #$PartiallyTangible %s) (not-isa? %s #$Collection %s))'%(x,m,x,m,x,m))
        f('(key-gaf-arg-index %s 2)'%x)
        f('(length (instance-siblings %s %s))'%(x,m))
    open(T+name+'-forms.txt','w').write('\n'.join(out)+'\n')
    print(len(out),'forms'); sys.exit()
C=pick(cols,70)
for c in C:
    m=r.choice(MTS)
    for fn in('min-genls','max-specs','min-isa','genl-siblings','spec-siblings','max-instances','max-not-genls'):
        f('(%s %s %s)'%(fn,c,m))
    for fn in('all-genls','all-isa','instances','collection-leaves','all-quoted-isa'):
        f('(length (%s %s %s))'%(fn,c,m))
    f('(count-all-specs %s %s)'%(c,m)); f('(count-all-instances %s %s)'%(c,m))
    f('(list (num-index %s) (num-gaf-arg-index %s 1) (num-gaf-arg-index %s 2) (num-nart-arg-index %s 1))'%(c,c,c,c))
    f('(key-gaf-arg-index %s 2)'%c)
    f('(list (individual? %s) (relation? %s))'%(c,c))
for i in range(60):
    a,b=r.sample(C,2); m=r.choice(MTS)
    f('(genl? %s %s %s)'%(a,b,m)); f('(disjoint-with? %s %s %s)'%(a,b,m)); f('(list :ng (not-genl? %s %s %s) (not-genl? %s %s %s))'%(a,b,m,b,a,m))
    f('(min-ceiling-cols (list %s %s) nil %s)'%(a,b,m))
    f('(max-floor-cols (list %s %s) nil %s)'%(a,b,m))
    f('(min-cols (list %s %s) %s)'%(a,b,m)); f('(max-cols (list %s %s) %s)'%(a,b,m))
    f('(all-genls-among %s (list %s %s #$Thing #$Collection #$Individual) %s)'%(a,a,b,m))
for p in pick(preds,70):
    m=r.choice(MTS)
    f('(list (arity %s) (num-predicate-extent-index %s) (num-index %s))'%(p,p,p))
    for fn in('arg1-isa','arg2-isa','min-genl-predicates','max-spec-predicates','genl-predicates','spec-predicates','genl-inverses','spec-inverses','min-isa','inter-arg-isa1-2'):
        f('(%s %s %s)'%(fn,p,m))
    f('(arg1-format %s %s)'%(p,plain(m))); f('(arg2-format %s %s)'%(p,plain(m)))
    for n in(1,2,3):
        f('(argn-isa %s %d %s)'%(p,n,m)); f('(list (argn-genl %s %d %s) (argn-quoted-isa %s %d %s))'%(p,n,m,p,n,m))
    for fn in('all-genl-predicates','all-spec-predicates','all-genl-inverses','all-spec-inverses'):
        f('(%s %s %s)'%(fn,p,m))
    f('(list '+' '.join('(%s %s %s)'%(fn,p,m) for fn in('symmetric-predicate?','transitive-predicate?','reflexive-predicate?','asymmetric-predicate?','irreflexive-predicate?','anti-symmetric-predicate?','binary-predicate?','commutative-relation?'))+')')
    f('(comment %s %s)'%(p,plain(m)))
for g in pick(fns,40):
    m=r.choice(MTS)
    f('(list (arity %s) (num-function-extent-index %s) (num-index %s))'%(g,g,g))
    for fn in('arg1-isa','arg2-isa','min-isa'):
        f('(%s %s %s)'%(fn,g,m))
    f('(result-isa %s %s)'%(g,plain(m))); f('(result-genl %s %s)'%(g,plain(m)))
    f('(list (argn-isa %s 1 %s) (argn-genl %s 1 %s) (argn-genl %s 2 %s))'%(g,m,g,m,g,m))
M=pick(mts,40)
for x in M:
    f('(min-genl-mts %s)'%x); f('(length (all-spec-mts %s))'%x)
    f('(min-isa %s #$EverythingPSC)'%x); f('(num-index %s)'%x)
for i in range(30):
    a,b=r.sample(M,2); f('(list (genl-mt? %s %s) (genl-mt? %s %s))'%(a,b,b,a))
for x in pick(inds,60):
    m=r.choice(MTS); c=ofcol[x]
    f('(min-isa %s %s)'%(x,m)); f('(length (all-isa %s %s))'%(x,m))
    f('(length (instance-siblings %s %s))'%(x,m))
    f('(isa? %s %s %s)'%(x,c,m)); f('(not-isa? %s %s %s)'%(x,c,m)); f('(quoted-isa? %s %s %s)'%(x,c,m))
    f('(all-isa-among %s (list %s #$Thing #$Individual #$Collection) %s)'%(x,c,m))
    f('(list (num-index %s) (num-gaf-arg-index %s 1) (num-gaf-arg-index %s 2))'%(x,x,x))
    f('(key-gaf-arg-index %s 1)'%x)
    f('(pred-values-in-any-mt %s #$isa)'%x)
    f('(comment %s %s)'%(x,plain(m)))
open(T+name+'-forms.txt','w').write('\n'.join(out)+'\n')
print(len(out),'forms')

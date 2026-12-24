import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='liftscen'
terms=[(n,'ClycLi'+n.capitalize()) for n in 'w lab field old new sample probe s1 s2 s3 s4 q1 q2'.split()]+[(n,'clycLi'+n.capitalize()) for n in 'reads level agrees source trusted clean tainted checked disputed confirmed seen stale'.split()]
def tok(s): return re.findall(r'\(|\)|"[^"]*"|[^\s()]+',s)
def parse(ts):
    t=ts.pop(0)
    if t=='(':
        l=[]
        while ts[0]!=')': l.append(parse(ts))
        ts.pop(0); return l
    return t
def emit(x):
    if isinstance(x,list): return '(list '+' '.join(emit(y) for y in x)+')'
    if x.startswith('?') or x.startswith(':'): return '(quote %s)'%x if x.startswith('?') else x
    if x.startswith('#$') or x.startswith('"') or re.match(r'^-?\d',x): return x
    return '*%s*'%x
def S(s): return emit(parse(tok(s)))
def A(s,mt='m',props=''): return '(cyc-assert %s %s%s)'%(S(s),emit(mt), ' (quote %s)'%props if props else '')
def U(s,mt='m'): return '(cyc-unassert %s %s)'%(S(s),emit(mt))
def Q(s,mt='m',props=''): return '(length (new-cyc-query %s %s%s))'%(S(s),(S(mt) if mt.startswith('(') else emit(mt)),' (quote %s)'%props if props else '')
steps=[]
def step(tag,*forms): steps.append('(pr (list :%s %s))'%(tag,' '.join(forms)))
UV='#$UniversalVocabularyMt'
D1='(:max-transformation-depth 1)'
FW='(:direction :forward)'
def N(pred,mt='m'): return Q('(%s ?X ?Y)'%pred,mt)


D2='(:max-transformation-depth 2)'
MTS='w lab field old new'.split()
E='#$EverythingPSC'
def N(q,mts=MTS,ds=(D1,)): return [Q(q,m_,d) for m_ in mts for d in (('',)+tuple(ds))]
setup=[A('(#$isa %s #$Microtheory)'%m_,UV) for m_ in MTS]+[A('(#$genlMt w #$BaseKB)',UV),A('(#$genlMt lab w)',UV),A('(#$genlMt field w)',UV),A('(#$genlMt old w)',UV),A('(#$genlMt new lab)',UV),A('(#$genlMt new field)',UV)]
setup+=[A('(#$isa %s #$Collection)'%c,UV) for c in 'sample probe'.split()]+[A('(#$disjointWith sample probe)',UV)]
def bp(p,a,b,extra=()):
    l=[A('(#$isa %s #$BinaryPredicate)'%p,UV),A('(#$arg1Isa %s %s)'%(p,a),UV),A('(#$arg2Isa %s %s)'%(p,b),UV)]
    return l+[A('(#$isa %s %s)'%(p,e),UV) for e in extra]
setup+=bp('reads','probe','sample')+bp('level','sample','#$Integer')+bp('agrees','sample','sample')+bp('source','sample','#$Microtheory')+bp('trusted','#$Microtheory','#$Microtheory')
for u_,c in (('clean','sample'),('tainted','sample'),('checked','sample'),('disputed','sample'),('confirmed','sample'),('seen','sample'),('stale','sample')): setup+=[A('(#$isa %s #$UnaryPredicate)'%u_,UV),A('(#$arg1Isa %s %s)'%(u_,c),UV)]
step('setup',*setup)
facts=[A('(#$isa %s sample)'%s_,'w') for s_ in 's1 s2 s3 s4'.split()]+[A('(#$isa %s probe)'%p,'w') for p in 'q1 q2'.split()]
facts+=[A('(clean s1)','lab'),A('(clean s2)','lab'),A('(tainted s2)','field'),A('(clean s3)','field'),A('(#$not (clean s4))','lab'),A('(clean s4)','old'),A('(tainted s1)','old'),
 A('(level s1 5)','lab'),A('(level s1 7)','field'),A('(level s2 3)','lab'),A('(level s3 9)','old'),A('(reads q1 s1)','lab'),A('(reads q2 s1)','field'),A('(reads q1 s3)','old'),
 A('(trusted lab field)','w'),A('(trusted lab lab)','w'),A('(source s1 lab)','w'),A('(source s2 field)','w'),A('(source s3 old)','w'),
 A('(#$ist old (clean s2))','w'),A('(#$ist lab (seen s4))','field')]
step('facts',*facts)
R=[('(#$implies (#$ist lab (clean ?S)) (checked ?S))','w'),
 ('(#$implies (#$and (#$ist lab (clean ?S)) (#$ist field (tainted ?S))) (disputed ?S))','w'),
 ('(#$implies (#$and (#$ist lab (clean ?S)) (#$ist field (clean ?S))) (confirmed ?S))','w'),
 ('(#$implies (#$and (source ?S ?M) (#$ist ?M (clean ?S))) (confirmed ?S))','w'),
 ('(#$implies (clean ?S) (#$ist w (seen ?S)))','lab'),
 ('(#$implies (#$and (#$ist old (clean ?S)) (#$unknownSentence (#$ist lab (clean ?S)))) (stale ?S))','w'),
 ('(#$implies (#$and (#$ist lab (level ?S ?N)) (#$ist field (level ?S ?K)) (#$greaterThan ?K ?N)) (agrees ?S ?S))','new'),
 ('(#$implies (#$and (trusted ?M ?K) (#$ist ?K (tainted ?S))) (#$ist ?M (tainted ?S)))','w'),
 ('(#$ist field (#$implies (reads ?P ?S) (seen ?S)))','w'),
 ('(#$implies (#$ist-Asserted ?M (clean ?S)) (seen ?S))','old')]
for i,(r,mt) in enumerate(R): step('r%d'%(i+1),A(r,mt))
QS=['(clean ?S)','(tainted ?S)','(checked ?S)','(disputed ?S)','(confirmed ?S)','(seen ?S)','(stale ?S)','(agrees ?S ?T)','(level s1 ?N)','(#$not (clean ?S))']
for i,q in enumerate(QS): step('q%d'%(i+1),*N(q))
I=['(#$ist ?M (clean s1))','(#$ist ?M (clean ?S))','(#$ist lab (clean ?S))','(#$ist field (tainted ?S))','(#$ist ?M (tainted s2))','(#$ist ?M (checked ?S))','(#$ist w (seen ?S))','(#$ist lab (tainted ?S))','(#$ist-Asserted ?M (clean ?S))','(#$and (#$ist lab (clean ?S)) (#$ist old (clean ?S)))','(#$and (#$ist ?M (clean ?S)) (#$ist ?K (tainted ?S)))','(#$and (#$ist ?M (level s1 ?N)) (#$greaterThan ?N 6))','(#$ist ?M (#$not (clean s4)))','(#$and (source ?S ?M) (#$ist ?M (level ?S ?N)))','(#$ist field (seen ?S))','(#$ist old (#$ist lab (clean ?S)))']
step('i1',*[Q(q,E) for q in I]); step('i2',*[Q(q,E,D1) for q in I]); step('i3',*[Q(q,'w',D1) for q in I]); step('i4',*[Q(q,'new',D1) for q in I])
step('change',U('(clean s2)','lab'),*N('(disputed ?S)',('w','new')),*N('(stale ?S)',('w','new')),A('(tainted s3)','field'),*N('(tainted ?S)',('lab','new')),U('(trusted lab field)','w'),*N('(tainted ?S)',('lab','new')),U('(#$genlMt new field)',UV),*N('(clean ?S)',('new',)),*N('(agrees ?S ?T)',('new',)),A('(#$genlMt new old)',UV),*N('(clean ?S)',('new',)),*N('(seen ?S)',('new','old','w')))
step('killed','(cyc-kill *lab*)','(csetq *lab* (cyc-create-new-ephemeral "ClycLiLab"))',*N('(checked ?S)',('w','new')),*N('(confirmed ?S)',('w','new')),*N('(stale ?S)',('w',)),Q('(#$ist ?M (clean ?S))',E),Q('(source ?S ?M)','w'))
step('kill',*['(cyc-kill *%s*)'%v_ for v_,_ in terms])
creates=['(csetq *%s* (cyc-create-new-ephemeral "%s"))'%t for t in terms]
body=creates+steps
open(T+name+'-steps.txt','w').write('\n'.join(body)+'\n')
hdr=['(in-package :clyc)',';; The same steps as %s-server.subl, both made from %s-steps.txt. Compare the (:TAG ...) lines.'%(name,name),
'(setf *inference-debug?* nil *print-circle* nil *print-pretty* nil)',
"(defmacro pr (form) `(handler-case (print ,form) (error (e) (print (list :error ',(second form) (remove #\\Newline (princ-to-string e)))))))",
' '.join('(defvar *%s* nil)'%v for v,_ in terms)]
open(T+name+'-clyc.lisp','w').write('\n'.join(hdr+body)+'\n')
open(T+name+'-server.subl','w').write('\n'.join(l.replace('(pr ','(print ',1) if l.startswith('(pr ') else l for l in body)+'\n(halt-cyc-image)\n')

import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='fwdnegfam'
terms=[(n,'ClycFn'+n.capitalize()) for n in 'm m2 thing animal dog ta tb tc td te tf tg th'.split()]+[(n,'clycFn'+n.capitalize()) for n in 'likes adores fancies hates loathes r1 r2 r3 r4 r5 r6 r7 r8 p q q2 u1 u2 u3'.split()]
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


setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa m2 #$Microtheory)',UV),A('(#$genlMt m2 m)',UV)]
setup+=[A('(#$isa %s #$Collection)'%c,UV) for c in 'thing animal dog'.split()]+[A('(#$genls thing #$Individual)',UV),A('(#$genls animal thing)',UV),A('(#$genls dog animal)',UV)]
def bp(p): return [A('(#$isa %s #$BinaryPredicate)'%p,UV),A('(#$arg1Isa %s thing)'%p,UV),A('(#$arg2Isa %s thing)'%p,UV)]
for p in 'likes adores fancies hates loathes r1 r2 r3 r4 r5 r6 r7 r8'.split(): setup+=bp(p)
for u_ in 'p q q2 u1 u2 u3'.split(): setup+=[A('(#$isa %s #$UnaryPredicate)'%u_,UV),A('(#$arg1Isa %s thing)'%u_,UV)]
setup+=[A('(#$genlPreds adores likes)',UV),A('(#$genlInverse fancies likes)',UV),A('(#$negationPreds hates likes)',UV),A('(#$negationInverse loathes likes)',UV)]
step('setup',*setup)
step('facts',*[A('(#$isa %s thing)'%x) for x in 'ta tb tc td te tf tg th'.split()])
RS=['(#$implies (#$not (adores ?X ?Y)) (r1 ?X ?Y))','(#$implies (#$not (fancies ?X ?Y)) (r2 ?X ?Y))','(#$implies (#$not (likes ?X ?Y)) (r3 ?X ?Y))',
'(#$implies (#$ist m2 (p ?X)) (q ?X))','(#$implies (#$ist m2 (#$not (p ?X))) (q2 ?X))','(#$implies (#$not (#$isa ?X dog)) (u1 ?X))','(#$implies (#$not (#$genls ?C dog)) (#$isa ?C #$Collection))',
'(#$implies (#$not (hates ?X ?Y)) (r4 ?X ?Y))','(#$implies (#$not (loathes ?X ?Y)) (r5 ?X ?Y))','(#$implies (#$ist m (likes ?X ?Y)) (r6 ?X ?Y))']
step('rules',*[A(r,'m',FW) for r in RS])
ALL=['(r1 ?X ?Y)','(r2 ?X ?Y)','(r3 ?X ?Y)','(r4 ?X ?Y)','(r5 ?X ?Y)','(r6 ?X ?Y)','(q ?X)','(q2 ?X)','(u1 ?X)']
D0='(:max-transformation-depth 0)'
def allq(mt='m2'): return [Q(q,mt,D0) for q in ALL]
step('n1',A('(#$not (likes ta tb))'),*allq())
step('n2',A('(hates tc td)'),*allq())
step('n3',A('(loathes te tf)'),*allq())
step('n4',A('(likes tg th)'),*allq())
step('i1',A('(p ta)','m2'),*allq())
step('i2',A('(#$not (p tb))','m2'),*allq())
step('i3',A('(p tc)','m'),*allq())
step('s1',A('(#$not (#$isa td animal))'),*allq())
step('s2',A('(#$not (#$isa te dog))'),*allq())
step('u1',U('(#$not (likes ta tb))'),*allq())
step('u2',U('(p ta)','m2'),U('(likes tg th)'),*allq())
step('kill',*['(cyc-kill *%s*)'%v_ for v_,_ in terms])
creates=['(csetq *%s* (cyc-create-new-ephemeral "%s"))'%t for t in terms]
body=creates+steps
open(T+name+'-steps.txt','w').write('\n'.join(body)+'\n')
hdr=['(in-package :clyc)',';; The same steps as %s-server.subl, both made from %s-steps.txt. Compare the (:TAG ...) lines.'%(name,name),
'(setf *inference-debug?* nil *print-circle* nil *print-pretty* nil *read-default-float-format* (quote double-float))',
"(defmacro pr (form) `(handler-case (print ,form) (error (e) (print (list :error ',(second form) (remove #\\Newline (princ-to-string e)))))))",
' '.join('(defvar *%s* nil)'%v for v,_ in terms)]
open(T+name+'-clyc.lisp','w').write('\n'.join(hdr+body)+'\n')
open(T+name+'-server.subl','w').write('\n'.join(l.replace('(pr ','(print ',1) if l.startswith('(pr ') else l for l in body)+'\n(halt-cyc-image)\n')

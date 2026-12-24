import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='strenfam'
terms=[('i%d'%k,'ClycSnItem%d'%k) for k in range(1,5)]+[('m','ClycSnMt'),('m2','ClycSnLowMt')]+[('p%d'%k,'clycSnPred%d'%k) for k in range(1,6)]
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
setup+=[A('(#$isa i%d #$Individual)'%k,UV) for k in range(1,5)]
for k in range(1,6):
    setup+= [A('(#$isa p%d #$BinaryPredicate)'%k,UV),A('(#$arg1Isa p%d #$Thing)'%k,UV),A('(#$arg2Isa p%d #$Thing)'%k,UV)]
step('setup',*setup)
MON='(:strength :monotonic)'; DEF='(:strength :default)'; BW='(:direction :backward)'
def T3(p,a='i1',b='i2'): return [Q('(%s %s %s)'%(p,a,b)),Q('(#$not (%s %s %s))'%(p,a,b)),Q('(#$assertionTruth (%s %s %s) ?T)'%(p,a,b)),Q('(#$assertionArguments (%s %s %s) ?T)'%(p,a,b)),Q('(#$assertionDirection (%s %s %s) ?T)'%(p,a,b))]
step('flip',A('(p1 i1 i2)','m',DEF),A('(#$not (p1 i1 i2))','m',DEF),*T3('p1'),A('(p1 i1 i2)','m',MON),*T3('p1'),A('(#$not (p1 i1 i2))','m',DEF),*T3('p1'),A('(#$not (p1 i1 i2))','m',MON),*T3('p1'),U('(#$not (p1 i1 i2))','m'),*T3('p1'),U('(p1 i1 i2)','m'),*T3('p1'))
step('mts',A('(p2 i1 i2)','m',MON),A('(#$not (p2 i1 i2))','m2',DEF),Q('(p2 i1 i2)','m2'),Q('(#$not (p2 i1 i2))','m2'),A('(#$not (p2 i1 i3))','m',DEF),A('(p2 i1 i3)','m2',MON),Q('(p2 i1 i3)','m2'),Q('(#$not (p2 i1 i3))','m2'),Q('(p2 i1 ?X)','m2'),Q('(p2 i1 ?X)','m'),Q('(#$not (p2 i1 i3))','m'))
step('direction',A('(#$implies (p3 ?X ?Y) (p4 ?X ?Y))','m',FW),A('(p3 i1 i2)','m',BW),Q('(p4 i1 ?X)'),A('(p3 i1 i3)','m'),Q('(p4 i1 ?X)'),A('(p3 i1 i2)','m',FW),Q('(p4 i1 ?X)'),*T3('p3'),A('(p3 i1 i2)','m',BW),*T3('p3'),Q('(p4 i1 ?X)'),A('(#$implies (p3 ?X ?Y) (p5 ?X ?Y))','m',BW),Q('(p5 i1 ?X)'),Q('(p5 i1 ?X)','m',D1),A('(#$implies (p3 ?X ?Y) (p5 ?X ?Y))','m',FW),Q('(p5 i1 ?X)'),A('(#$implies (p3 ?X ?Y) (p5 ?X ?Y))','m',BW),Q('(p5 i1 ?X)'),U('(#$implies (p3 ?X ?Y) (p5 ?X ?Y))','m'),Q('(p5 i1 ?X)'),Q('(p5 i1 ?X)','m',D1))
step('rulestr',A('(#$implies (p1 ?X ?Y) (p2 ?Y ?X))','m',MON),A('(p1 i3 i4)','m'),A('(#$not (p2 i4 i3))','m'),Q('(p2 i4 i3)','m',D1),Q('(#$not (p2 i4 i3))','m',D1),Q('(#$not (p1 i3 i4))','m',D1),A('(#$implies (p1 ?X ?Y) (p4 ?Y ?X))','m',FW),A('(#$not (p4 i4 i3))','m'),Q('(p4 i4 i3)'),Q('(#$not (p4 i4 i3))'),U('(#$not (p4 i4 i3))','m'),Q('(p4 i4 i3)'))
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

import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='tvafam'
terms=[('ca','ClycTvTop'),('cb','ClycTvMid'),('cc','ClycTvLow'),('cd','ClycTvSide'),('i1','ClycTvItemA'),('i2','ClycTvItemB'),('i3','ClycTvItemC'),('i4','ClycTvItemD'),
('m','ClycTvMt'),('m2','ClycTvLowMt'),('pa','clycTvUp'),('pb','clycTvDown'),('pc','clycTvVia'),('pt','clycTvTrans'),('pd','clycTvSpec'),('pe','clycTvBoth'),('pf','clycTvIsa')]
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


setup=[A('(#$isa %s #$Collection)'%c,UV) for c in 'ca cb cc cd'.split()]+[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa m2 #$Microtheory)',UV),A('(#$genlMt m2 m)',UV)]
setup+=[A('(#$genls cb ca)',UV),A('(#$genls cc cb)',UV),A('(#$genls cd ca)',UV)]
for b_ in 'pa pb pc pt pd pe pf'.split():
    setup+= [A('(#$isa %s #$BinaryPredicate)'%b_,UV),A('(#$arg1Isa %s #$Thing)'%b_,UV),A('(#$arg2Isa %s #$Thing)'%b_,UV)]
setup+=[A('(#$isa i%d #$Individual)'%k,UV) for k in (1,2,3,4)]
step('setup',*setup)
step('up',A('(#$transitiveViaArg pa #$genls 2)',UV),A('(pa i1 cb)'),Q('(pa i1 ca)'),Q('(pa i1 cc)'),Q('(pa i1 ?X)'),Q('(pa ?X ca)'),Q('(pa ?X ?Y)'),Q('(#$not (pa i1 cd))'),Q('(pa i1 #$Thing)'),Q('(pa i1 ca)','m2'),Q('(pa i1 ca)','#$BaseKB'),Q('(#$and (pa i1 ?X) (#$genls cc ?X))'))
step('down',A('(#$transitiveViaArgInverse pb #$genls 2)',UV),A('(pb i1 cb)'),Q('(pb i1 ca)'),Q('(pb i1 cc)'),Q('(pb i1 ?X)'),Q('(pb ?X cc)'),Q('(pb ?X ?Y)'),A('(pb i2 ca)'),Q('(pb ?X cc)'),Q('(pb i2 ?X)'),Q('(pb ?X cd)'))
step('trans',A('(#$isa pt #$TransitiveBinaryPredicate)',UV),A('(pt i1 i2)'),A('(pt i2 i3)'),A('(#$transitiveViaArg pc pt 1)',UV),A('(pc i1 i4)'),Q('(pc i2 i4)'),Q('(pc i3 i4)'),Q('(pc ?X i4)'),Q('(pc i3 ?Y)'),Q('(pt i1 ?X)'),Q('(pc ?X ?Y)'),A('(#$transitiveViaArgInverse pc pt 2)',UV),A('(pc i4 i3)'),Q('(pc i4 ?X)'),Q('(pc i4 i1)'))
step('isa',A('(#$transitiveViaArg pf #$isa 1)',UV),A('(#$isa i1 cc)'),A('(pf i1 i4)'),Q('(pf cc i4)'),Q('(pf ?X i4)'),A('(#$transitiveViaArgInverse pe #$isa 1)',UV),A('(pe cb i4)'),Q('(pe i1 i4)'),Q('(pe ?X i4)'),A('(#$isa i2 cb)'),Q('(pe ?X i4)'))
step('spec',A('(#$genlPreds pd pa)',UV),A('(pd i2 cc)'),Q('(pa i2 cc)'),Q('(pa i2 ca)'),Q('(pd i2 ca)'),Q('(pa ?X ca)'),Q('(pa i2 ?X)'),A('(#$transitiveViaArg pd #$genls 2)',UV),Q('(pd i2 ca)'),Q('(pd i2 ?X)'))
step('undo',U('(#$transitiveViaArg pa #$genls 2)',UV),Q('(pa i1 ca)'),Q('(pa i1 ?X)'),Q('(pa i2 ?X)'),A('(#$transitiveViaArg pa #$genls 2)','m2'),Q('(pa i1 ca)'),Q('(pa i1 ca)','m2'),U('(#$genls cb ca)',UV),Q('(pa i1 ca)','m2'),Q('(pb i2 cc)'),Q('(pb i2 ?X)'))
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

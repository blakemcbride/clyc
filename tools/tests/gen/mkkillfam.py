import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='killfam'
terms=[('ca', 'ClycKiTop'), ('cb', 'ClycKiMid'), ('cc', 'ClycKiLow'), ('i1', 'ClycKiItemA'), ('i2', 'ClycKiItemB'), ('i3', 'ClycKiItemC'), ('m', 'ClycKiMt'), ('m2', 'ClycKiLowMt'), ('pa', 'clycKiA'), ('pb', 'clycKiB'), ('pc', 'clycKiC'), ('fn', 'ClycKiFn')]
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


setup=[A('(#$isa %s #$Collection)'%c,UV) for c in 'ca cb cc'.split()]+[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa m2 #$Microtheory)',UV),A('(#$genlMt m2 m)',UV),A('(#$genls cb ca)',UV),A('(#$genls cc cb)',UV)]
for b_ in 'pa pb pc'.split():
    setup+= [A('(#$isa %s #$BinaryPredicate)'%b_,UV),A('(#$arg1Isa %s #$Thing)'%b_,UV),A('(#$arg2Isa %s #$Thing)'%b_,UV)]
setup+=[A('(#$isa fn #$UnaryFunction)',UV),A('(#$isa fn #$ReifiableFunction)',UV),A('(#$arg1Isa fn #$Thing)',UV),A('(#$resultIsa fn ca)',UV)]
setup+=[A('(#$isa i1 cc)'),A('(#$isa i2 cb)'),A('(#$isa i3 ca)'),A('(pa i1 i2)'),A('(pa i2 i3)'),A('(pa i1 (fn i2))'),A('(pb (fn i1) (fn (fn i2)))'),A('(pa i3 i1)','m2'),A('(#$implies (pa ?X ?Y) (pb ?X ?Y))','m',FW),A('(#$implies (pb ?X ?Y) (pc ?Y ?X))','m'),A('(#$genlPreds pc pa)',UV)]
step('setup',*setup)
CNT=[Q('(pa ?X ?Y)'),Q('(pb ?X ?Y)'),Q('(pc ?X ?Y)','m',D1),Q('(pa ?X ?Y)','m2'),Q('(#$isa ?X ca)'),Q('(#$termOfUnit ?X (fn ?Y))'),Q('(#$genls ?X ca)')]
step('before',*CNT)
step('item','(cyc-kill *i2*)',*CNT,'(find-constant "ClycKiItemB")')
step('fnterm',A('(pa i3 (fn i3))'),Q('(pb ?X ?Y)'),'(cyc-kill (find-nart (list *fn* *i3*)))',*CNT)
step('mid','(cyc-kill *cb*)',*CNT,Q('(#$isa i1 ?C)'),Q('(#$genls cc ?C)'))
step('pred','(cyc-kill *pa*)',Q('(pb ?X ?Y)'),Q('(pc ?X ?Y)','m',D1),Q('(#$genlPreds pc ?X)'),Q('(#$termOfUnit ?X (fn ?Y))'),Q('(#$assertedSentence (#$implies ?A ?B))','m'))
step('mt','(cyc-kill *m2*)',Q('(#$genlMt ?X m)'),Q('(pb ?X ?Y)'),'(cyc-kill *m*)',Q('(pb ?X ?Y)','#$EverythingPSC'),Q('(#$isa i1 ?C)','#$EverythingPSC'),Q('(#$isa i3 ?C)','#$EverythingPSC'))
step('fn','(cyc-kill *fn*)',Q('(#$isa ?X ca)','#$EverythingPSC'),Q('(#$resultIsa ?F ca)','#$EverythingPSC'))
step('kill',*['(cyc-kill *%s*)'%v_ for v_,_ in terms if v_ not in ('i2', 'cb', 'pa', 'm2', 'm', 'fn')])
creates=['(csetq *%s* (cyc-create-new-ephemeral "%s"))'%t for t in terms]
body=creates+steps
open(T+name+'-steps.txt','w').write('\n'.join(body)+'\n')
hdr=['(in-package :clyc)',';; The same steps as %s-server.subl, both made from %s-steps.txt. Compare the (:TAG ...) lines.'%(name,name),
'(setf *inference-debug?* nil *print-circle* nil *print-pretty* nil)',
"(defmacro pr (form) `(handler-case (print ,form) (error (e) (print (list :error ',(second form) (remove #\\Newline (princ-to-string e)))))))",
' '.join('(defvar *%s* nil)'%v for v,_ in terms)]
open(T+name+'-clyc.lisp','w').write('\n'.join(hdr+body)+'\n')
open(T+name+'-server.subl','w').write('\n'.join(l.replace('(pr ','(print ',1) if l.startswith('(pr ') else l for l in body)+'\n(halt-cyc-image)\n')

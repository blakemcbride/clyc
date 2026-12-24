import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='colfam'
terms=[('ca','ClycCoTop'),('cb','ClycCoMid'),('cc','ClycCoLow'),('cd','ClycCoSide'),('ce','ClycCoOther'),('ct','ClycCoType'),('cf','ClycCoSibA'),('cg','ClycCoSibB'),('ch','ClycCoSibAA'),('cx','ClycCoTwin'),
('i1','ClycCoItemA'),('i2','ClycCoItemB'),('i3','ClycCoItemC'),('i4','ClycCoItemD'),('i5','ClycCoItemE'),('m','ClycCoMt'),('m2','ClycCoLowMt')]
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


setup=[A('(#$isa %s #$Collection)'%c,UV) for c in 'ca cb cc cd ce ct cf cg ch cx'.split()]+[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa m2 #$Microtheory)',UV),A('(#$genlMt m2 m)',UV)]
setup+=[A('(#$genls cb ca)',UV),A('(#$genls cc cb)',UV),A('(#$genls cd ca)',UV),A('(#$isa i1 cc)'),A('(#$isa i2 cb)'),A('(#$isa i3 cd)'),A('(#$isa i4 ce)'),A('(#$isa i5 ca)','m2')]
step('setup',*setup)
step('tax',Q('(#$genls ?X ca)'),Q('(#$genls cc ?X)'),Q('(#$isa ?X ca)'),Q('(#$isa ?X ca)','m2'),Q('(#$isa i1 ?C)'),Q('(#$nearestIsa i1 ?C)'),Q('(#$nearestGenls cc ?X)'),Q('(#$nearestGenls ?X ca)'),Q('(#$nearestIsa ?X cb)'),Q('(#$not (#$isa i4 ca))'),Q('(#$genls ca cc)'),Q('(#$not (#$genls ca cc))'),Q('(#$not (#$genls cc ca))'),Q('(#$and (#$genls ?X ca) (#$isa ?I ?X))'),Q('(#$and (#$isa ?I ca) (#$isa ?I cb))'),Q('(#$and (#$isa ?I ca) (#$not (#$isa ?I cb)))'),Q('(#$and (#$isa ?I ca) (#$unknownSentence (#$isa ?I cb)))'))
step('disj',A('(#$disjointWith cb cd)',UV),Q('(#$disjointWith cc cd)'),Q('(#$disjointWith cc ?X)'),Q('(#$disjointWith ?X cd)'),Q('(#$not (#$isa i1 cd))'),Q('(#$not (#$isa i3 cc))'),Q('(#$not (#$isa i3 cb))'),Q('(#$not (#$isa i3 ca))'),A('(#$isa i1 cd)'),A('(#$isa i3 ca)'),Q('(#$isa ?X cd)'),Q('(#$not (#$genls cc cd))'),Q('(#$not (#$genls cd cc))'),Q('(#$not (#$genls ca cd))'),A('(#$genls cd cb)',UV),Q('(#$disjointWith ca cd)'),Q('(#$not (#$disjointWith cb cc))'),Q('(#$not (#$disjointWith cb cd))'),Q('(#$not (#$disjointWith cb ce))'),Q('(#$and (#$isa ?I ca) (#$not (#$isa ?I cd)))'),A('(#$disjointWith ca cc)',UV),A('(#$disjointWith ce ce)',UV))
step('sdc',A('(#$genls ct #$Collection)',UV),A('(#$isa ct #$SiblingDisjointCollectionType)',UV),A('(#$isa cf ct)',UV),A('(#$isa cg ct)',UV),Q('(#$disjointWith cf cg)'),Q('(#$disjointWith cf ?X)'),A('(#$isa i4 cf)'),A('(#$isa i4 cg)'),Q('(#$not (#$isa i4 cg))'),Q('(#$isa i4 ?C)'),A('(#$genls ch cf)',UV),A('(#$isa ch ct)',UV),Q('(#$disjointWith ch cf)'),Q('(#$disjointWith ch cg)'),Q('(#$isa ?X ct)'),A('(#$siblingDisjointExceptions cf cg)',UV),Q('(#$disjointWith cf cg)'),Q('(#$disjointWith ch cg)'),A('(#$isa i4 cg)'),Q('(#$isa i4 ?C)'))
step('enum',Q('(#$not (#$isa i1 ce))'),A('(#$completelyEnumerableCollection ce)',UV),Q('(#$not (#$isa i1 ce))'),Q('(#$not (#$isa i4 ce))'),Q('(#$not (#$isa ?X ce))'),Q('(#$not (#$isa i2 ce))','m2'),U('(#$completelyEnumerableCollection ce)',UV),Q('(#$not (#$isa i1 ce))'),A('(#$completelyDecidableCollection ce)',UV),Q('(#$not (#$isa i1 ce))'),Q('(#$not (#$isa i4 ce))'),U('(#$completelyDecidableCollection ce)',UV))
step('coext',A('(#$coExtensional ca cx)',UV),Q('(#$isa ?X cx)'),Q('(#$genls cx ca)'),Q('(#$genls ca cx)'),Q('(#$genls cc cx)'),Q('(#$coExtensional cx ?X)'),Q('(#$coExtensional ca ?X)'),A('(#$isa i4 cx)'),Q('(#$isa i4 ca)'),U('(#$coExtensional ca cx)',UV),Q('(#$isa ?X cx)'),Q('(#$genls cx ca)'),Q('(#$isa i4 ca)'))
step('tgenls',A('(#$typeGenls ct ca)',UV),Q('(#$genls cf ca)'),Q('(#$genls ?X ca)'),Q('(#$typeGenls ct ?X)'),Q('(#$typeGenls ?X ca)'),A('(#$isa ce ct)',UV),Q('(#$genls ce ca)'),Q('(#$isa i4 ca)'),U('(#$typeGenls ct ca)',UV),Q('(#$genls ce ca)'),Q('(#$genls cf ca)'))
step('cycle',A('(#$genls ca cc)',UV),Q('(#$genls ca cc)'),Q('(#$isa ?X cc)'),Q('(#$genls ?X ca)'),Q('(#$genls ca ?X)'),Q('(#$nearestGenls cc ?X)'),Q('(#$coExtensional ca ?X)'),U('(#$genls ca cc)',UV),Q('(#$isa ?X cc)'),Q('(#$genls ca cc)'))
step('remove',U('(#$genls cb ca)',UV),Q('(#$isa ?X ca)'),Q('(#$genls cc ca)'),Q('(#$genls ?X ca)'),A('(#$genls cb ca)',UV),Q('(#$isa ?X ca)'),'(cyc-kill *cb*)',Q('(#$genls cc ca)'),Q('(#$isa ?X ca)'),Q('(#$isa i2 ?C)'),Q('(#$isa i1 ?C)'),Q('(#$genls cc ?X)'))
step('kill',*['(cyc-kill *%s*)'%v_ for v_,_ in terms if v_!='cb'])
creates=['(csetq *%s* (cyc-create-new-ephemeral "%s"))'%t for t in terms]
body=creates+steps
open(T+name+'-steps.txt','w').write('\n'.join(body)+'\n')
hdr=['(in-package :clyc)',';; The same steps as %s-server.subl, both made from %s-steps.txt. Compare the (:TAG ...) lines.'%(name,name),
'(setf *inference-debug?* nil *print-circle* nil *print-pretty* nil)',
"(defmacro pr (form) `(handler-case (print ,form) (error (e) (print (list :error ',(second form) (remove #\\Newline (princ-to-string e)))))))",
' '.join('(defvar *%s* nil)'%v for v,_ in terms)]
open(T+name+'-clyc.lisp','w').write('\n'.join(hdr+body)+'\n')
open(T+name+'-server.subl','w').write('\n'.join(l.replace('(pr ','(print ',1) if l.startswith('(pr ') else l for l in body)+'\n(halt-cyc-image)\n')

import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='metamt'
terms=[('c1', 'ClycMmKind'), ('c2', 'ClycMmSubKind'), ('i1', 'ClycMmItemA'), ('i2', 'ClycMmItemB'), ('m', 'ClycMmMt'), ('m2', 'ClycMmLowMt'), ('p1', 'clycMmA'), ('p2', 'clycMmB'), ('p3', 'clycMmC'), ('p4', 'clycMmD'), ('pa', 'clycMmE')]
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


setup=[A('(#$isa %s #$Collection)'%c,UV) for c in 'c1 c2'.split()]+[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa m2 #$Microtheory)',UV),A('(#$genlMt m2 m)',UV)]
for b_ in 'p1 p2 p3 p4 pa'.split():
    setup+= [A('(#$isa %s #$BinaryPredicate)'%b_,UV),A('(#$arg1Isa %s #$Thing)'%b_,UV),A('(#$arg2Isa %s #$Thing)'%b_,UV)]
setup+=[A('(#$isa i%d #$Individual)'%k,UV) for k in (1,2)]
step('setup',*setup)
B=lambda s,props='':[Q(s,'m',props),Q(s,'m2',props),Q(s,'#$BaseKB',props),Q(s,'#$EverythingPSC',props)]
step('isa',A('(#$isa i1 c2)','m2'),A('(#$genls c2 c1)','m2'),*B('(#$isa i1 ?C)'),*B('(#$nearestIsa i1 ?C)'),*B('(#$nearestIsa ?X c2)'),*B('(#$genls c2 ?X)'),*B('(#$nearestGenls c2 ?X)'),*B('(#$nearestGenls ?X c1)'),*B('(#$isa ?X c1)'),*B('(#$not (#$isa i2 c1))'))
step('preds',A('(#$genlPreds p2 p1)','m2'),A('(p2 i1 i2)','m2'),A('(p2 i2 i1)','m'),*B('(#$genlPreds p2 ?X)'),*B('(#$nearestGenlPreds p2 ?X)'),*B('(#$nearestGenlPreds ?X p1)'),*B('(p1 ?X ?Y)'),*B('(#$genlPreds ?X p1)'))
step('neg',A('(#$negationPreds p1 p3)','m2'),A('(#$negationInverse p1 p4)','m2'),*B('(#$negationPreds p1 ?X)'),*B('(#$negationPreds p2 ?X)'),*B('(#$negationPreds ?X p3)'),*B('(#$negationInverse p1 ?X)'),*B('(#$negationInverse p2 ?X)'),*B('(#$not (p3 i1 i2))'),*B('(#$not (p4 i2 i1))'),*B('(#$not (p3 i2 i1))'))
step('meta',A('(pa i1 i2)','m2'),*B('(#$assertionMt (pa i1 i2) ?M)'),*B('(#$assertionDirection (pa i1 i2) ?D)'),*B('(#$assertedTermSetSentences (#$TheSet i1 i2) ?S)'),*B('(#$termOfUnit ?X (#$JuvenileFn c2))'),*B('(#$knownSentence (pa i1 i2))'),*B('(#$unknownSentence (pa i1 i2))'),*B('(#$ist-Asserted ?M (pa i1 ?X))'),*B('(#$assertedSentence (#$genlPreds p2 ?X))'))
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

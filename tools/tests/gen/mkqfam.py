import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='qfam'
terms=[('c1','ClycQuKind'),('c2','ClycQuSubKind'),('c3','ClycQuOtherKind'),('i1','ClycQuItemA'),('i2','ClycQuItemB'),('i3','ClycQuItemC'),('j1','ClycQuOtherA'),
('m','ClycQuMt'),('pa','clycQuA'),('pb','clycQuB'),('u','clycQuMarked')]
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


setup=[A('(#$isa %s #$Collection)'%c,UV) for c in 'c1 c2 c3'.split()]+[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$genls c2 c1)',UV)]
for b_ in 'pa pb'.split():
    setup+= [A('(#$isa %s #$BinaryPredicate)'%b_,UV),A('(#$arg1Isa %s #$Thing)'%b_,UV),A('(#$arg2Isa %s #$Thing)'%b_,UV)]
setup+=[A('(#$isa u #$UnaryPredicate)',UV),A('(#$arg1Isa u #$Thing)',UV)]
setup+=[A('(#$isa i1 c2)'),A('(#$isa i2 c2)'),A('(#$isa i3 c1)'),A('(#$isa j1 c3)'),A('(pa i1 i2)'),A('(pa i2 i3)'),A('(pa i3 i1)'),A('(pb i1 j1)'),A('(u i1)'),A('(u i2)')]
step('setup',*setup)
step('exists',Q('(#$thereExists ?Y (pa ?X ?Y))'),Q('(#$thereExists ?X (#$thereExists ?Y (pa ?X ?Y)))'),Q('(#$and (#$isa ?X c1) (#$thereExists ?Y (pb ?X ?Y)))'),Q('(#$thereExistExactly 1 ?Y (pa i1 ?Y))'),Q('(#$thereExistAtLeast 2 ?Y (pa ?X ?Y))'),Q('(#$thereExistAtMost 1 ?Y (pa i1 ?Y))'),Q('(#$thereExists ?Y (#$and (pa ?X ?Y) (u ?Y)))'),Q('(#$thereExists ?Y (pb i3 ?Y))'))
step('forall',Q('(#$forAll ?X (#$implies (#$isa ?X c2) (u ?X)))'),Q('(#$forAll ?X (#$implies (#$isa ?X c1) (u ?X)))'),Q('(#$implies (#$isa ?X c2) (u ?X))'),Q('(#$forAll ?X (#$implies (u ?X) (#$isa ?X c2)))'),Q('(#$implies (pa i1 i3) (pa i1 i3))'),Q('(#$implies (u i3) (u i3))'),Q('(#$implies (u i1) (u i2))'),Q('(#$implies (u i1) (u i3))'),Q('(#$implies (u i3) (u i1))'))
step('or',Q('(#$or (pa ?X i2) (pb ?X j1))'),Q('(#$or (u ?X) (#$isa ?X c3))'),Q('(#$xor (u i1) (u i3))'),Q('(#$xor (u i1) (u i2))'),Q('(#$equiv (u i1) (u i2))'),Q('(#$equiv (u i1) (u i3))'),Q('(#$and (#$isa ?X c1) (#$or (u ?X) (pa ?X i1)))'),Q('(#$not (#$and (u i1) (u i3)))'),Q('(#$not (#$or (u i3) (pb i3 j1)))'),Q('(#$or (u i3) (u i1))'))
step('neg',Q('(#$and (#$isa ?X c1) (#$not (u ?X)))'),Q('(#$and (#$isa ?X c1) (#$unknownSentence (u ?X)))'),Q('(#$and (#$isa ?X c1) (#$unknownSentence (#$thereExists ?Y (pb ?X ?Y))))'),Q('(#$unknownSentence (u i3))'),Q('(#$knownSentence (u i1))'),Q('(#$and (pa ?X ?Y) (#$different ?X i1))'),Q('(#$and (pa ?X ?Y) (pa ?Y ?Z) (#$different ?X ?Z))'),Q('(#$and (pa ?X ?Y) (#$equals ?Y i2))'),Q('(#$and (pa ?X ?Y) (pa ?Y ?Z) (pa ?Z ?X))'),Q('(#$and (pa ?X ?Y) (#$not (#$equals ?X i1)))'))
step('sets',Q('(#$elementOf ?X (#$TheSet i1 i2 j1))'),Q('(#$and (#$elementOf ?X (#$TheSet i1 i2 j1)) (#$isa ?X c1))'),Q('(#$elementOf ?X (#$TheSetOf ?Y (u ?Y)))'),Q('(#$elementOf i3 (#$TheSetOf ?Y (#$thereExists ?Z (pa ?Y ?Z))))'),Q('(#$extentCardinality (#$TheCollectionOf ?Y (u ?Y)) ?N)'),Q('(#$isa ?X (#$TheCollectionOf ?Y (pa ?Y i2)))'),Q('(#$subsetOf (#$TheSet i1) (#$TheSet i1 i2))'),Q('(#$not (#$elementOf i3 (#$TheSet i1 i2)))'),Q('(#$and (u ?X) (#$not (#$elementOf ?X (#$TheSet i1))))'))
step('ist',Q('(#$ist m (u ?X))','#$BaseKB'),Q('(#$ist ?M (u i1))','#$EverythingPSC'),Q('(#$ist m (#$and (u ?X) (pa ?X ?Y)))','#$BaseKB'),Q('(#$and (#$ist m (u ?X)) (#$isa ?X c2))'),Q('(#$ist-Asserted m (u ?X))','#$BaseKB'),Q('(u ?X)','#$BaseKB'),Q('(#$ist #$BaseKB (u ?X))'),Q('(#$assertedSentence (u ?X))'))
step('props',Q('(pa ?X ?Y)','m','(:max-number 2)'),Q('(pa ?X ?Y)','m','(:return :bindings-and-supports)'),Q('(pa ?X ?Y)','m','(:return (:template ?X))'),Q('(pa ?X ?Y)','m','(:max-time 5)'),Q('(pa ?X ?Y)','m','(:answer-language :hl)'),Q('(#$and (pa ?X ?Y) (u ?Y))','m','(:max-number 1)'),Q('(#$and (pa ?X ?Y) (u ?Y))','m','(:productivity-limit 1)'))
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

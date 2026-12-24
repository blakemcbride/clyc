import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='viewscen'

terms=[(n,'ClycVi'+n.capitalize()) for n in 'top sci myth europe asia local creature horse bird dragon h1 h2 b1 b2 d1 d2 peg alps gobi'.split()]+[(n,'clycVi'+n.capitalize()) for n in 'livesin fears bigger rival flies real magical dangerous tame'.split()]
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
MTS='top sci myth europe asia local'.split()
def N(q,ds=(D1,),mts=MTS): return [Q(q,m_,d) for m_ in mts for d in (('',)+tuple(ds))]
def N0(q,mts=MTS): return [Q(q,m_) for m_ in mts]
# top <- sci, myth ; sci <- europe, asia ; europe & myth <- local
setup=[A('(#$isa %s #$Microtheory)'%m_,UV) for m_ in MTS]+[A('(#$genlMt top #$BaseKB)',UV),A('(#$genlMt sci top)',UV),A('(#$genlMt myth top)',UV),A('(#$genlMt europe sci)',UV),A('(#$genlMt asia sci)',UV),A('(#$genlMt local europe)',UV),A('(#$genlMt local myth)',UV)]
setup+=[A('(#$isa %s #$Collection)'%c,UV) for c in 'creature horse bird dragon'.split()]+[A('(#$genls %s creature)'%c,UV) for c in 'horse bird dragon'.split()]+[A('(#$disjointWith horse bird)',UV)]
def bp(p,a,b,extra=()):
    l=[A('(#$isa %s #$BinaryPredicate)'%p,UV),A('(#$arg1Isa %s %s)'%(p,a),UV),A('(#$arg2Isa %s %s)'%(p,b),UV)]
    return l+[A('(#$isa %s %s)'%(p,e),UV) for e in extra]
setup+=bp('livesin','creature','#$Thing')+bp('fears','creature','creature')+bp('bigger','creature','creature',('#$TransitiveBinaryPredicate',))+bp('rival','creature','creature',('#$SymmetricBinaryPredicate',))
for u_ in 'flies real magical dangerous tame'.split(): setup+=[A('(#$isa %s #$UnaryPredicate)'%u_,UV),A('(#$arg1Isa %s creature)'%u_,UV)]
setup+=[A('(#$isa %s #$Individual)'%p,UV) for p in 'alps gobi'.split()]
step('setup',*setup)
facts=[A('(#$isa h1 horse)','top'),A('(#$isa h2 horse)','europe'),A('(#$isa b1 bird)','top'),A('(#$isa b2 bird)','asia'),A('(#$isa d1 dragon)','myth'),A('(#$isa d2 dragon)','local'),A('(#$isa peg horse)','myth'),
 A('(real h1)','sci'),A('(real b1)','sci'),A('(real h2)','europe'),A('(real b2)','asia'),A('(#$not (real d1))','sci'),A('(magical d1)','myth'),A('(magical peg)','myth'),A('(flies peg)','myth'),A('(#$not (flies h1))','top'),
 A('(livesin h1 alps)','europe'),A('(livesin h1 gobi)','asia'),A('(livesin d1 alps)','myth'),A('(livesin b2 gobi)','asia'),A('(livesin d2 alps)','local'),
 A('(bigger d1 h1)','myth'),A('(bigger h1 b1)','top'),A('(bigger h2 h1)','europe'),A('(bigger d2 d1)','local'),A('(rival h1 h2)','europe'),A('(rival d1 peg)','myth')]
step('facts',*facts)
rules=[A('(#$implies (#$isa ?X bird) (flies ?X))','top'),A('(#$implies (#$isa ?X dragon) (flies ?X))','myth'),
 A('(#$implies (#$isa ?X dragon) (dangerous ?X))','myth'),A('(#$implies (#$and (#$isa ?X creature) (#$unknownSentence (real ?X))) (magical ?X))','sci'),
 A('(#$implies (#$and (dangerous ?X) (livesin ?X ?P) (livesin ?Y ?P) (#$different ?X ?Y)) (fears ?Y ?X))','top'),
 A('(#$implies (#$and (real ?X) (#$isa ?X horse)) (tame ?X))','sci'),
 A('(#$implies (#$and (magical ?X) (flies ?X)) (dangerous ?X))','local'),
 A('(#$implies (bigger ?X ?Y) (fears ?Y ?X))','asia')]
step('rules',*rules)
step('isa',*N0('(#$isa ?X horse)'),*N0('(#$isa ?X creature)'),*N0('(#$isa ?X dragon)'),*N0('(#$isa peg ?C)'),*N0('(#$not (#$isa peg bird))'))
step('flies',*N('(flies ?X)'),*N('(flies peg)'),*N('(#$not (flies h1))'),*N('(#$not (flies ?X))'))
step('real',*N('(real ?X)'),*N('(magical ?X)'),*N('(#$not (real d1))'),*N('(tame ?X)'))
step('danger',*N('(dangerous ?X)',(D1,D2)),*N('(fears ?Y ?X)',(D1,D2)),*N('(fears h1 ?X)',(D1,D2)))
step('trans',*N0('(bigger ?X b1)'),*N0('(bigger ?X ?Y)'),*N0('(bigger d2 ?X)'),*N0('(rival ?X ?Y)'),*N0('(livesin ?X alps)'),*N0('(#$and (livesin ?X ?P) (livesin ?Y ?P) (#$different ?X ?Y))'))
E='#$EverythingPSC'
step('ist',Q('(#$ist ?M (real h2))',E),Q('(#$ist ?M (flies peg))',E),Q('(#$ist ?M (#$isa d1 dragon))',E),Q('(#$ist ?M (bigger ?X h1))',E),Q('(#$ist myth (flies ?X))','top',D1),Q('(#$ist myth (flies ?X))','sci',D1),Q('(#$ist sci (magical ?X))','myth',D1),Q('(#$ist local (dangerous ?X))','top',D2),Q('(#$and (#$ist europe (livesin ?X ?P)) (#$ist asia (livesin ?X ?R)))','top'),Q('(#$and (#$ist myth (magical ?X)) (#$ist sci (real ?X)))',E),Q('(#$and (#$ist sci (real ?X)) (#$unknownSentence (#$ist myth (magical ?X))))',E),Q('(#$ist-Asserted ?M (livesin h1 ?P))',E),Q('(#$genlMt local ?M)','top'),Q('(#$genlMt ?M sci)','top'),Q('(flies ?X)','(#$MtUnionFn asia myth)',D1),Q('(real ?X)','(#$MtUnionFn asia europe)'),Q('(flies ?X)',E,D1),Q('(dangerous ?X)',E,D2))
step('clash',A('(real d1)','myth'),A('(real d1)','local'),A('(#$not (magical peg))','sci'),A('(#$not (flies b1))','sci'),A('(flies h1)','local'),A('(#$isa h1 bird)','asia'),*N('(real d1)',()),*N('(#$not (real d1))',()),*N('(flies b1)'),*N('(#$not (flies b1))'),*N('(magical peg)'))
step('relink',U('(#$genlMt local myth)',UV),*N0('(#$isa ?X dragon)'),*N('(flies ?X)'),*N('(dangerous ?X)',(D2,)),A('(#$genlMt local myth)',UV),A('(#$genlMt asia myth)',UV),*N('(dangerous ?X)',(D2,)),*N('(fears ?Y ?X)',(D2,)),U('(#$genlMt sci top)',UV),*N('(flies ?X)'),*N0('(#$isa ?X horse)'),A('(#$genlMt sci top)',UV),*N0('(#$isa ?X horse)'))
step('killmt','(cyc-kill *myth*)','(csetq *myth* (cyc-create-new-ephemeral "ClycViMyth"))',*N0('(#$isa ?X creature)',[m_ for m_ in MTS if m_!='myth']),*N('(flies ?X)',(D1,),[m_ for m_ in MTS if m_!='myth']),*N('(dangerous ?X)',(D2,),[m_ for m_ in MTS if m_!='myth']),Q('(#$genlMt local ?M)','top'),Q('(#$ist ?M (livesin ?X alps))',E))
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

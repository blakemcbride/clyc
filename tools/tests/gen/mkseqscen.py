import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='seqscen'
terms=[(n,'ClycSq'+n.capitalize()) for n in 'm stop person tfn s1 s2 s3 s4 s5 amy ben cat dan'.split()]+[(n,'clycSq'+n.capitalize()) for n in 'route trail party group chain first pair host listof setof total begin used social alone'.split()]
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


def emit(x):
    if isinstance(x,list):
        if len(x)>=3 and x[-2]=='.': return '(list* '+' '.join(emit(y) for y in x[:-2])+' '+emit(x[-1])+')'
        return '(list '+' '.join(emit(y) for y in x)+')'
    if x.startswith('?') or x.startswith(':'): return '(quote %s)'%x if x.startswith('?') else x
    if x.startswith('#$') or x.startswith('"') or re.match(r'^-?\d',x): return x
    return '*%s*'%x
D2='(:max-transformation-depth 2)'
def N(q,ds=(D1,),mt='m'): return [Q(q,mt)]+[Q(q,mt,d) for d in ds]
def NS(*qs,mt='m'): return [Q(q,mt) for q in qs]
setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV)]
setup+=[A('(#$isa %s #$Collection)'%c,UV) for c in 'stop person'.split()]+[A('(#$disjointWith stop person)',UV)]
for p,t in (('route','stop'),('trail','stop'),('party','person'),('group','person'),('chain','stop')): setup+=[A('(#$isa %s #$VariableArityPredicate)'%p,UV),A('(#$argsIsa %s %s)'%(p,t),UV)]
setup+=[A('(#$arityMin route 2)',UV),A('(#$arityMax route 4)',UV),A('(#$arityMin party 1)',UV)]
def bp(p,a,b): return [A('(#$isa %s #$BinaryPredicate)'%p,UV),A('(#$arg1Isa %s %s)'%(p,a),UV),A('(#$arg2Isa %s %s)'%(p,b),UV)]
setup+=bp('first','stop','stop')+bp('pair','stop','stop')+bp('host','person','person')+bp('listof','person','#$List')+bp('setof','person','#$SetOrCollection')+bp('total','person','#$Integer')
for u_,c in (('begin','stop'),('used','stop'),('social','person'),('alone','person')): setup+=[A('(#$isa %s #$UnaryPredicate)'%u_,UV),A('(#$arg1Isa %s %s)'%(u_,c),UV)]
setup+=[A('(#$isa tfn #$VariableArityFunction)',UV),A('(#$isa tfn #$ReifiableFunction)',UV),A('(#$argsIsa tfn stop)',UV),A('(#$resultIsa tfn stop)',UV)]
step('setup',*setup)
facts=[A('(#$isa %s stop)'%c) for c in 's1 s2 s3 s4 s5'.split()]+[A('(#$isa %s person)'%c) for c in 'amy ben cat dan'.split()]
facts+=[A('(route s1 s2)'),A('(route s1 s2 s3)'),A('(route s2 s3 s4 s5)'),A('(route s4 s1)'),A('(party amy)'),A('(party amy ben)'),A('(party ben cat dan)'),A('(party dan cat ben amy)'),
 A('(listof amy (#$TheList 1 2 3))'),A('(listof ben (#$TheList))'),A('(setof amy (#$TheSet s1 s2))'),A('(setof cat (#$TheSet))'),A('(first (tfn s1 s2) s1)'),A('(first (tfn s3) s3)'),A('(first (tfn s1 s2 s3) s1)')]
step('facts',*facts)
R=['(#$implies (route ?A . ?REST) (begin ?A))',
 '(#$implies (route . ?ARGS) (trail . ?ARGS))',
 '(#$implies (route ?A ?B . ?REST) (pair ?A ?B))',
 '(#$implies (party ?P . ?REST) (social ?P))',
 '(#$implies (party . ?ARGS) (group . ?ARGS))',
 '(#$implies (party ?P ?Q . ?REST) (host ?P ?Q))',
 '(#$implies (#$and (route ?A . ?REST) (route ?B ?A)) (chain ?B ?A . ?REST))',
 '(#$implies (first (tfn ?A . ?REST) ?A) (used ?A))',
 '(#$implies (#$and (party ?P) (#$unknownSentence (#$thereExists ?Q (party ?P ?Q)))) (alone ?P))',
 '(#$implies (listof ?P (#$TheList ?A . ?REST)) (total ?P ?A))']
for i,r in enumerate(R): step('r%d'%(i+1),A(r))
QS=['(route s1 . ?REST)','(route . ?ARGS)','(route ?A ?B)','(route ?A ?B ?C)','(route ?A ?B ?C ?D)','(route ?A ?B . ?REST)','(route s2 ?B . ?REST)','(party . ?ARGS)',
 '(begin ?A)','(trail . ?ARGS)','(trail ?A ?B)','(trail s1 . ?R)','(pair ?A ?B)','(social ?P)','(group . ?ARGS)','(group ?A ?B ?C)',
 '(host ?P ?Q)','(chain . ?ARGS)','(chain s4 . ?R)','(chain ?A ?B ?C)','(used ?A)','(alone ?P)','(total ?P ?A)','(first (tfn . ?ARGS) ?X)',
 '(first (tfn s1 . ?R) ?X)','(listof ?P (#$TheList . ?X))','(listof ?P (#$TheList ?A . ?X))','(setof ?P (#$TheSet . ?X))','(#$elementOf ?X (#$TheSet s1 s2))','(#$evaluate ?X (#$PlusFn 1 2 3 4))','(#$different s1 s2 s3)','(#$different s1 s2 s1)']
for i in range(0,len(QS),4):
    fs=[]
    for q in QS[i:i+4]: fs+=N(q)
    step('q%d'%(i//4+1),*fs)
step('bad',A('(route s1)'),A('(route s1 s2 s3 s4 s5)'),A('(route s1 amy)'),A('(party)'),A('(party s1)'),A('(first (tfn amy) s1)'),A('(first (tfn) s1)'),A('(route s5 . ?X)'),A('(#$implies (route ?A . ?R) (party . ?R))'),*NS('(route . ?ARGS)','(party . ?ARGS)'))
step('change',U('(route s1 s2 s3)'),*N('(trail . ?ARGS)'),*N('(chain . ?ARGS)'),A('(route s3 s1 s2 s4)'),*N('(begin ?A)'),*N('(pair ?A ?B)'),*N('(chain . ?ARGS)'),U('(party amy)'),*N('(alone ?P)'),*N('(social ?P)'),U('(#$arityMax route 4)',UV),A('(route s1 s2 s3 s4 s5)'),*N('(trail . ?ARGS)'))
step('killed','(cyc-kill *s2*)','(csetq *s2* (cyc-create-new-ephemeral "ClycSqS2"))',*N('(route . ?ARGS)'),*N('(trail . ?ARGS)'),*N('(first ?T ?X)'),'(cyc-kill *tfn*)','(csetq *tfn* (cyc-create-new-ephemeral "ClycSqTfn"))',*N('(first ?T ?X)'),*N('(used ?A)'),'(cyc-kill *party*)','(csetq *party* (cyc-create-new-ephemeral "clycSqParty"))',*N('(group . ?ARGS)'),*N('(social ?P)'))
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

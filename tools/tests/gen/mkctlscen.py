import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='ctlscen'
terms=[(n,'ClycCt'+n.capitalize()) for n in 'm member book genre ann bob cal b1 b2 b3 b4 crime poetry travel'.split()]+[(n,'clycCt'+n[0].upper()+n[1:]) for n in 'borrowed owns likes bookGenre banned trusted neverRead recommended keen'.split()]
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
D0='(:max-transformation-depth 0)'
def props(t,d=0): return '(quote (:return (:template %s) :max-transformation-depth %d))'%(t,d)
def R(q,t='?X',d=0,mt='m'): return '(sort (mapcar (function prin1-to-string) (new-cyc-query %s %s %s)) (function string<))'%(S(q),emit(mt),props(t,d))
setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa m2 #$Microtheory)',UV),A('(#$genlMt m2 m)',UV)]

setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV)]
setup+=[A('(#$isa %s #$Collection)'%c,UV) for c in 'member book genre'.split()]+[A('(#$genls %s #$Individual)'%c,UV) for c in 'member book genre'.split()]
def bp(p,a,b): return [A('(#$isa %s #$BinaryPredicate)'%p,UV),A('(#$arg1Isa %s %s)'%(p,a),UV),A('(#$arg2Isa %s %s)'%(p,b),UV)]
def up(p,a): return [A('(#$isa %s #$UnaryPredicate)'%p,UV),A('(#$arg1Isa %s %s)'%(p,a),UV)]
setup+=bp('borrowed','member','book')+bp('owns','member','book')+bp('likes','member','genre')+bp('bookGenre','book','genre')+bp('neverRead','member','book')+bp('recommended','member','book')
setup+=up('banned','member')+up('trusted','member')+up('keen','member')
step('setup',*setup)
facts=[A('(#$isa %s member)'%x) for x in 'ann bob cal'.split()]+[A('(#$isa %s book)'%x) for x in 'b1 b2 b3 b4'.split()]+[A('(#$isa %s genre)'%x) for x in 'crime poetry travel'.split()]
facts+=[A('(borrowed ann b1)'),A('(borrowed ann b2)'),A('(borrowed bob b3)'),A('(owns cal b4)'),A('(owns ann b1)'),A('(bookGenre b1 crime)'),A('(bookGenre b2 poetry)'),A('(bookGenre b3 crime)'),A('(bookGenre b4 travel)'),A('(likes cal poetry)'),A('(banned bob)')]
step('facts',*facts)
RS=['(#$implies (#$and (borrowed ?M ?B) (bookGenre ?B ?G)) (likes ?M ?G))',
'(#$implies (#$and (#$isa ?M member) (#$isa ?B book) (#$not (borrowed ?M ?B))) (neverRead ?M ?B))',
'(#$implies (#$and (likes ?M ?G) (bookGenre ?B ?G) (#$unknownSentence (borrowed ?M ?B))) (recommended ?M ?B))',
'(#$implies (#$and (#$isa ?M member) (#$not (banned ?M))) (trusted ?M))',
'(#$implies (owns ?M ?B) (borrowed ?M ?B))',
'(#$implies (#$and (likes ?M ?G) (likes ?M ?H) (#$different ?G ?H)) (keen ?M))']
step('rules',*[A(r) for r in RS])
QS=[('(borrowed ?M ?B)','(?M ?B)'),('(borrowed ann ?B)','?B'),('(borrowed ?M b3)','?M'),('(#$not (borrowed ann b3))',':y'),('(#$not (borrowed ann b1))',':y'),('(#$not (borrowed ?M b4))','?M'),('(#$unknownSentence (borrowed ann b3))',':y'),('(#$unknownSentence (borrowed cal b4))',':y'),
('(#$not (banned ann))',':y'),('(#$not (banned bob))',':y'),('(#$not (banned ?M))','?M'),('(#$not (owns ann b2))',':y'),('(#$not (owns ?M b1))','?M'),('(#$not (#$isa ann book))',':y'),('(#$not (#$isa b1 genre))',':y'),('(#$not (#$isa ?X genre))','?X'),
('(#$not (likes ann travel))',':y'),('(#$not (bookGenre b1 poetry))',':y'),('(#$knownSentence (borrowed ann b1))',':y'),('(#$assertedSentence (borrowed cal b4))',':y'),('(#$completeExtentAsserted ?P)','?P'),('(#$completeExtentEnumerable ?P)','?P'),('(#$backchainForbidden likes)',':y'),('(#$minimizeExtent banned)',':y'),('(#$backchainRequired ?P)','?P'),('(#$completeExtentDecidable owns)',':y')]
RL=[('(likes ?M ?G)','(?M ?G)'),('(likes ann ?G)','?G'),('(likes ?M crime)','?M'),('(neverRead ?M ?B)','(?M ?B)'),('(neverRead ann ?B)','?B'),('(recommended ?M ?B)','(?M ?B)'),('(recommended cal ?B)','?B'),('(trusted ?M)','?M'),('(trusted ann)',':y'),('(keen ?M)','?M'),('(borrowed ?M ?B)','(?M ?B)'),('(borrowed cal ?B)','?B'),('(#$not (borrowed cal b1))',':y'),('(#$not (likes cal crime))',':y'),('(#$not (likes ?M travel))','?M')]
def ask(tag,mt='m'):
    fs=[R(q,t,0,mt) for q,t in QS]
    for k in range(0,len(fs),8): step('%s%d'%(tag,k//8),*fs[k:k+8])
    for d in (0,1,2):
        fs=[R(q,t,d,mt) for q,t in RL]
        for k in range(0,len(fs),8): step('%sr%d%d'%(tag,d,k//8),*fs[k:k+8])
ask('t')
step('c1',A('(#$completeExtentAsserted borrowed)',UV),A('(#$minimizeExtent banned)',UV),A('(#$completelyEnumerableCollection genre)',UV),A('(#$completeExtentAsserted bookGenre)',UV))
ask('u')
step('c2',U('(#$completeExtentAsserted borrowed)',UV),U('(#$minimizeExtent banned)',UV),A('(#$completeExtentEnumerable borrowed)',UV),A('(#$completeExtentDecidable owns)',UV),A('(#$backchainForbidden likes)',UV),A('(#$completeExtentEnumerable banned)',UV))
ask('v')
step('c3',U('(#$backchainForbidden likes)',UV),U('(#$completeExtentEnumerable borrowed)',UV),A('(#$backchainRequired likes)',UV),A('(#$backchainForbiddenWhenUnboundInArg recommended 1)',UV),A('(#$completeExtentEnumerableForArg borrowed 1)',UV),A('(#$completelyDecidableCollection member)',UV),A('(#$completeExtentEnumerableForValueInArg owns ann 1)',UV))
ask('w')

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

import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'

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
def N(q,ds=(D1,D2),mt='m'): return [Q(q,mt)]+[Q(q,mt,d) for d in ds]

name='netscen'
terms=[(n,'ClycNe'+n.capitalize()) for n in 'm m2 host server laptop service'.split()+['h%d'%k for k in range(1,8)]+['ssh','web','db']]+[(n,'clycNe'+n.capitalize()) for n in 'link reach runs privileged idle open walled critical canuse twohop peer uplink feeds isolated exposed both'.split()]
setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa m2 #$Microtheory)',UV),A('(#$genlMt m2 m)',UV)]
setup+=[A('(#$isa %s #$Collection)'%c,UV) for c in 'host server laptop service'.split()]+[A('(#$genls server host)',UV),A('(#$genls laptop host)',UV),A('(#$disjointWith server laptop)',UV),A('(#$disjointWith host service)',UV)]
def bp(p,a,b,extra=()):
    l=[A('(#$isa %s #$BinaryPredicate)'%p,UV),A('(#$arg1Isa %s %s)'%(p,a),UV),A('(#$arg2Isa %s %s)'%(p,b),UV)]
    return l+[A('(#$isa %s %s)'%(p,e),UV) for e in extra]
setup+=bp('link','host','host',('#$SymmetricBinaryPredicate','#$IrreflexiveBinaryPredicate'))+bp('reach','host','host',('#$TransitiveBinaryPredicate',))+bp('privileged','host','service')+bp('canuse','host','service')+bp('twohop','host','host')+bp('peer','host','host')+bp('uplink','host','host',('#$AsymmetricBinaryPredicate',))+bp('feeds','host','host',('#$TransitiveBinaryPredicate',))
setup+=[A('(#$isa runs #$TernaryPredicate)',UV),A('(#$arg1Isa runs host)',UV),A('(#$arg2Isa runs service)',UV),A('(#$arg3Isa runs #$Integer)',UV)]
for u_,c in (('idle','host'),('open','host'),('walled','host'),('critical','host'),('isolated','host'),('exposed','host'),('both','host')): setup+=[A('(#$isa %s #$UnaryPredicate)'%u_,UV),A('(#$arg1Isa %s %s)'%(u_,c),UV)]
setup+=[A('(#$genlPreds link reach)',UV),A('(#$genlPreds uplink feeds)',UV),A('(#$genlInverse uplink reach)',UV)]
step('setup',*setup)
facts=[A('(#$isa h%d server)'%k) for k in (1,2,3)]+[A('(#$isa h%d laptop)'%k) for k in (4,5,6)]+[A('(#$isa h7 host)')]+[A('(#$isa %s service)'%s_) for s_ in ('ssh','web','db')]
facts+=[A('(link h1 h2)'),A('(link h3 h2)'),A('(link h3 h4)'),A('(link h5 h6)'),A('(uplink h4 h3)'),A('(uplink h3 h1)'),A('(uplink h6 h5)')]
facts+=[A('(runs h1 ssh 22)'),A('(runs h1 web 8080)'),A('(runs h2 db 5432)'),A('(runs h2 ssh 2222)'),A('(runs h5 web 80)'),A('(walled h2)'),A('(walled h6)')]
step('facts',*facts)
rules=[A('(#$implies (#$and (runs ?H ?S ?P) (#$lessThan ?P 1024)) (privileged ?H ?S))'),
 A('(#$implies (#$and (#$isa ?H server) (#$unknownSentence (#$thereExists ?S (#$thereExists ?P (runs ?H ?S ?P))))) (idle ?H))'),
 A('(#$implies (#$isa ?H host) (open ?H))'),
 A('(#$exceptWhen (walled ?H) (#$implies (#$isa ?H host) (open ?H)))'),
 A('(#$exceptFor h7 (#$implies (#$isa ?H host) (open ?H)))'),
 A('(#$equiv (critical ?H) (#$and (#$isa ?H server) (privileged ?H ssh)))'),
 A('(#$implies (#$and (reach ?X ?Y) (runs ?Y ?S ?P)) (canuse ?X ?S))'),
 A('(#$implies (#$and (link ?X ?Y) (link ?Y ?Z) (#$different ?X ?Z)) (twohop ?X ?Z))'),
 A('(#$implies (#$and (#$isa ?X ?C) (#$isa ?Y ?C) (#$genls ?C host) (#$different ?C host) (#$different ?X ?Y)) (peer ?X ?Y))'),
 A('(#$implies (#$and (#$isa ?H host) (#$unknownSentence (#$thereExists ?X (link ?H ?X)))) (isolated ?H))'),
 A('(#$implies (#$and (open ?H) (privileged ?H ?S)) (exposed ?H))'),
 A('(#$implies (#$and (canuse ?H ssh) (canuse ?H db)) (both ?H))')]
step('rules',*rules)
DS=(D1,D2)
step('closure',*N('(link h2 ?X)',()),*N('(link ?X h2)',()),*N('(link ?X ?Y)',()),*N('(link h1 h1)',()),*N('(#$not (link h1 h1))',()),*N('(reach h1 ?X)',()),*N('(reach ?X h1)',()),*N('(reach h4 ?X)',()),*N('(reach h5 ?X)',()),*N('(reach h7 ?X)',()),*N('(reach h1 h4)',()),*N('(reach h4 h1)',()),*N('(reach h1 h5)',()),*N('(reach h1 h1)',()),*N('(reach ?X ?Y)',()),*N('(#$not (reach h1 h5))',()),*N('(feeds h4 ?X)',()),*N('(feeds ?X h1)',()),*N('(feeds h1 ?X)',()),*N('(feeds h4 h1)',()),*N('(feeds ?X ?Y)',()),*N('(uplink ?X ?Y)',()),*N('(#$not (uplink h3 h4))',()),*N('(#$not (uplink h1 h4))',()),*N('(reach h3 h4)',()),*N('(reach h1 h3)',()))
step('rules1',*N('(privileged ?H ?S)',DS),*N('(privileged h1 ?S)',DS),*N('(privileged h2 ssh)',DS),*N('(idle ?H)',DS),*N('(open ?H)',DS),*N('(open h2)',DS),*N('(open h7)',DS),*N('(open h1)',DS),*N('(#$not (open h2))',DS),*N('(critical ?H)',DS),*N('(critical h1)',DS),*N('(critical h2)',DS),*N('(twohop ?X ?Z)',DS),*N('(twohop h1 ?Z)',DS),*N('(twohop h1 h1)',DS),*N('(peer h1 ?Y)',DS),*N('(peer ?X h4)',DS),*N('(peer h7 ?Y)',DS),*N('(peer ?X ?Y)',(D1,)),*N('(isolated ?H)',DS),*N('(exposed ?H)',DS),*N('(exposed h5)',DS))
step('canuse',*N('(canuse h4 ?S)',DS),*N('(canuse ?H db)',DS),*N('(canuse h5 ?S)',DS),*N('(canuse h6 ?S)',DS),*N('(canuse h1 ?S)',DS),*N('(canuse h1 web)',DS),*N('(canuse h7 ?S)',DS),*N('(canuse ?H ?S)',DS),*N('(both ?H)',DS),*N('(both h4)',DS),*N('(#$and (reach h4 ?Y) (runs ?Y ?S ?P))',()),*N('(#$and (runs ?Y ?S ?P) (reach h4 ?Y))',()),*N('(#$and (runs ?Y ?S ?P) (reach ?X ?Y))',()),*N('(#$and (reach ?X ?Y) (walled ?Y))',()),*N('(#$and (walled ?Y) (reach ?X ?Y))',()),*N('(#$and (#$isa ?X laptop) (reach ?X ?Y) (#$isa ?Y server))',()),*N('(#$and (feeds ?X ?Y) (runs ?Y ?S ?P))',()),*N('(#$and (feeds ?X ?Y) (reach ?Y ?Z) (walled ?Z))',()))
step('meta',*N('(#$assertedSentence (link h1 ?X))',()),*N('(#$assertedSentence (link h2 ?X))',()),*N('(#$assertedSentence (reach h1 ?X))',()),*N('(#$knownSentence (reach h1 h4))',()),*N('(#$knownSentence (privileged h1 ssh))',DS),*N('(#$unknownSentence (reach h1 h5))',()),*N('(#$xor (link h1 h2) (link h1 h5))',()),*N('(#$xor (link h1 h2) (link h3 h2))',()),*N('(#$equiv (link h1 h2) (link h2 h1))',()),*N('(#$equiv (link h1 h2) (link h1 h5))',()),*N('(#$or (link h1 ?X) (uplink ?X h1))',()),*N('(#$and (link h1 ?X) (#$not (walled ?X)))',()),*N('(#$and (#$isa ?H host) (#$unknownSentence (walled ?H)) (#$unknownSentence (open ?H)))',DS),*N('(#$implies (walled h2) (open h2))',DS),*N('(#$ist m (link h1 ?X))',(),'#$BaseKB'),*N('(#$ist ?M (walled h2))',(),'#$BaseKB'),*N('(#$trueSentence (reach h1 h4))',()),*N('(#$not (#$trueSentence (reach h1 h5)))',()),*N('(#$sentenceTruth (link h1 h2) ?TV)',()),*N('(#$thereExists ?X (#$and (link h1 ?X) (link ?X h3)))',()),*N('(#$thereExistExactly 2 ?X (link h2 ?X))',()),*N('(#$thereExistAtMost 1 ?X (link h2 ?X))',()))
step('bad',A('(link h1 h1)'),A('(uplink h3 h4)'),A('(uplink h1 h1)'),A('(link h1 ssh)'),A('(runs h1 ssh "22")'),A('(runs ssh h1 22)'),A('(reach h1 ssh)'),A('(#$isa h1 laptop)'),*N('(link h1 ?X)',()),*N('(uplink ?X ?Y)',()))
step('change',A('(link h4 h5)'),*N('(reach h1 ?X)',()),*N('(reach h6 ?X)',()),*N('(reach h1 h5)',()),*N('(canuse h4 ?S)',DS),*N('(both ?H)',DS),*N('(twohop h3 ?Z)',DS),U('(link h3 h2)'),*N('(reach h1 ?X)',()),*N('(reach h4 ?X)',()),*N('(link ?X h2)',()),*N('(canuse h4 ?S)',DS),*N('(isolated ?H)',DS),U('(walled h2)'),*N('(open ?H)',DS),*N('(exposed ?H)',DS),A('(runs h3 ssh 22)'),*N('(critical ?H)',DS),*N('(idle ?H)',DS),U('(runs h1 ssh 22)'),*N('(critical ?H)',DS),*N('(privileged ?H ?S)',DS),A('(link h7 h1)'),*N('(isolated ?H)',DS),*N('(reach h7 ?X)',()),*N('(reach ?X h7)',()),U('(uplink h3 h1)'),*N('(feeds h4 ?X)',()),*N('(reach h1 h3)',()))
step('local',A('(link h6 h7)','m2'),A('(walled h1)','m2'),A('(runs h4 db 99)','m2'),*N('(reach h7 ?X)',(),'m2'),*N('(reach h7 ?X)',()),*N('(open ?H)',DS,'m2'),*N('(open ?H)',DS),*N('(privileged h4 ?S)',DS,'m2'),*N('(canuse h5 ?S)',DS,'m2'),*N('(twohop h5 ?Z)',DS,'m2'),*N('(#$assertedSentence (link h6 ?X))',(),'m2'),*N('(#$ist ?M (link h6 ?X))',(),'#$BaseKB'))
step('killed','(cyc-kill *h2*)','(csetq *h2* (cyc-create-new-ephemeral "ClycNeH2"))',*N('(link ?X ?Y)',()),*N('(reach h1 ?X)',()),*N('(runs ?H ?S ?P)',()),*N('(canuse ?H ?S)',DS),'(cyc-kill *reach*)','(csetq *reach* (cyc-create-new-ephemeral "clycNeReach"))',*N('(link ?X ?Y)',()),*N('(canuse ?H ?S)',DS),*N('(feeds ?X ?Y)',()),'(cyc-kill *server*)','(csetq *server* (cyc-create-new-ephemeral "ClycNeServer"))',*N('(idle ?H)',DS),*N('(critical ?H)',DS),*N('(open ?H)',DS),*N('(peer ?X ?Y)',(D1,)))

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



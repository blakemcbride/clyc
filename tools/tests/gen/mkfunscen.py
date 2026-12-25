import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='funscen'
terms=[(n,'ClycFu'+n.capitalize()) for n in 'm m2 person place capital ann bob cal rome oslo lima'.split()]+[(n,'ClycFu'+n[0].upper()+n[1:]) for n in 'birthFn homeFn seatFn'.split()]+[(n,'clycFu'+n[0].upper()+n[1:]) for n in 'bornIn homeOf visited friend knowsOf banned compatriot stranger wellTravelled local free'.split()]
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
setup+=[A('(#$isa %s #$Collection)'%c,UV) for c in 'person place capital'.split()]+[A('(#$genls %s #$Individual)'%c,UV) for c in 'person place'.split()]+[A('(#$genls capital place)',UV)]
def bp(p,a,b): return [A('(#$isa %s #$BinaryPredicate)'%p,UV),A('(#$arg1Isa %s %s)'%(p,a),UV),A('(#$arg2Isa %s %s)'%(p,b),UV)]
setup+=bp('bornIn','person','place')+bp('homeOf','person','place')+bp('visited','person','place')+bp('friend','person','person')+bp('knowsOf','person','person')+bp('banned','person','place')+bp('compatriot','person','person')+bp('stranger','person','place')
for f_ in 'birthFn homeFn seatFn'.split(): setup+=[A('(#$isa %s #$UnaryFunction)'%f_,UV),A('(#$isa %s #$ReifiableFunction)'%f_,UV),A('(#$arg1Isa %s person)'%f_,UV),A('(#$resultIsa %s place)'%f_,UV)]
setup+=[A('(#$resultIsa seatFn capital)',UV),A('(#$genlFuncs seatFn homeFn)',UV),A('(#$functionCorrespondingPredicate-Canonical birthFn bornIn 2)',UV),A('(#$functionCorrespondingPredicate-Canonical homeFn homeOf 2)',UV)]
setup+=[A('(#$minimizeExtent banned)',UV),A('(#$isa wellTravelled #$UnaryPredicate)',UV),A('(#$isa local #$UnaryPredicate)',UV),A('(#$isa free #$UnaryPredicate)',UV)]
step('setup',*setup)
facts=[A('(#$isa %s person)'%x) for x in 'ann bob cal'.split()]+[A('(#$isa %s place)'%x) for x in 'rome oslo'.split()]+[A('(#$isa lima capital)')]
facts+=[A('(bornIn ann rome)'),A('(homeOf ann oslo)'),A('(bornIn bob (birthFn bob))'),A('(visited cal (birthFn ann))'),A('(visited cal (homeFn bob))'),A('(visited bob (seatFn cal))'),A('(visited ann rome)'),A('(visited ann oslo)'),A('(visited ann lima)'),A('(friend ann bob)'),A('(banned bob oslo)'),A('(homeOf cal lima)')]
step('facts',*facts)
RS=['(#$implies (#$and (bornIn ?X ?P) (bornIn ?Y ?P) (#$different ?X ?Y)) (compatriot ?X ?Y))',
'(#$implies (#$and (homeOf ?X ?P) (bornIn ?X ?P)) (local ?X))',
'(#$implies (#$and (#$isa ?X person) (#$isa ?P place) (#$not (banned ?X ?P))) (free ?X))',
'(#$implies (#$and (visited ?X ?A) (visited ?X ?B) (visited ?X ?C) (#$different ?A ?B ?C)) (wellTravelled ?X))',
'(#$implies (#$and (#$isa ?X person) (#$isa ?P place) (#$unknownSentence (visited ?X ?P))) (stranger ?X ?P))']
step('rules',*[A(r) for r in RS])
QS=[('(bornIn ?X ?P)','(?X ?P)'),('(bornIn ann ?P)','?P'),('(bornIn ann (birthFn ann))',':y'),('(bornIn bob (birthFn bob))',':y'),('(bornIn cal (birthFn cal))',':y'),('(bornIn cal ?P)','?P'),('(bornIn ?X (birthFn ?X))','?X'),
('(homeOf bob ?P)','?P'),('(homeOf bob (homeFn bob))',':y'),('(homeOf ?X (homeFn bob))','?X'),('(homeOf cal (seatFn cal))',':y'),('(homeOf ?X ?P)','(?X ?P)'),
('(#$equals (birthFn ann) ?X)','?X'),('(#$equals (birthFn ann) rome)',':y'),('(#$equals (homeFn ann) oslo)',':y'),('(#$equals (seatFn cal) (homeFn cal))',':y'),
('(visited cal ?P)','?P'),('(visited cal rome)',':y'),('(visited cal (birthFn ann))',':y'),('(visited ?X (homeFn bob))','?X'),('(#$isa (seatFn cal) ?C)','?C'),('(#$isa (birthFn ann) capital)',':y'),
('(#$genlFuncs seatFn ?F)','?F'),('(#$genlFuncs ?F homeFn)','?F'),('(#$functionCorrespondingPredicate-Canonical ?F bornIn ?N)','(?F ?N)'),
('(#$not (banned ann oslo))',':y'),('(#$not (banned bob oslo))',':y'),('(#$not (banned ?X oslo))','?X'),('(#$not (visited cal oslo))',':y'),('(#$not (friend ann cal))',':y'),('(#$unknownSentence (banned ann oslo))',':y'),
('(#$trueSentence (bornIn ann rome))',':y'),('(#$trueSentence (bornIn ann oslo))',':y'),('(#$trueSentence (#$and (bornIn ann rome) (friend ann bob)))',':y'),('(#$trueSentence (#$not (banned ann oslo)))',':y'),('(#$trueSentence (bornIn ann ?P))','?P'),
('((#$Kappa (?A ?B) (#$and (visited ?A ?B) (#$isa ?B capital))) ?X ?Y)','(?X ?Y)'),('((#$Kappa (?A) (#$thereExists ?B (friend ?A ?B))) ?X)','?X'),('(bornIn ann ((#$Lambda (?Z) rome) bob))',':y'),
('((#$FunctionToArg 2 bornIn) ann)',':y'),('(#$equals ?X ((#$FunctionToArg 2 bornIn) ann))','?X'),('(#$evaluate ?X ((#$FunctionToArg 2 bornIn) ann))','?X'),
('(#$nearestIsa (seatFn cal) ?C)','?C'),('(#$nearestIsa lima ?C)','?C'),('(#$nearestGenls capital ?C)','?C'),('(#$nearestCommonGenls capital person ?C)','?C'),('(#$nearestCommonIsa lima rome ?C)','?C'),('(#$nearestCommonIsa ann rome ?C)','?C')]
RL=[('(compatriot ?X ?Y)','(?X ?Y)'),('(local ?X)','?X'),('(free ?X)','?X'),('(wellTravelled ?X)','?X'),('(stranger ?X ?P)','(?X ?P)'),('(stranger cal ?P)','?P')]
def ask(tag,mt='m'):
    fs=[R(q,t,0,mt) for q,t in QS]
    for k in range(0,len(fs),8): step('%s%d'%(tag,k//8),*fs[k:k+8])
    step(tag+'r',*[R(q,t,d,mt) for q,t in RL for d in (0,1)])
ask('t')
step('c1',A('(homeOf ann rome)'),A('(bornIn cal rome)'),A('(#$equals (birthFn bob) oslo)'),A('(banned ann oslo)'),U('(#$minimizeExtent banned)',UV),A('(visited cal lima)'),A('(#$functionCorrespondingPredicate-Canonical seatFn visited 2)',UV))
ask('u')
step('c2',A('(#$minimizeExtent friend)',UV),A('(#$minimizeExtent banned)','m2'),A('(bornIn bob lima)','m2'),U('(#$genlFuncs seatFn homeFn)',UV),U('(#$functionCorrespondingPredicate-Canonical birthFn bornIn 2)',UV))
ask('v','m2')
step('c3','(cyc-kill *rome*)','(cyc-kill *homeFn*)')
ask('x')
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

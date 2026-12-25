import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='retscen'
terms=[(n,'ClycRt'+n.capitalize()) for n in 'm m2 author book a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 b6 b7 edfn'.split()]+[(n,'clycRt'+n.capitalize()) for n in 'wrote pages cites reaches coauthor weight hasedition readby prolific longbook'.split()]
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
D0='(:max-transformation-depth 0)'
def props(t,extra='',d=1): return '(quote (:return %s :max-transformation-depth %d%s))'%(t,d,(' '+extra) if extra else '')
def RAW(q,t,extra='',d=1,mt='m'): return '(new-cyc-query %s %s %s)'%(S(q),emit(mt),props(t,extra,d))
def SRT(x): return '(sort (mapcar (function prin1-to-string) %s) (function string<))'%x
def R(q,t,extra='',d=1,mt='m'): return SRT(RAW(q,'(:template %s)'%t,extra,d,mt))
def L(q,t,extra='',d=1,mt='m'): return '(length %s)'%RAW(q,t,extra,d,mt)
setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa m2 #$Microtheory)',UV),A('(#$genlMt m2 m)',UV)]
setup+=[A('(#$isa %s #$Collection)'%c,UV) for c in 'author book'.split()]+[A('(#$genls %s #$Individual)'%c,UV) for c in 'author book'.split()]
def bp(p,a,b): return [A('(#$isa %s #$BinaryPredicate)'%p,UV),A('(#$arg1Isa %s %s)'%(p,a),UV),A('(#$arg2Isa %s %s)'%(p,b),UV)]
setup+=bp('wrote','author','book')+bp('pages','book','#$Integer')+bp('cites','book','book')+bp('reaches','book','book')+bp('coauthor','author','author')+bp('weight','book','#$Integer')+bp('hasedition','book','book')+bp('readby','book','author')
for u_ in 'prolific longbook'.split(): setup+=[A('(#$isa %s #$UnaryPredicate)'%u_,UV)]
setup+=[A('(#$arg1Isa prolific author)',UV),A('(#$arg1Isa longbook book)',UV)]
setup+=[A('(#$isa edfn #$BinaryFunction)',UV),A('(#$isa edfn #$ReifiableFunction)',UV),A('(#$arg1Isa edfn book)',UV),A('(#$arg2Isa edfn #$Integer)',UV),A('(#$resultIsa edfn book)',UV)]
step('setup',*setup)
facts=[A('(#$isa a%d author)'%k) for k in range(1,6)]+[A('(#$isa b%d book)'%k) for k in range(1,8)]
W=[(1,1),(1,2),(1,3),(2,3),(2,4),(3,5),(4,5),(4,6),(3,6)]
facts+=[A('(wrote a%d b%d)'%w) for w in W]
P={1:120,2:350,3:400,4:90,5:301,6:300,7:800}
facts+=[A('(pages b%d %d)'%kv) for kv in P.items()]
facts+=[A('(cites b%d b%d)'%c) for c in [(1,2),(2,3),(3,4),(5,6),(6,5),(7,1)]]
step('facts',*facts)
RS=['(#$implies (#$and (wrote ?A ?B) (wrote ?A ?C) (#$different ?B ?C)) (prolific ?A))',
'(#$implies (#$and (pages ?B ?N) (#$greaterThan ?N 300)) (longbook ?B))',
'(#$implies (#$and (wrote ?A ?X) (wrote ?B ?X) (#$different ?A ?B)) (coauthor ?A ?B))',
'(#$implies (cites ?X ?Y) (reaches ?X ?Y))',
'(#$implies (#$and (cites ?X ?Y) (reaches ?Y ?Z)) (reaches ?X ?Z))',
'(#$implies (#$and (pages ?B ?N) (#$evaluate ?W (#$TimesFn ?N 2))) (weight ?B ?W))',
'(#$implies (longbook ?B) (hasedition ?B (edfn ?B 2)))',
'(#$implies (#$and (wrote ?A ?B) (coauthor ?A ?C)) (readby ?B ?C))']
step('rules',*[A(r) for r in RS])
QS=[('(prolific ?A)',['?A','(:p ?A)','(?A ?A)','"x"','(?A . ?A)']),
('(longbook ?B)',['?B','(#$isa ?B book)','(:n 1 ?B "s")']),
('(coauthor ?A ?B)',['?A','?B','(?A ?B)','(?B ?A)','(#$and (wrote ?A ?X) ?B)']),
('(coauthor a1 ?B)',['?B','(a1 ?B)','?A']),
('(coauthor a3 a4)',['?B',':yes','(a3 a4)']),
('(coauthor a1 a5)',[':yes']),
('(reaches b1 ?Y)',['?Y','(b1 ?Y)']),
('(reaches ?X b4)',['?X']),
('(reaches ?X ?Y)',['(?X ?Y)','?X']),
('(weight ?B ?W)',['?W','(?B ?W)','(#$TimesFn ?W 2)']),
('(weight b7 ?W)',['?W']),
('(hasedition ?B ?E)',['?E','(?B ?E)','(?E)']),
('(readby ?B ?C)',['(?B ?C)','?C']),
('(#$and (prolific ?A) (wrote ?A ?B) (longbook ?B))',['(?A ?B)','?A','?B']),
('(#$and (wrote ?A ?B) (weight ?B ?W) (#$greaterThan ?W 700))',['(?A ?W)','?W']),
('(#$thereExists ?B (#$and (wrote ?A ?B) (longbook ?B)))',['?A','(?A ?B)']),
('(#$or (prolific ?A) (wrote ?A b4))',['?A']),
('(#$and (coauthor ?A ?B) (#$unknownSentence (prolific ?B)))',['(?A ?B)'])]
def allq(tag,ds=(0,1,2),mt='m'):
    fs=[]
    for q,ts in QS:
        for t in ts:
            for d in ds: fs.append(R(q,t,'',d,mt))
    for k in range(0,len(fs),12): step('%s%d'%(tag,k//12),*fs[k:k+12])
allq('t')
# other return kinds, limits and answer languages on rule answers
step('kinds',*[L(q,k,'',d) for q in ['(prolific ?A)','(coauthor a3 a4)','(reaches b1 ?Y)','(weight ?B ?W)'] for k in [':bindings',':supports',':bindings-and-supports',':answer'] for d in (0,1)])
step('bind',*[SRT(RAW(q,':bindings','',1)) for q in ['(prolific ?A)','(coauthor a3 a4)','(coauthor a1 a5)','(weight b7 ?W)','(hasedition b2 ?E)','(coauthor ?A ?B)']])
step('nsup',*[SRT('(mapcar (function length) %s)'%RAW(q,':supports','',d)) for q in ['(prolific ?A)','(longbook ?B)','(reaches b1 ?Y)','(weight b7 ?W)','(coauthor a3 a4)'] for d in (1,2)])
step('max',*[L(q,'(:template %s)'%t,':max-number %d'%n,d) for q,t in [('(coauthor ?A ?B)','?A'),('(reaches ?X ?Y)','(?X ?Y)'),('(prolific ?A)','?A'),('(weight ?B ?W)','?W')] for n in (1,2,3) for d in (1,2)])
step('lang',*[R(q,t,':answer-language %s'%l,1) for q,t in [('(hasedition ?B ?E)','?E'),('(hasedition ?B ?E)','(?B ?E)'),('(weight ?B ?W)','(?B ?W)')] for l in (':el',':hl')])
step('dup',*[L(q,'(:template %s)'%t,'',d) for q,t in [('(coauthor ?A ?B)','?A'),('(reaches ?X ?Y)','?X'),('(wrote ?A ?B)','?A'),('(wrote ?A ?B)',':k'),('(readby ?B ?C)','?C')] for d in (0,1,2)])
# changes
step('c1',U('(wrote a1 b2)'),U('(pages b3 400)'),A('(pages b3 250)'),A('(cites b4 b7)'))
allq('u',ds=(1,2))
step('c2',A('(wrote a5 b7)','m2'),A('(wrote a5 b1)','m2'),A('(pages b4 999)','m2'),U('(cites b6 b5)'))
allq('v',ds=(1,),mt='m2')
allq('w',ds=(1,))
step('c3','(cyc-kill *b5*)','(cyc-kill *a2*)')
allq('x',ds=(1,2))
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

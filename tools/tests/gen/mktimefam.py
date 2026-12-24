import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='timefam'
terms=[('i1', 'ClycTiItemA'), ('i2', 'ClycTiItemB'), ('i3', 'ClycTiItemC'), ('m', 'ClycTiMt'), ('m2', 'ClycTiLowMt'), ('u', 'clycTiMarked'), ('v', 'clycTiNoted'), ('w', 'clycTiSeen')]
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


def AT(s,mt,props=''): return '(cyc-assert %s %s%s)'%(S(s),S(mt),' (quote %s)'%props if props else '')
def UT(s,mt): return '(cyc-unassert %s %s)'%(S(s),S(mt))
Y=lambda m,t:'(#$MtSpace %s (#$MtTimeDimFn %s))'%(m,t)
Y2000=Y('m','(#$YearFn 2000)'); MAY=Y('m','(#$MonthFn #$May (#$YearFn 2000))'); Y2001=Y('m','(#$YearFn 2001)'); DEC=Y('m','(#$DecadeFn 200)'); L2000=Y('m2','(#$YearFn 2000)'); ALW=Y('m','#$Always-TimeInterval'); NOW=Y('m','#$Now')
setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa m2 #$Microtheory)',UV),A('(#$genlMt m2 m)',UV)]
for b_ in 'u v w'.split():
    setup+= [A('(#$isa %s #$UnaryPredicate)'%b_,UV),A('(#$arg1Isa %s #$Thing)'%b_,UV)]
setup+=[A('(#$isa i%d #$Individual)'%k,UV) for k in (1,2,3)]
step('setup',*setup)
ALLQ=lambda s:[Q(s,'m'),Q(s,Y2000),Q(s,MAY),Q(s,Y2001),Q(s,L2000),Q(s,'m2'),Q(s,'#$EverythingPSC'),Q(s,'#$InferencePSC'),Q(s,ALW),Q(s,NOW)]
step('year',AT('(u i1)',Y2000),*ALLQ('(u ?X)'))
step('month',AT('(u i2)',MAY),*ALLQ('(u ?X)'))
step('plain',A('(u i3)'),*ALLQ('(u ?X)'))
step('ist',Q('(#$ist ?M (u i1))','#$EverythingPSC'),Q('(#$ist %s (u ?X))'%Y2000,'#$BaseKB'),Q('(#$ist m (u ?X))','#$BaseKB'),Q('(#$ist %s (u ?X))'%MAY,'#$BaseKB'),Q('(#$not (u i1))','m'),Q('(#$not (u i1))',Y2001),Q('(#$unknownSentence (u i1))',Y2001),Q('(#$assertedSentence (u ?X))',Y2000))
step('rule',A('(#$implies (u ?X) (v ?X))'),Q('(v ?X)','m',D1),Q('(v ?X)',Y2000,D1),Q('(v ?X)',MAY,D1),Q('(v ?X)',Y2001,D1),A('(#$implies (u ?X) (w ?X))','m',FW),Q('(w ?X)','m'),Q('(w ?X)',Y2000),Q('(w ?X)',MAY),Q('(w ?X)','#$EverythingPSC'),Q('(#$ist ?M (w i1))','#$EverythingPSC'))
step('undo',UT('(u i1)',Y2000),Q('(u ?X)',Y2000),Q('(w ?X)',Y2000),Q('(w ?X)','#$EverythingPSC'),UT('(u i2)','m'),Q('(u ?X)',MAY),UT('(u i2)',MAY),Q('(u ?X)',MAY),Q('(w ?X)','#$EverythingPSC'))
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

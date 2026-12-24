import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='tmsfam'
terms=[('c1','ClycTmKind'),('c2','ClycTmSubKind'),('i1','ClycTmItemA'),('i2','ClycTmItemB'),('i3','ClycTmItemC'),
('m','ClycTmMt'),('m2','ClycTmLowMt'),('pa','clycTmA'),('pb','clycTmB'),('pc','clycTmC'),('pd','clycTmD'),('pe','clycTmE'),('ph','clycTmH'),('pk','clycTmK'),('u','clycTmMarked'),('v','clycTmNoted')]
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
setup=[A('(#$isa %s #$Collection)'%c,UV) for c in 'c1 c2'.split()]+[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa m2 #$Microtheory)',UV),A('(#$genlMt m2 m)',UV),A('(#$genls c2 c1)',UV)]
for b_ in 'pa pb pc pd pe ph pk'.split():
    setup+= [A('(#$isa %s #$BinaryPredicate)'%b_,UV),A('(#$arg1Isa %s #$Thing)'%b_,UV),A('(#$arg2Isa %s #$Thing)'%b_,UV)]
for b_ in 'u v'.split():
    setup+= [A('(#$isa %s #$UnaryPredicate)'%b_,UV),A('(#$arg1Isa %s #$Thing)'%b_,UV)]
setup+=[A('(#$isa i1 c2)'),A('(#$isa i2 c1)'),A('(#$isa i3 c1)')]
step('setup',*setup)
step('chain',A('(#$implies (pa ?X ?Y) (pb ?X ?Y))','m',FW),A('(#$implies (pb ?X ?Y) (pc ?X ?Y))','m',FW),A('(pa i1 i2)'),N('pb'),N('pc'),U('(pa i1 i2)'),N('pb'),N('pc'),A('(pa i1 i2)'),N('pc'),U('(pb i1 i2)'),N('pb'),N('pc'),U('(#$implies (pa ?X ?Y) (pb ?X ?Y))'),N('pb'),N('pc'),A('(#$implies (pa ?X ?Y) (pb ?X ?Y))','m',FW),N('pb'),N('pc'))
step('two',A('(pc i1 i2)'),N('pc'),U('(pa i1 i2)'),N('pb'),N('pc'),U('(pc i1 i2)'),N('pc'),A('(pa i1 i2)'),A('(pc i1 i2)'),U('(pc i1 i2)'),N('pc'),Q('(#$assertedSentence (pc i1 i2))'),A('(pc i1 i2)'),U('(#$implies (pb ?X ?Y) (pc ?X ?Y))'),N('pc'),U('(pc i1 i2)'),N('pc'),U('(pa i1 i2)'),N('pb'))
step('circle',A('(#$implies (pd ?X ?Y) (pe ?X ?Y))','m',FW),A('(#$implies (pe ?X ?Y) (pd ?X ?Y))','m',FW),A('(pd i1 i2)'),N('pd'),N('pe'),U('(pd i1 i2)'),N('pd'),N('pe'),A('(pe i2 i3)'),N('pd'),A('(pd i2 i3)'),U('(pe i2 i3)'),N('pd'),N('pe'),U('(pd i2 i3)'),N('pd'),N('pe'))
step('join',A('(#$implies (#$and (ph ?X ?Y) (ph ?Y ?Z)) (pk ?X ?Z))','m',FW),A('(ph i1 i2)'),N('pk'),A('(ph i2 i3)'),N('pk'),A('(ph i3 i1)'),N('pk'),U('(ph i2 i3)'),N('pk'),A('(ph i2 i3)'),N('pk'),'(cyc-kill *i3*)',N('pk'),N('ph'),'(csetq *i3* (cyc-create-new-ephemeral "ClycTmItemC"))',A('(#$isa i3 c1)'),N('pk'))
step('isa',A('(#$implies (#$isa ?X c1) (u ?X))','m',FW),Q('(u ?X)'),U('(#$genls c2 c1)',UV),Q('(u ?X)'),A('(#$genls c2 c1)',UV),Q('(u ?X)'),U('(#$isa i1 c2)'),Q('(u ?X)'),A('(#$isa i1 c1)'),A('(#$isa i1 c2)'),Q('(u ?X)'),U('(#$isa i1 c1)'),Q('(u ?X)'),Q('(u ?X)','m2'),Q('(u ?X)','#$BaseKB'))
step('mts',A('(#$implies (u ?X) (v ?X))','m2',FW),Q('(v ?X)','m2'),Q('(v ?X)','m'),A('(u i1)','m2'),Q('(v ?X)','m2'),U('(#$genlMt m2 m)',UV),Q('(v ?X)','m2'),Q('(u ?X)','m2'),A('(#$genlMt m2 m)',UV),Q('(v ?X)','m2'),Q('(#$ist ?M (v i2))','#$EverythingPSC'))
step('contra',A('(#$not (v i2))','m2'),Q('(v i2)','m2'),Q('(#$not (v i2))','m2'),Q('(v ?X)','m2'),A('(#$not (u i3))'),Q('(u i3)'),Q('(#$not (u i3))'),Q('(u ?X)'),Q('(v ?X)','m2'),U('(#$not (u i3))'),Q('(u ?X)'),Q('(v ?X)','m2'),A('(u i3)'),A('(#$not (u i3))'),Q('(u i3)'),Q('(#$not (u i3))'))
step('except',A('(#$implies (pa ?X ?Y) (pe ?X ?Y))','m'),A('(pa i2 i3)'),A('(pa i1 i3)'),Q('(pe ?X ?Y)','m',D1),A('(#$exceptWhen (#$isa ?X c2) (#$implies (pa ?X ?Y) (pe ?X ?Y)))','m'),Q('(pe ?X ?Y)','m',D1),U('(#$exceptWhen (#$isa ?X c2) (#$implies (pa ?X ?Y) (pe ?X ?Y)))','m'),Q('(pe ?X ?Y)','m',D1),N('pb'),N('pc'))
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

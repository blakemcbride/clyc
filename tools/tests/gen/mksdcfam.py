import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='sdcfam'
terms=[('x1', 'ClycSdItem1'), ('x2', 'ClycSdItem2'), ('x3', 'ClycSdItem3'), ('x4', 'ClycSdItem4'), ('x5', 'ClycSdItem5'), ('x6', 'ClycSdItem6'), ('x7', 'ClycSdItem7'), ('x8', 'ClycSdItem8'), ('m', 'ClycSdMt')]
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


step('setup',A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV))
pairs=[('#$Dog','#$Cat'),('#$Dog','#$Planet'),('#$Dog','#$Microtheory'),('#$Poodle','#$Collie'),('#$Dog','#$Collection'),('#$Planet','#$City'),('#$Person','#$Dog'),('#$MaleHuman','#$FemaleHuman')]
for k,(a,b) in enumerate(pairs,1):
    x='x%d'%k
    step('p%d'%k,A('(#$isa %s %s)'%(x,a)),Q('(#$not (#$isa %s %s))'%(x,b)),Q('(#$disjointWith %s %s)'%(a,b)),A('(#$isa %s %s)'%(x,b)),Q('(#$isa %s %s)'%(x,b)),Q('(#$not (#$isa %s %s))'%(x,b)),Q('(#$admittedSentence (#$isa %s %s))'%(x,b)))
step('args',A('(#$spouse x1 #$AbrahamLincoln)'),A('(#$genlMt x2 #$BaseKB)'),A('(#$capitalCity #$France x2)'),A('(#$arity x1 2)'),A('(#$genls x1 #$Dog)'),A('(#$spouse x7 x6)'),A('(#$spouse x7 #$PlanetMars)'),A('(#$biologicalMother x7 x1)'),Q('(#$not (#$spouse x1 #$AbrahamLincoln))'),Q('(#$not (#$spouse x7 #$PlanetMars))'),Q('(#$admittedArgument x1 1 #$spouse)'),Q('(#$admittedArgument x7 1 #$spouse)'),Q('(#$admittedArgument x6 1 #$spouse)'))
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

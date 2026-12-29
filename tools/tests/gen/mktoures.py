import re,sys
# toures: the result types of a new function term, by the type of the
# function's argument place (the function's #$resultIsa is a new collection).
# After toufwd: when a function term is made, do forward rules over its
# #$termOfUnit fact fire? By the type of the function's first argument place
# and the kind of term put there.
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='toures'
kinds=[('thing','(#$arg1Isa %s #$Thing)'),('cstr','(#$arg1Isa %s #$CharacterString)'),('pname','(#$arg1Isa %s #$ProperNameString)'),('qstr','(#$arg1QuotedIsa %s #$SubLString)'),('int','(#$arg1Isa %s #$Integer)'),('pos','(#$arg1Isa %s #$PositiveInteger)'),('real','(#$arg1Isa %s #$RealNumber)'),('qint','(#$arg1QuotedIsa %s #$SubLInteger)'),('col','(#$arg1Isa %s col)'),('ind','(#$arg1Isa %s #$Individual)'),('qterm','(#$arg1QuotedIsa %s #$CycLTerm)'),('list','(#$arg1Isa %s #$List)'),('colt','(#$arg1Isa %s #$Collection)'),('date','(#$arg1Isa %s #$Date)')]
terms=[('m','ClycTrMt'),('u','clycTrU'),('u2','clycTrU2'),('col','ClycTrCol'),('a','ClycTrA'),('b','ClycTrB'),('c2','ClycTrCtwo')]+[('f'+k,'ClycTr%sFn'%k.capitalize()) for k,_ in kinds]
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
def Q(s,mt='m',props=''): return '(length (new-cyc-query %s %s%s))'%(S(s),emit(mt),' (quote %s)'%props if props else '')
def F(fn,*args): return '(%s %s)'%(fn,' '.join(emit(a) for a in args))
def FL(fn,*args): return '(length (%s %s))'%(fn,' '.join(emit(a) for a in args))
steps=[]
def step(tag,*forms): steps.append('(pr (list :%s %s))'%(tag,' '.join(forms)))
UV='#$UniversalVocabularyMt'; BK='#$BaseKB'; PSC='#$EverythingPSC'; MT='#$Microtheory'
D1='(:max-transformation-depth 1)'


def QA(s,mt='m',props=''): return '(names (new-cyc-query %s %s%s))'%(S(s),emit(mt),' (quote %s)'%props if props else '')
BK='#$BaseKB'
FW='(:direction :forward)'
vals={'thing':['"s"','7','a'],'cstr':['"s"','"Athens"'],'pname':['"Athens"'],'qstr':['"s"'],'int':['7','-2'],'pos':['7'],'real':['7','2.5'],'qint':['7'],'col':['a','b'],'ind':['a','b'],'qterm':['a','"s"','7'],'list':['(#$TheList a b)','(#$TheList)'],'colt':['col','c2'],'date':['(#$YearFn 2000)','(#$DayFn 3 (#$MonthFn #$May (#$YearFn 2000)))']}
step('setup',A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa col #$Collection)',UV),A('(#$isa c2 #$Collection)',UV),A('(#$isa a col)',UV),A('(#$isa b #$Individual)',UV),
     *[x for p in ('u','u2') for x in (A('(#$isa %s #$UnaryPredicate)'%p,UV),A('(#$arg1Isa %s #$Thing)'%p,UV))],
     *[x for k,decl in kinds for x in (A('(#$isa f%s #$UnaryFunction)'%k,UV),A('(#$isa f%s #$ReifiableFunction)'%k,UV),A('(#$resultIsa f%s col)'%k,UV),A(decl%('f'+k),UV))],
     A('(#$implies (#$termOfUnit ?N ?FORMULA) (u2 ?N))',UV,FW))
for k,_ in kinds: step(k,*[A('(u (f%s %s))'%(k,v)) for v in vals[k]],QA('(#$isa (f%s ?X) col)'%k,BK),QA('(u2 (f%s ?X))'%k,BK),*[Q('(#$isa (f%s %s) col)'%(k,v),BK) for v in vals[k]],*[QA('(#$isa (f%s %s) ?C)'%(k,v),UV) for v in vals[k][:1]])
step('kill',*['(cyc-kill *%s*)'%v_ for v_,_ in terms])
creates=['(csetq *%s* (cyc-create-new-ephemeral "%s"))'%t for t in terms]
body=creates+steps
open(T+name+'-steps.txt','w').write('\n'.join(body)+'\n')
hdr=['(in-package :clyc)',';; The same steps as %s-server.subl, both made from %s-steps.txt. Compare the (:TAG ...) lines.'%(name,name),
'(setf *inference-debug?* nil *print-circle* nil *print-pretty* nil)',
"(defmacro pr (form) `(handler-case (print ,form) (error (e) (print (list :error ',(second form) (remove #\\Newline (princ-to-string e)))))))",
' '.join('(defvar *%s* nil)'%v for v,_ in terms)+' (defun clyc-tstr (x) (format nil "~S" (if (nart-p x) (nart-el-formula x) x))) (defun names (l) (sort (mapcar (function clyc-tstr) l) (function string<)))']
open(T+name+'-clyc.lisp','w').write('\n'.join(hdr+body)+'\n')
open(T+name+'-server.subl','w').write('(define clyc-tstr (x) (ret (format nil "~S" x)))\n(define names (l) (ret (sort (mapcar (function clyc-tstr) l) (function string<))))\n'+'\n'.join(l.replace('(pr ','(print ',1) if l.startswith('(pr ') else l for l in body)+'\n(halt-cyc-image)\n')

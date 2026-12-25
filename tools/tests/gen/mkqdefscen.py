import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='qdefscen'
terms=[(n,'ClycQd'+n.capitalize()) for n in 'm qk qs qn a b'.split()]+[(n,'clycQd'+n[0].upper()+n[1:]) for n in 'tag note mark'.split()]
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
    if x.startswith('`'): return '(quote %s)'%x[1:]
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



setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV)]+[A('(#$isa %s #$Collection)'%c,UV) for c in 'qk qs qn'.split()]+[A('(#$isa a #$Individual)',UV),A('(#$isa b #$Individual)',UV)]
for p_,c_ in (('tag','qk'),('note','qs'),('mark','qn')): setup+=[A('(#$isa %s #$BinaryPredicate)'%p_,UV),A('(#$arg1Isa %s #$Thing)'%p_,UV),A('(#$arg2QuotedIsa %s %s)'%(p_,c_),UV)]
step('setup',*setup)
def askl(tag,qs,ds=(0,),mt='m'):
    for d in ds:
        fs=[R(q,t,d,mt) for q,t in qs]
        for k in range(0,len(fs),8): step('%s%d%d'%(tag,d,k//8),*fs[k:k+8])
OBJ=[':foo','"s"','5','a']
QQ=[('(#$quotedIsa %s %s)'%(o,c),':y') for c in ('qk','qs','qn') for o in OBJ]+[('(#$not (#$quotedIsa %s %s))'%(o,c),':y') for c in ('qk','qs','qn') for o in OBJ]
QQ+=[('(#$isa :foo qk)',':y'),('(#$quotedIsa :foo ?C)','?C')]+[('(#$admittedSentence (%s a %s))'%(p_,o),':y') for p_ in ('tag','note','mark') for o in OBJ]+[('(#$admittedArgument %s 2 %s)'%(o,p_),':y') for p_ in ('tag','note','mark') for o in (':foo','5')]
askl('a',QQ)
step('defns',A('(#$quotedDefnIff qk (#$SubLQuoteFn `keywordp))',UV),A('(#$quotedDefnSufficient qs (#$SubLQuoteFn `cyc-system-string-p))',UV),A('(#$quotedDefnNecessary qn (#$SubLQuoteFn `cyc-system-integer))',UV))
askl('b',QQ)
step('assert',*([A('(%s a %s)'%(p_,o)) for p_ in ('tag','note','mark') for o in OBJ]+[A('(#$quotedIsa 7 qn)'),A('(#$quotedIsa "z" qn)'),A('(#$quotedIsa b qk)'),A('(#$quotedIsa b qs)'),A('(#$quotedIsa 9 qs)')]))
askl('c',[('(tag ?X ?Y)','(?X ?Y)'),('(note ?X ?Y)','(?X ?Y)'),('(mark ?X ?Y)','(?X ?Y)'),('(#$quotedIsa ?X qn)','?X'),('(#$quotedIsa ?X qs)','?X'),('(#$quotedIsa ?X qk)','?X'),('(#$quotedIsa b ?C)','?C')])
step('undef',U('(#$quotedDefnIff qk (#$SubLQuoteFn `keywordp))',UV))
askl('d',QQ[:8])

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

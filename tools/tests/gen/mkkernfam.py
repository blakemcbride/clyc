import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='kernfam'
terms=[('c1', 'ClycKeKind'), ('i1', 'ClycKeItemA'), ('i2', 'ClycKeItemB'), ('i3', 'ClycKeItemC'), ('i4', 'ClycKeItemD'), ('i5', 'ClycKeItemE'), ('m', 'ClycKeMt'), ('pa', 'clycKeA'), ('pb', 'clycKeB')]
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


setup=[A('(#$isa c1 #$Collection)',UV),A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV)]
for b_ in 'pa pb'.split():
    setup+= [A('(#$isa %s #$BinaryPredicate)'%b_,UV),A('(#$arg1Isa %s #$Thing)'%b_,UV),A('(#$arg2Isa %s #$Thing)'%b_,UV)]
setup+=[A('(#$isa i%d #$Individual)'%k,UV) for k in (1,2,3,4,5)]
setup+=[A('(#$isa i1 c1)'),A('(pa i1 i2)'),A('(pa i5 i3)'),A('(pa i2 i3)')]
step('setup',*setup)
S2=lambda s:S(s)
step('arg','(cyc-add-argument %s (list %s) *m*)'%(S('(pb i2 i3)'),S('(pa i2 i3)')),Q('(pb i2 i3)'),Q('(#$assertedSentence (pb i2 i3))'),U('(pa i2 i3)'),Q('(pb i2 i3)'),A('(pa i2 i3)'),Q('(pb i2 i3)'),'(cyc-add-argument %s (list %s) *m*)'%(S('(pb i2 i3)'),S('(pa i2 i3)')),'(cyc-remove-argument %s (list %s) *m*)'%(S('(pb i2 i3)'),S('(pa i2 i3)')),Q('(pb i2 i3)'),A('(pb i3 i3)'),'(cyc-add-argument %s (list %s) *m*)'%(S('(pb i3 i3)'),S('(pa i2 i3)')),U('(pb i3 i3)'),Q('(pb i3 i3)'),'(cyc-remove-all-arguments %s *m*)'%S('(pb i3 i3)'),Q('(pb i3 i3)'),'(cyc-add-argument %s (list %s) *m*)'%(S('(pb i4 i4)'),S('(pa i4 i4)')),Q('(pb i4 i4)'))
step('merge','(constant-name (cyc-merge *i1* *i5*))',Q('(pa i5 ?X)'),Q('(#$isa i5 c1)'),'(find-constant "ClycKeItemA")',Q('(pa ?X ?Y)'))
step('recreate',Q('(pa ?X i3)'),'(constant-name (cyc-recreate *i3*))',Q('(pa ?X i3)'),Q('(#$isa i3 ?C)'),'(eq (find-constant "ClycKeItemC") *i3*)')
step('tms','(cyc-tms-reconsider-sentence %s *m*)'%S('(pa i5 i2)'),Q('(pa i5 ?X)'))
step('kill',*['(cyc-kill *%s*)'%v_ for v_,_ in terms if v_ not in ('i1',)])
creates=['(csetq *%s* (cyc-create-new-ephemeral "%s"))'%t for t in terms]
body=creates+steps
open(T+name+'-steps.txt','w').write('\n'.join(body)+'\n')
hdr=['(in-package :clyc)',';; The same steps as %s-server.subl, both made from %s-steps.txt. Compare the (:TAG ...) lines.'%(name,name),
'(setf *inference-debug?* nil *print-circle* nil *print-pretty* nil)',
"(defmacro pr (form) `(handler-case (print ,form) (error (e) (print (list :error ',(second form) (remove #\\Newline (princ-to-string e)))))))",
' '.join('(defvar *%s* nil)'%v for v,_ in terms)]
open(T+name+'-clyc.lisp','w').write('\n'.join(hdr+body)+'\n')
open(T+name+'-server.subl','w').write('\n'.join(l.replace('(pr ','(print ',1) if l.startswith('(pr ') else l for l in body)+'\n(halt-cyc-image)\n')

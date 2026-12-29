import re,sys
# rwmods: the six rewrite modules (LarKC has their registrations, not their
# expand functions): #$subEventTypes and (#$relationAllExists #$subEvents ..),
# #$subSituationTypes and (#$relationAllExists #$subSituations ..),
# #$groupTypeMemberType and (#$relationAllInstance #$groupMemberType ..),
# each asked from a fact of the other form.
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='rwmods'
terms=[('m','ClycRwMt')]+[('e%d'%i,'ClycRwE%d'%i) for i in range(1,7)]+[('s%d'%i,'ClycRwS%d'%i) for i in range(1,5)]+[('g1','ClycRwG1'),('g2','ClycRwG2'),('t1','ClycRwT1'),('t2','ClycRwT2')]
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
D1='(:max-transformation-depth 1 :max-time 20)'
def C3(s): return ' '.join([Q(s),Q(s,'m',D1),Q(s,'m','(:max-transformation-depth 1 :max-time 20 :allow-hl-predicate-transformation? t)')])
step('setup',A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),*[A('(#$isa e%d #$Collection)'%i,UV) for i in range(1,7)],*[A('(#$genls e%d #$Event)'%i,UV) for i in range(1,7)],
     *[A('(#$isa s%d #$Collection)'%i,UV) for i in range(1,5)],*[A('(#$genls s%d #$Situation)'%i,UV) for i in range(1,5)],
     A('(#$isa g1 #$Collection)',UV),A('(#$genls g1 #$Group)',UV),A('(#$isa g2 #$Collection)',UV),A('(#$genls g2 #$Group)',UV),A('(#$isa t1 #$Collection)',UV),A('(#$isa t2 #$Collection)',UV))
step('facts',A('(#$subEventTypes e1 e2)'),A('(#$relationAllExists #$subEvents e3 e4)'),A('(#$subSituationTypes s1 s2)'),A('(#$relationAllExists #$subSituations s3 s4)'),
     A('(#$groupTypeMemberType g1 t1)'),A('(#$relationAllInstance #$groupMemberType g2 t2)'),A('(#$genls e5 e1)',UV))
step('events',C3('(#$relationAllExists #$subEvents e1 e2)'),C3('(#$subEventTypes e3 e4)'),C3('(#$subEventTypes e1 e2)'),C3('(#$relationAllExists #$subEvents e3 e4)'),C3('(#$subEventTypes e2 e1)'),C3('(#$relationAllExists #$subEvents e5 e2)'),C3('(#$subEventTypes e5 e2)'))
step('events-open',QA('(#$relationAllExists #$subEvents e1 ?X)'),QA('(#$subEventTypes e3 ?X)'),QA('(#$relationAllExists #$subEvents ?X e2)'),QA('(#$subEventTypes ?X e4)'),QA('(#$relationAllExists ?P e1 e2)'),QA('(#$relationAllExists #$subEvents e1 ?X)','m',D1),QA('(#$subEventTypes e3 ?X)','m',D1))
step('situations',C3('(#$relationAllExists #$subSituations s1 s2)'),C3('(#$subSituationTypes s3 s4)'),C3('(#$subSituationTypes e1 e2)'),C3('(#$relationAllExists #$subSituations e1 e2)'),C3('(#$relationAllExists #$subSituations e3 e4)'),C3('(#$subSituationTypes e3 e4)'))
step('groups',C3('(#$relationAllInstance #$groupMemberType g1 t1)'),C3('(#$groupTypeMemberType g2 t2)'),C3('(#$groupTypeMemberType g1 t2)'),QA('(#$groupTypeMemberType g2 ?X)'),QA('(#$relationAllInstance #$groupMemberType g1 ?X)'))
RW='(:rewrite-allowed? t :max-time 20)'
RW1='(:rewrite-allowed? t :max-transformation-depth 1 :max-time 20)'
step('rewrite-allowed',*[Q(x,'m',pp) for x in ['(#$relationAllExists #$subEvents e1 e2)','(#$subEventTypes e3 e4)','(#$relationAllExists #$subSituations s1 s2)','(#$subSituationTypes s3 s4)','(#$relationAllInstance #$groupMemberType g1 t1)','(#$groupTypeMemberType g2 t2)','(#$groupTypeMemberType g1 t1)','(#$subEventTypes e2 e1)'] for pp in (RW,RW1)],
     QA('(#$relationAllExists #$subEvents e1 ?X)','m',RW),QA('(#$subEventTypes e3 ?X)','m',RW),QA('(#$groupTypeMemberType g2 ?X)','m',RW))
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

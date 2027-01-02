import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='bkscen'
terms=[('m','ClycBkMt'),('thing','ClycBkThing'),('p','clycBkP'),('q','clycBkQ'),('r','clycBkR'),('s','clycBkS'),('ta','ClycBkA'),('tb','ClycBkB'),('tc','ClycBkC'),('td','ClycBkD'),('te','ClycBkE')]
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




def G(f): return '(clet ((msg nil) (v nil)) (catch-error-message (msg) (clet ((*the-cyclist* #$CycAdministrator)) (csetq v %s))) (fif msg (list :err (subseq msg 0 (min 50 (length msg)))) v))'%f
def step(tag,*forms): steps.append('(pr (list :%s %s))'%(tag,' '.join(G(f) for f in forms)))
def FA(s,mt='m'): return '(find-assertion-cycl %s %s)'%(S(s),emit(mt))
def info(s,mt='m'):
    return '(clet ((as %s)) (fif as (list (assertion-direction as) (assertion-strength as) (assertion-truth as) (assertion-variable-names as) (asserted-by as) (integerp (asserted-when as)) (asserted-why as) (integerp (asserted-second as))) :none))'%FA(s,mt)
RULE='(#$implies (p ?X) (q ?X))'
RULE2='(#$implies (#$and (r ?X ?Y) (p ?Y)) (s ?X))'
def cnt(): return '(list '+' '.join(Q('(%s ?X)'%x) for x in 'p q s'.split())+' '+Q('(r ?X ?Y)')+')'
def names(r): return '(assertion-variable-names %s)'%FA(r)
def RV(sent,pairs,mt=' *m*'): return '(cyc-rename-variables %s (quote %s)%s)'%(S(sent),pairs,mt)
step('setup',A('(#$isa m #$Microtheory)',UV),A('(#$isa thing #$Collection)',UV),*[A('(#$isa %s #$UnaryPredicate)'%x,UV) for x in 'p q s'.split()],A('(#$isa r #$BinaryPredicate)',UV),*[A('(#$isa %s thing)'%x,UV) for x in 'ta tb tc td te'.split()])
step('facts',A('(p ta)'),A('(p tb)'),A('(r tc ta)'),A(RULE,'m',FW),A(RULE2,'m',FW),cnt())
step('info-fact',info('(p ta)'))
step('info-rule',info(RULE))
step('info-deduced',info('(q ta)'))
step('info-none',info('(q te)'))
step('dir-backward','(kb-set-assertion-direction %s :backward)'%FA(RULE),info(RULE),A('(p tc)'),cnt())
step('dir-forward','(kb-set-assertion-direction %s :forward)'%FA(RULE),info(RULE),cnt(),A('(p td)'),cnt())
step('dir-code','(kb-set-assertion-direction %s :code)'%FA('(p ta)'),info('(p ta)'),'(kb-set-assertion-direction %s :forward)'%FA('(p ta)'),info('(p ta)'))
step('strength-mono','(kb-set-assertion-strength %s :monotonic)'%FA('(p ta)'),info('(p ta)'),cnt())
step('strength-default','(kb-set-assertion-strength %s :default)'%FA('(p ta)'),info('(p ta)'))
step('truth-false','(kb-set-assertion-truth %s :false)'%FA('(p tb)'),info('(p tb)'),cnt(),Q('(#$not (p ?X))'))
step('truth-true','(kb-set-assertion-truth %s :true)'%FA('(p tb)'),info('(p tb)'),cnt(),Q('(#$not (p ?X))'))
step('varnames','(kb-set-assertion-variable-names %s (quote ("?THING")))'%FA(RULE),names(RULE),'(assertion-el-formula %s)'%FA(RULE))
step('kb-rename','(constant-p (kb-rename-constant *te* "ClycBkRenamed"))','(constant-name *te*)','(constant-p (find-constant "ClycBkE"))','(eq *te* (find-constant "ClycBkRenamed"))')
step('reassert','(fi-reassert-int %s *m* :default :forward)'%S('(p ta)'),info('(p ta)'),cnt())
step('reassert-mono','(fi-reassert-int %s *m* :monotonic :backward)'%S('(p ta)'),info('(p ta)'),cnt())
step('reassert-absent','(fi-reassert-int %s *m* :default :forward)'%S('(p te)'),info('(p te)'),cnt())
step('reassert-rule','(fi-reassert-int %s *m* :default :backward)'%S(RULE),info(RULE),cnt())
step('reassert-rule2','(fi-reassert-int %s *m* :default :forward)'%S(RULE),info(RULE),cnt())
step('end',U(RULE),U(RULE2),cnt(),U('(p ta)'),U('(p tb)'),U('(p tc)'),cnt())
step('kill',*['(fif (valid-constant? *%s*) (cyc-kill *%s*) :gone)'%(v_,v_) for v_,_ in terms])
creates=['(csetq *%s* (cyc-create-new-ephemeral "%s"))'%t for t in terms]
body=creates+steps
open(T+name+'-steps.txt','w').write('\n'.join(body)+'\n')
hdr=['(in-package :clyc)',';; The same steps as %s-server.subl, both made from %s-steps.txt. Compare the (:TAG ...) lines.'%(name,name),
'(setf *inference-debug?* nil *print-circle* nil *print-pretty* nil *read-default-float-format* (quote double-float))',
"(defmacro pr (form) `(handler-case (print ,form) (error (e) (print (list :error ',(second form) (remove #\\Newline (princ-to-string e)))))))",
' '.join('(defvar *%s* nil)'%v for v,_ in terms)]
open(T+name+'-clyc.lisp','w').write('\n'.join(hdr+body)+'\n')
open(T+name+'-server.subl','w').write('\n'.join(l.replace('(pr ','(print ',1) if l.startswith('(pr ') else l for l in body)+'\n(halt-cyc-image)\n')

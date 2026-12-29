import re,sys
# projscen: a project plan. A transitive predicate under negation by failure,
# numeric tests, #$different in a rule, a rule that says something exists
# (asked backward), a rule over three joined literals, a negative conclusion,
# a list in a rule, a sum, a spec microtheory with its own facts; open and
# closed, depths 0 to 3, then after changes.
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='projscen'
terms=[('m','ClycPjMt'),('mq','ClycPjQuarterMt'),('tk','ClycPjTask'),('pn','ClycPjPerson'),('en','ClycPjEngineer'),
       ('dep','clycPjDependsOn'),('asg','clycPjAssigned'),('eff','clycPjEffort'),('done','clycPjDone'),('blk','clycPjBlocked'),('busy','clycPjBusy'),
       ('tm','clycPjTeammates'),('own','clycPjOwner'),('wt','clycPjWaitsOn'),('pl','clycPjPlanned'),('pri','clycPjPriority'),('tot','clycPjTotalEffort'),
       ('ann','ClycPjAnn'),('bob','ClycPjBob'),('cy','ClycPjCy'),('t1','ClycPjTaskOne'),('t2','ClycPjTaskTwo'),('t3','ClycPjTaskThree'),('t4','ClycPjTaskFour')]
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
def P(d): return '(:max-transformation-depth %d :max-time 30)'%d
def QD(s,*ds): return ' '.join(QA(s,'m',P(d)) if d else QA(s) for d in ds)
def CD(s,*ds): return ' '.join(Q(s,'m',P(d)) if d else Q(s) for d in ds)
bins='dep asg eff tm own wt'.split(); uns='done blk busy pl pri'.split()
step('setup',A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa mq #$Microtheory)',UV),A('(#$genlMt mq m)',UV),
     *[A('(#$isa %s #$Collection)'%x,UV) for x in 'tk pn en'.split()],A('(#$genls en pn)',UV),
     *[A('(#$isa %s #$BinaryPredicate)'%x,UV) for x in bins],*[A('(#$arg%dIsa %s #$Thing)'%(n,x),UV) for x in bins for n in (1,2)],
     *[A('(#$isa %s #$UnaryPredicate)'%x,UV) for x in uns],*[A('(#$arg1Isa %s #$Thing)'%x,UV) for x in uns],
     A('(#$isa tot #$TernaryPredicate)',UV),*[A('(#$arg%dIsa tot #$Thing)'%n,UV) for n in (1,2,3)],A('(#$isa dep #$TransitiveBinaryPredicate)',UV))
step('facts',*[A('(#$isa %s #$Individual)'%x,UV) for x in 'ann bob cy t1 t2 t3 t4'.split()],*[A('(#$isa %s tk)'%x) for x in 't1 t2 t3 t4'.split()],
     A('(#$isa ann en)'),A('(#$isa bob en)'),A('(#$isa cy pn)'),A('(dep t2 t1)'),A('(dep t3 t2)'),A('(dep t4 t1)'),
     A('(asg ann t1)'),A('(asg bob t2)'),A('(asg ann t2)'),A('(asg cy t3)'),A('(eff t1 3)'),A('(eff t2 8)'),A('(eff t3 13)'),A('(done t1)'),A('(pl t2)','mq'),A('(pl t1)','mq'))
step('rules',A('(#$implies (#$and (dep ?T ?U) (#$unknownSentence (done ?U))) (blk ?T))'),
     A('(#$implies (#$and (asg ?P ?T) (eff ?T ?N) (#$greaterThan ?N 5)) (busy ?P))'),
     A('(#$implies (#$and (asg ?P ?T) (asg ?Q ?T) (#$different ?P ?Q)) (tm ?P ?Q))'),
     A('(#$implies (#$isa ?T tk) (#$thereExists ?P (own ?T ?P)))'),
     A('(#$implies (#$and (asg ?P ?T) (dep ?T ?U) (asg ?Q ?U)) (wt ?P ?Q))'),
     A('(#$implies (done ?T) (#$not (pl ?T)))'),
     A('(#$implies (#$memberOfList ?T (#$TheList t3 t4)) (pri ?T))'),
     A('(#$implies (#$and (eff ?A ?X) (eff ?B ?Y) (#$different ?A ?B) (#$evaluate ?S (#$PlusFn ?X ?Y))) (tot ?A ?B ?S))'))
step('blocked',QD('(dep t3 ?U)',0),QD('(blk ?T)',1,2),CD('(blk t2)',1),CD('(blk t3)',1),CD('(blk t4)',1),CD('(#$not (blk t2))',1))
step('busy',QD('(busy ?P)',1),CD('(busy ann)',1),CD('(busy cy)',1),QD('(#$and (busy ?P) (#$isa ?P en))',1))
step('teammates',QD('(tm ?P ?Q)',1),CD('(tm ann bob)',1),CD('(tm ann ann)',1),CD('(tm ann cy)',1))
step('owner',CD('(#$thereExists ?P (own t1 ?P))',0,1),CD('(own t1 ?P)',1),CD('(own ?T ?P)',1),CD('(#$thereExists ?P (own ann ?P))',1))
step('waits',QD('(wt ?P ?Q)',1,2),CD('(wt cy ann)',1),CD('(wt cy bob)',1),CD('(wt ann cy)',1))
step('planned','(names (new-cyc-query %s %s))'%(S('(pl ?T)'),emit('mq')),'(length (new-cyc-query %s %s (quote (:max-transformation-depth 1))))'%(S('(#$not (pl t1))'),emit('mq')),'(length (new-cyc-query %s %s (quote (:max-transformation-depth 1))))'%(S('(#$not (pl t2))'),emit('mq')),CD('(#$not (pl t1))',1),CD('(#$not (pl ?T))',1))
step('priority',QD('(pri ?T)',1),CD('(pri t3)',1),CD('(pri t1)',1),QD('(#$and (pri ?T) (blk ?T))',1))
step('total',QD('(tot t1 ?B ?S)',1),CD('(tot t1 t2 11)',1),CD('(tot t1 t2 12)',1),CD('(tot t1 t1 ?S)',1),QD('(#$and (tot t1 ?B ?S) (#$greaterThan ?S 12))',1))
step('change',A('(done t2)'),QD('(blk ?T)',1),U('(done t1)'),QD('(blk ?T)',1),A('(asg cy t1)'),QD('(tm ?P ?Q)',1),QD('(wt ?P ?Q)',1),U('(eff t2 8)'),A('(eff t2 2)'),QD('(busy ?P)',1),QD('(tot t1 ?B ?S)',1))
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

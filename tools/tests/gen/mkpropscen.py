import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='propscen'
terms=[(n,'ClycPr'+n.capitalize()) for n in 'm node n1 n2 n3 n4 n5 n6 n7'.split()]+[(n,'clycPr'+n[0].upper()+n[1:]) for n in 'edge path twohop val peer linked big leaf hub odd'.split()]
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
def QH(q,p,mt='m'): return '(qh (multiple-value-list (new-cyc-query %s %s (quote %s))))'%(S(q),emit(mt),p)
setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV)]
setup+=[A('(#$isa node #$Collection)',UV),A('(#$genls node #$Individual)',UV)]
def bp(p,a,b): return [A('(#$isa %s #$BinaryPredicate)'%p,UV),A('(#$arg1Isa %s %s)'%(p,a),UV),A('(#$arg2Isa %s %s)'%(p,b),UV)]
setup+=bp('edge','node','node')+bp('path','node','node')+bp('twohop','node','node')+bp('val','node','#$Integer')+bp('peer','node','node')+bp('linked','node','node')
for u_ in 'big leaf hub odd'.split(): setup+=[A('(#$isa %s #$UnaryPredicate)'%u_,UV),A('(#$arg1Isa %s node)'%u_,UV)]
setup+=[A('(#$genlPreds edge linked)',UV)]
step('setup',*setup)
E=[(1,2),(2,3),(3,4),(4,5),(1,3),(2,5),(6,1),(5,6)]
facts=[A('(#$isa n%d node)'%k) for k in range(1,8)]+[A('(edge n%d n%d)'%e) for e in E]+[A('(val n%d %d)'%(k,k*10)) for k in range(1,8)]+[A('(#$not (edge n7 n1))')]
step('facts',*facts)
RS=['(#$implies (edge ?X ?Y) (path ?X ?Y))','(#$implies (#$and (edge ?X ?Y) (path ?Y ?Z)) (path ?X ?Z))','(#$implies (#$and (edge ?X ?Y) (edge ?Y ?Z)) (twohop ?X ?Z))',
'(#$implies (#$and (val ?X ?V) (#$greaterThan ?V 35)) (big ?X))','(#$implies (#$and (#$isa ?X node) (#$unknownSentence (#$thereExists ?Y (edge ?X ?Y)))) (leaf ?X))',
'(#$implies (#$and (edge ?X ?A) (edge ?X ?B) (#$different ?A ?B)) (hub ?X))','(#$implies (#$and (edge ?X ?Z) (edge ?Y ?Z) (#$different ?X ?Y)) (peer ?X ?Y))','(#$implies (#$and (val ?X ?V) (#$evaluate 1 (#$ModuloFn (#$QuotientFn ?V 10) 2))) (odd ?X))']
step('rules',*[A(r) for r in RS])
QS=['(path n1 ?X)','(path ?X n5)','(path n1 n5)','(twohop ?X ?Y)','(big ?X)','(leaf ?X)','(hub ?X)','(peer ?X ?Y)','(#$and (hub ?X) (big ?X))','(#$and (path n1 ?X) (big ?X))','(linked n1 ?X)','(#$not (edge n7 ?X))']
PS=['(:max-transformation-depth 1)','(:max-transformation-depth 2)','(:max-transformation-depth 1 :max-number 2)','(:max-transformation-depth 2 :max-number 1)','(:max-transformation-depth 1 :max-proof-depth 1)','(:max-transformation-depth 2 :max-proof-depth 2)','(:max-transformation-depth 2 :max-proof-depth 3)',
'(:max-transformation-depth 1 :transformation-allowed? nil)','(:max-transformation-depth 2 :result-uniqueness :bindings)','(:max-transformation-depth 1 :productivity-limit 1)','(:max-transformation-depth 1 :productivity-limit 100000)',
'(:max-transformation-depth 1 :negation-by-failure? t)','(:max-transformation-depth 1 :allow-indeterminate-results? nil)','(:max-transformation-depth 1 :new-terms-allowed? nil)','(:max-transformation-depth 2 :max-time 30)','(:max-transformation-depth 1 :inference-mode :minimal)','(:max-transformation-depth 1 :inference-mode :shallow)',
'(:max-transformation-depth 1 :allow-evaluatable-predicate-transformation? nil)','(:max-transformation-depth 1 :removal-backtracking-productivity-limit 1)','(:max-transformation-depth 1 :answer-language :hl)','(:max-transformation-depth 2 :max-problem-count 100000)',
'(:max-transformation-depth 1 :continuable? t)','(:max-transformation-depth 1 :browsable? nil)','(:max-transformation-depth 1 :disjunction-free-el-vars-policy :compute-intersection)','(:max-transformation-depth 2 :transitive-closure-mode :all)','(:max-transformation-depth 2 :transitive-closure-mode :none)','(:max-transformation-depth 1 :equality-reasoning-method :czer-equal)','(:max-transformation-depth 1 :min-rule-utility -100)']
k=0
for p in PS:
    step('p%d'%k,*[QH(q,p) for q in QS]); k+=1
step('neg',*[QH(q,p) for q in ['(#$not (edge n7 n1))','(#$not (edge n7 n2))','(#$not (path n7 n1))','(#$not (big n1))','(#$not (leaf n1))'] for p in ['(:max-transformation-depth 1)','(:max-transformation-depth 1 :negation-by-failure? t)','(:max-transformation-depth 0 :negation-by-failure? t)']])
step('ret',*['(length (new-cyc-query %s *m* (quote %s)))'%(S(q),p) for q in ['(path n1 ?X)','(path n1 n5)','(twohop ?X ?Y)'] for p in ['(:max-transformation-depth 2 :return :supports)','(:max-transformation-depth 2 :return :bindings-and-supports)','(:max-transformation-depth 2 :return (:template ?X))','(:max-transformation-depth 2 :return :bindings :max-number 3)']])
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

# the helper QH uses: SubL has no multiple-value-bind, so it is defined on each side
p=T+name+'-clyc.lisp'; t=open(p).read().split('\n'); t.insert(4,'(defun qh (r) (list (length (first r)) (second r)))'); open(p,'w').write('\n'.join(t))
p=T+name+'-server.subl'; t=open(p).read(); open(p,'w').write('(define qh (r) (ret (list (length (first r)) (second r))))\n'+t)

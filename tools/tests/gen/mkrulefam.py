import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='rulefam'
terms=[('c1','ClycRuKind'),('c2','ClycRuSubKind'),('c3','ClycRuOtherKind'),('i1','ClycRuItemA'),('i2','ClycRuItemB'),('i3','ClycRuItemC'),('i4','ClycRuItemD'),
('m','ClycRuMt'),('par','clycRuParent'),('anc','clycRuAncestor'),('sib','clycRuSibling'),('age','clycRuAge'),('old','clycRuOlder'),('lik','clycRuLikes'),('lon','clycRuLonely'),('big','clycRuBig'),('kin','clycRuKin'),('f','ClycRuHomeFn'),('liv','clycRuLivesIn')]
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
def D(n): return '(:max-transformation-depth %d)'%n
setup=[A('(#$isa %s #$Collection)'%c,UV) for c in 'c1 c2 c3'.split()]+[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$genls c2 c1)',UV)]
for b_ in 'par anc sib age old lik kin liv'.split():
    setup+= [A('(#$isa %s #$BinaryPredicate)'%b_,UV),A('(#$arg1Isa %s #$Thing)'%b_,UV),A('(#$arg2Isa %s #$Thing)'%b_,UV)]
for b_ in 'lon big'.split():
    setup+= [A('(#$isa %s #$UnaryPredicate)'%b_,UV),A('(#$arg1Isa %s #$Thing)'%b_,UV)]
setup+=[A('(#$isa f #$UnaryFunction)',UV),A('(#$isa f #$ReifiableFunction)',UV),A('(#$arg1Isa f #$Thing)',UV),A('(#$resultIsa f c3)',UV)]
setup+=[A('(#$isa i1 c1)'),A('(#$isa i2 c2)'),A('(#$isa i3 c2)'),A('(#$isa i4 c3)'),A('(par i1 i2)'),A('(par i2 i3)'),A('(par i3 i4)'),A('(age i1 70)'),A('(age i2 40)'),A('(age i3 12)'),A('(lik i1 i2)'),A('(lik i2 i2)')]
step('setup',*setup)
step('recur',A('(#$implies (par ?X ?Y) (anc ?X ?Y))'),A('(#$implies (#$and (par ?X ?Y) (anc ?Y ?Z)) (anc ?X ?Z))'),Q('(anc i1 ?X)','m',D(0)),Q('(anc i1 ?X)','m',D(1)),Q('(anc i1 ?X)','m',D(2)),Q('(anc i1 ?X)','m',D(3)),Q('(anc i1 ?X)','m',D(5)),Q('(anc ?X i4)','m',D(3)),Q('(anc ?X ?Y)','m',D(3)),Q('(anc i1 i4)','m',D(3)),Q('(anc i1 i4)','m',D(2)),Q('(anc i4 i1)','m',D(3)),Q('(#$and (anc i1 ?X) (#$isa ?X c2))','m',D(3)),Q('(anc i1 ?X)','m','(:max-transformation-depth 3 :max-number 2)'))
step('arith',A('(#$implies (#$and (age ?X ?A) (age ?Y ?B) (#$greaterThan ?A ?B)) (old ?X ?Y))'),Q('(old ?X ?Y)','m',D(1)),Q('(old i1 ?Y)','m',D(1)),Q('(old ?X i1)','m',D(1)),Q('(old i2 i3)','m',D(1)),Q('(old i3 i2)','m',D(1)),Q('(#$not (old i3 i2))','m',D(1)),
  A('(#$implies (#$and (age ?X ?A) (#$greaterThan ?A 30)) (big ?X))'),Q('(big ?X)','m',D(1)),Q('(big i3)','m',D(1)),Q('(#$and (big ?X) (par ?X ?Y) (big ?Y))','m',D(1)),
  A('(#$implies (#$and (age ?X ?A) (#$evaluate ?B (#$PlusFn ?A 1))) (kin ?X ?B))'),Q('(kin i1 ?N)','m',D(1)),Q('(kin ?X 41)','m',D(1)),Q('(kin ?X ?N)','m',D(1)))
step('neg',A('(#$implies (#$and (#$isa ?X c1) (#$unknownSentence (#$thereExists ?Y (lik ?Y ?X)))) (lon ?X))'),Q('(lon ?X)','m',D(1)),Q('(lon i1)','m',D(1)),Q('(lon i2)','m',D(1)),Q('(lon i4)','m',D(1)),
  A('(#$implies (#$and (par ?X ?Y) (par ?X ?Z) (#$different ?Y ?Z)) (sib ?Y ?Z))'),A('(par i1 i4)'),Q('(sib ?X ?Y)','m',D(1)),Q('(sib i2 i2)','m',D(1)),Q('(sib i2 ?X)','m',D(1)),
  A('(#$implies (lon ?X) (#$not (lik i4 ?X)))'),Q('(#$not (lik i4 ?X))','m',D(2)),Q('(#$not (lik i4 i1))','m',D(2)),Q('(#$not (lik i4 i2))','m',D(2)),Q('(#$not (lik i4 i1))','m',D(1)))
step('fn',A('(#$implies (#$isa ?X c2) (liv ?X (f ?X)))'),Q('(liv i2 ?H)','m',D(1)),Q('(liv ?X ?H)','m',D(1)),Q('(liv i1 ?H)','m',D(1)),Q('(#$and (liv ?X ?H) (#$isa ?H c3))','m',D(1)),Q('(liv ?X (f i3))','m',D(1)),Q('(#$thereExists ?H (liv i2 ?H))','m',D(1)),
  A('(#$implies (#$and (liv ?X ?H) (liv ?Y ?H) (#$different ?X ?Y)) (kin ?X ?Y))'),A('(liv i1 (f i2))'),Q('(kin i1 ?Y)','m',D(2)),Q('(kin ?X i1)','m',D(2)),Q('(kin i2 ?Y)','m',D(2)),Q('(kin i2 ?Y)','m',D(1)))
step('props',Q('(anc i1 ?X)','m','(:max-transformation-depth 3 :return :bindings-and-supports :max-number 1)').replace('(length ','(length (first (first ',1)+'))',
  Q('(anc i1 ?X)','m','(:max-transformation-depth 3 :allowed-rules nil)'),Q('(big ?X)','m','(:max-transformation-depth 1 :max-number 1)'),Q('(old ?X ?Y)','m','(:max-transformation-depth 1 :max-time 30)'),Q('(anc ?X ?Y)','m','(:max-transformation-depth 3 :max-proof-depth 2)'),Q('(anc ?X ?Y)','m','(:max-transformation-depth 3 :transitive-closure-mode :all)'),Q('(anc ?X ?Y)','m','(:max-transformation-depth 3 :answer-language :hl)'),Q('(anc ?X ?Y)','m','(:max-transformation-depth 3 :result-uniqueness :proof)'),Q('(anc i1 i4)','m','(:max-transformation-depth 3 :result-uniqueness :proof)'),Q('(anc ?X ?Y)','m','(:max-transformation-depth 3 :allow-hl-predicate-transformation? t)'),Q('(anc ?X ?Y)','m','(:max-transformation-depth nil)'),Q('(anc ?X ?Y)','m','(:max-transformation-depth 3 :inference-mode :minimal)'),Q('(anc ?X ?Y)','m','(:inference-mode :shallow)'),Q('(anc ?X ?Y)','m','(:inference-mode :extended)'))
step('retract',U('(par i2 i3)'),Q('(anc i1 ?X)','m',D(3)),Q('(sib ?X ?Y)','m',D(1)),U('(#$implies (par ?X ?Y) (anc ?X ?Y))'),Q('(anc i1 ?X)','m',D(3)),U('(age i1 70)'),Q('(old ?X ?Y)','m',D(1)),Q('(big ?X)','m',D(1)),'(cyc-kill *i2*)',Q('(old ?X ?Y)','m',D(1)),Q('(liv ?X ?H)','m',D(1)),Q('(lon ?X)','m',D(1)))
step('kill',*['(cyc-kill *%s*)'%v_ for v_,_ in terms if v_!='i2'])
creates=['(csetq *%s* (cyc-create-new-ephemeral "%s"))'%t for t in terms]
body=creates+steps
open(T+name+'-steps.txt','w').write('\n'.join(body)+'\n')
hdr=['(in-package :clyc)',';; The same steps as %s-server.subl, both made from %s-steps.txt. Compare the (:TAG ...) lines.'%(name,name),
'(setf *inference-debug?* nil *print-circle* nil *print-pretty* nil)',
"(defmacro pr (form) `(handler-case (print ,form) (error (e) (print (list :error ',(second form) (remove #\\Newline (princ-to-string e)))))))",
' '.join('(defvar *%s* nil)'%v for v,_ in terms)]
open(T+name+'-clyc.lisp','w').write('\n'.join(hdr+body)+'\n')
open(T+name+'-server.subl','w').write('\n'.join(l.replace('(pr ','(print ',1) if l.startswith('(pr ') else l for l in body)+'\n(halt-cyc-image)\n')

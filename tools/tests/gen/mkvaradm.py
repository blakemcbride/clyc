# Scenario varadm: #$admittedArgument, #$admittedSentence, asserts and rule
# conclusions on freshly made relations of variable arity. Writes
# varadm-steps.txt, varadm-clyc.lisp and varadm-server.subl.
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='varadm'
U='#$UniversalVocabularyMt'
terms=[('k1','ClycVaKindOne'),('k2','ClycVaKindTwo'),('k3','ClycVaKindThree'),('ks','ClycVaSubKindOne'),('a','ClycVaItemA'),('b','ClycVaItemB'),('n','ClycVaItemN'),('m','ClycVaMt'),
 ('pa','clycVaArgs'),('pb','clycVaRest'),('pc','clycVaPlaces'),('pd','clycVaGenl'),('pe','clycVaFixed'),('fa','ClycVaFn')]
steps=[]
def step(tag,*forms): steps.append('(pr (list :%s %s))'%(tag,' '.join(forms)))
def A(s,mt=U): return '(cyc-assert (list %s) %s)'%(s,mt)
def Q(s,props=''): return '(length (new-cyc-query (list %s) *m*%s))'%(s,props)
setup=[A('#$isa *m* #$Microtheory'),A('#$genlMt *m* #$BaseKB')]
for k in ('k1','k2','k3','ks'): setup.append(A('#$isa *%s* #$Collection'%k))
setup+=[A('#$genls *ks* *k1*'),A('#$disjointWith *k1* *k2*'),A('#$isa *a* *k1*'),A('#$isa *b* *k2*'),A('#$isa *n* #$Individual')]
for p in ('pa','pb','pc','pd'):
    setup+=[A('#$isa *%s* #$Predicate'%p),A('#$isa *%s* #$VariableArityRelation'%p),A('#$arityMin *%s* 1'%p)]
setup+=[A('#$argsIsa *pa* *k1*'),A('#$arg1Isa *pb* *k1*'),A('#$argAndRestIsa *pb* 2 *k2*'),A('#$arg1Isa *pc* *k1*'),A('#$arg2Isa *pc* *k2*'),A('#$arg1Genl *pd* *k1*'),A('#$arg2Isa *pd* *k1*'),
        A('#$isa *pe* #$BinaryPredicate'),A('#$arg1Isa *pe* *k1*'),A('#$arg2Isa *pe* *k2*'),
        A('#$isa *fa* #$Function-Denotational'),A('#$isa *fa* #$VariableArityRelation'),A('#$arityMin *fa* 1'),A('#$argsIsa *fa* *k1*'),A('#$resultIsa *fa* *k2*')]
step('setup',*setup)
tms=['*a*','*b*','*n*','*ks*','5','"s"']
for p in ('pa','pb','pc','pd','pe','fa'):
    for k in (1,2,3,7):
        step('adm-%s-%d'%(p,k),*[Q('#$admittedArgument %s %d *%s*'%(t,k,p)) for t in tms])
sents=['*pa* *a*','*pa* *a* *a*','*pa* *a* *b*','*pa* *n*','*pa* *a* *a* *a* *a* *a* *a* *a*','*pb* *a*','*pb* *a* *b*','*pb* *a* *b* *b*','*pb* *a* *b* *a*','*pb* *a* *n* *n*','*pb* *n* *b*',
       '*pc* *a*','*pc* *a* *b*','*pc* *a* *b* *n*','*pc* *n* *n*','*pc* *b* *a*','*pd* *ks* *a*','*pd* *a* *a*','*pd* *ks* *n*','*pe* *a* *b*','*pe* *n* *n*','*pe* *b* *a*']
step('sent',*[Q('#$admittedSentence (list %s)'%s) for s in sents])
step('assert',*['(cyc-assert (list %s) *m*)'%s for s in sents])
step('count',*[Q(s) for s in ["*pa* (quote ?X)","*pa* (quote ?X) (quote ?Y)","*pb* (quote ?X) (quote ?Y)","*pb* (quote ?X) (quote ?Y) (quote ?Z)","*pc* (quote ?X) (quote ?Y)","*pc* (quote ?X) (quote ?Y) (quote ?Z)","*pd* (quote ?X) (quote ?Y)","*pe* (quote ?X) (quote ?Y)"]])
d1=" (quote (:max-transformation-depth 1 :max-time 20))"
step('rule',*[Q(s,d1) for s in ['#$isa *n* *k1*','#$isa *n* *k2*','#$isa *b* *k1*','#$isa *a* *k2*','#$genls *k3* *k1*','#$isa *n* *k3*','#$isa (list *fa* *a*) *k2*','#$isa (list *fa* *a* *a*) *k2*','#$isa (list *fa* *n*) *k2*','#$isa (list *fa* *b*) *k2*']])
step('fn',*[Q(s) for s in ['#$isa (list *fa* *a*) *k2*','#$isa (list *fa* *a* *a*) (quote ?X)','#$admittedSentence (list #$isa (list *fa* *b*) *k2*)','#$admittedSentence (list #$isa (list *fa* *n*) *k2*)','#$admittedSentence (list *pe* *a* (list *fa* *a*))','#$admittedSentence (list *pe* *a* (list *fa* *b*))','#$admittedSentence (list *pe* (list *fa* *a*) *b*)','#$arity *pa* (quote ?N)','#$arityMin *pa* (quote ?N)','#$argIsa *pa* 1 (quote ?C)','#$argIsa *pb* 3 (quote ?C)','#$argIsa *pb* 2 (quote ?C)','#$arg2Isa *pb* (quote ?C)','#$arg3Isa *pb* (quote ?C)','#$arg1Isa *pa* (quote ?C)']])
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

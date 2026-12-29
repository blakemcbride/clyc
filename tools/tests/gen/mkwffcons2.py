import re,sys
# wffcons2: more of the KB's directives that no test used: the canonicalizer
# directives #$RelaxArgTypeConstraintsForVariables and
# #$DontReOrderCommutativeTerms, #$backchainEncouraged, #$backchainDiscouraged,
# #$completeExtentEnumerableViaBackchain, #$arg2GenlQuantity,
# #$interArg2ResultGenls, #$genlInverseWRTTypes, #$nearestArg1Genl and its kin,
# #$nearNarrowSpecs, #$thresholdSpecs.
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='wffcons2'
terms=[('m','ClycWdMt'),('c1','ClycWdColOne'),('c2','ClycWdColTwo'),('k1','ClycWdSubOne'),('k2','ClycWdSubTwo'),
       ('p1','clycWdPone'),('p2','clycWdPtwo'),('p3','clycWdPthree'),('p4','clycWdPfour'),('p5','clycWdPfive'),('p6','clycWdPsix'),('t','clycWdTrig'),('f1','ClycWdFn'),
       ('a','ClycWdA'),('b','ClycWdB'),('d','ClycWdD')]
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
def FG(s,mt='m'): return '(fif (find-gaf %s %s) T NIL)'%(S(s),emit(mt))
def QA(s,mt='m',props=''): return '(names (new-cyc-query %s %s%s))'%(S(s),emit(mt),' (quote %s)'%props if props else '')
def W(s,mt='m'): return '(fif (el-wff? %s %s) T NIL)'%(S(s),emit(mt))
TD='(:max-transformation-depth 1 :max-time 20)'
preds='p1 p2 p3 p4 p5 p6'.split()
step('setup',A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),*[A('(#$isa %s #$Collection)'%x,UV) for x in 'c1 c2 k1 k2'.split()],A('(#$genls k1 c1)',UV),A('(#$genls k2 c2)',UV),
     *[A('(#$isa %s #$BinaryPredicate)'%x,UV) for x in preds],A('(#$isa t #$UnaryPredicate)',UV),A('(#$arg1Isa t #$Thing)',UV),
     *[A('(#$isa %s #$Individual)'%x,UV) for x in 'a b d'.split()],A('(#$isa a c1)'),A('(#$isa b c2)'),A('(t a)'),A('(t b)'))
step('relax',A('(#$arg1Isa p1 c1)',UV),A('(#$arg2Isa p1 c2)',UV),W('(#$implies (p1 ?X ?Y) (p1 ?Y ?X))'),A('(#$implies (p1 ?X ?Y) (p1 ?Y ?X))'),
     A('(#$canonicalizerDirectiveForAllArgs p1 #$RelaxArgTypeConstraintsForVariables)',UV),W('(#$implies (p1 ?X ?Y) (p1 ?Y ?X))'),A('(#$implies (p1 ?X ?Y) (p1 ?Y ?X))'),A('(p1 b a)'),A('(p1 a b)'),Q('(p1 ?X ?Y)','m',TD))
step('noreorder',A('(#$arg1Isa p2 #$Thing)',UV),A('(#$arg2Isa p2 #$Thing)',UV),A('(#$isa p2 #$SymmetricBinaryPredicate)',UV),A('(p2 b a)'),
     A('(#$canonicalizerDirectiveForAllArgs p2 #$DontReOrderCommutativeTerms)',UV),A('(p2 d a)'),Q('(p2 a ?X)'),Q('(p2 ?X a)'))
step('encouraged',A('(#$arg1Isa p3 #$Thing)',UV),A('(#$arg2Isa p3 #$Thing)',UV),A('(#$implies (t ?X) (p3 ?X ?X))'),A('(p3 a d)'),Q('(p3 ?X ?Y)'),Q('(p3 ?X ?Y)','m',TD),
     A('(#$backchainEncouraged p3)',UV),Q('(p3 ?X ?Y)'),Q('(p3 ?X ?Y)','m',TD),U('(#$backchainEncouraged p3)',UV),A('(#$backchainDiscouraged p3)',UV),Q('(p3 ?X ?Y)'),Q('(p3 ?X ?Y)','m',TD),Q('(p3 b b)','m',TD))
step('viabackchain',A('(#$arg1Isa p4 #$Thing)',UV),A('(#$arg2Isa p4 #$Thing)',UV),A('(#$implies (t ?X) (p4 ?X ?X))'),Q('(#$not (p4 a d))'),Q('(#$not (p4 a d))','m',TD),
     A('(#$completeExtentEnumerableViaBackchain p4)',UV),Q('(#$not (p4 a d))'),Q('(#$not (p4 a d))','m',TD),Q('(#$not (p4 a a))','m',TD),Q('(p4 ?X ?Y)'),Q('(p4 ?X ?Y)','m',TD),Q('(#$minimizeExtent p4)',UV))
step('genlquantity',A('(#$arg1Isa p5 #$Thing)',UV),A('(#$arg2Isa p5 #$Thing)',UV),A('(#$arg2GenlQuantity p5 (#$Meter 0 10))',UV),A('(p5 a (#$Meter 5))'),A('(p5 a (#$Meter 50))'),A('(p5 a (#$Meter 2 3))'),A('(p5 a b)'),Q('(p5 a ?X)'))
step('resultgenls',A('(#$isa f1 #$BinaryFunction)',UV),A('(#$isa f1 #$CollectionDenotingFunction)',UV),A('(#$arg1Isa f1 #$Thing)',UV),A('(#$arg2Isa f1 #$Collection)',UV),A('(#$resultIsa f1 #$Collection)',UV),
     A('(#$interArg2ResultGenls f1 c1 c2)',UV),Q('(#$genls (f1 a k1) c2)'),Q('(#$genls (f1 a c1) c2)'),Q('(#$genls (f1 a k2) c2)'),Q('(#$genls (f1 a k1) ?C)'))
step('inversewrt',A('(#$arg1Isa p6 #$Thing)',UV),A('(#$arg2Isa p6 #$Thing)',UV),A('(#$genlInverseWRTTypes p3 p6 c1 c2)',UV),A('(p3 a b)'),A('(p3 b a)'),Q('(p6 ?X ?Y)'),Q('(p6 ?X ?Y)','m',TD),Q('(p6 b a)'))
step('nearest',Q('(#$nearestArg1Genl p1 ?C)',UV),Q('(#$nearestArg1Isa p1 ?C)',UV),Q('(#$nearestArg2Isa p1 ?C)',UV),Q('(#$nearestArg3Isa p1 ?C)',UV),Q('(#$nearestArg1Isa p1 c1)',UV),QA('(#$nearestArg1Isa p1 ?C)',UV),
     QA('(#$thresholdSpecs c1 ?S)',UV),QA('(#$thresholdSpecs k1 ?S)',UV),Q('(#$thresholdSpecs c1 k1)',UV),A('(#$genls c2 c1)',UV),QA('(#$thresholdSpecs c1 ?S)',UV),QA('(#$thresholdSpecs #$Planet ?S)',UV),Q('(#$thresholdSpecs ?C #$Planet)',UV),Q('(#$thresholdSpecs #$Planet #$GasGiant)',UV),Q('(#$thresholdSpecs #$GasGiant #$Planet)',UV),Q('(#$thresholdSpecs #$Dog ?S)',UV),Q('(#$thresholdSpecs #$Animal ?S)',UV),Q('(#$nearestSpecs c1 ?S)',UV),Q('(#$nearestSpecs c1 k1)',UV))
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

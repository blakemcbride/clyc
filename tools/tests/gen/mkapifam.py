import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='apifam'
terms=[('ca','ClycApTop'),('cb','ClycApMid'),('cc','ClycApLow'),('cd','ClycApSide'),('ce','ClycApOther'),('i1','ClycApItemA'),('i2','ClycApItemB'),('i3','ClycApItemC'),('e1','ClycApOtherA'),('e2','ClycApOtherB'),
('m','ClycApMt'),('m2','ClycApLowMt'),('pa','clycApA'),('pb','clycApB'),('pc','clycApC')]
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


setup=[A('(#$isa %s #$Collection)'%c,UV) for c in 'ca cb cc cd ce'.split()]+[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa m2 #$Microtheory)',UV),A('(#$genlMt m2 m)',UV)]
setup+=[A('(#$genls cb ca)',UV),A('(#$genls cc cb)',UV),A('(#$genls cd ca)',UV),A('(#$isa i1 cc)'),A('(#$isa i2 cb)'),A('(#$isa i3 cd)'),A('(#$isa e1 ce)'),A('(#$isa e2 ce)','m2')]
for b_ in 'pa pb pc'.split():
    setup+= [A('(#$isa %s #$BinaryPredicate)'%b_,UV)]
setup+=[A('(#$arg1Isa pa ca)',UV),A('(#$arg2Isa pa ce)',UV),A('(#$arg1Isa pb cb)',UV),A('(#$arg2Isa pb ce)',UV),A('(#$arg1Isa pc ce)',UV),A('(#$arg2Isa pc ca)',UV),A('(#$genlPreds pb pa)',UV),A('(#$genlInverse pc pa)',UV)]
step('setup',*setup)
def NM(s): return '(names %s)'%s
step('genls',NM('(genls *cc* *m*)'),NM('(all-genls *cc* *m*)'),NM('(specs *ca* *m*)'),NM('(all-specs *ca* *m*)'),NM('(min-genls *cc* *m*)'),NM('(max-specs *ca* *m*)'),'(genl? *cc* *ca* *m*)','(genl? *ca* *cc* *m*)',NM('(min-cols (list *ca* *cb* *cc*) *m*)'),NM('(max-cols (list *ca* *cb* *cc*) *m*)'),'(count-all-specs *ca* *m*)',NM('(min-ceiling-cols (list *cc* *cd*) nil *m*)'),NM('(max-floor-cols (list *cb* *ca*) nil *m*)'),NM('(union-all-genls (list *cc* *cd*) *m*)'))
step('isa',NM('(isa *i1* *m*)'),NM('(all-isa *i1* *m*)'),NM('(min-isa *i1* *m*)'),NM('(instances *cb* *m*)'),NM('(all-instances *ca* *m*)'),NM('(all-instances *ce* *m*)'),NM('(all-instances *ce* *m2*)'),'(isa? *i1* *ca* *m*)','(isa? *i3* *cb* *m*)','(count-all-instances *ca* *m*)','(isa-in-any-mt? *e2* *ce*)','(isa? *e2* *ce* *m*)')
step('disj',A('(#$disjointWith cb cd)',UV),'(disjoint-with? *cc* *cd* *m*)','(disjoint-with? *cc* *ce* *m*)','(not-isa? *i3* *cb* *m*)','(not-isa? *i3* *ce* *m*)','(not-isa? *i1* *cd* *m*)')
step('preds',NM('(genl-predicates *pb* *m*)'),NM('(all-genl-predicates *pb* *m*)'),NM('(all-spec-predicates *pa* *m*)'),NM('(spec-predicates *pa* *m*)'),NM('(genl-inverses *pc* *m*)'),NM('(all-genl-inverses *pc* *m*)'),'(arity *pa*)',NM('(arg1-isa *pa* *m*)'),NM('(argn-isa *pa* 2 *m*)'),NM('(arg2-isa *pb* *m*)'),'(genl-predicate? *pb* *pa* *m*)','(genl-inverse? *pc* *pa* *m*)','(genl-predicate? *pa* *pb* *m*)','(genl-mt? *m2* *m*)','(genl-mt? *m* *m2*)')
step('facts',A('(pa i1 e1)'),A('(pb i2 e1)'),A('(pc e1 i3)'),'(num-gaf-arg-index *i1* 1 *pa*)','(num-gaf-arg-index *e1* 2 *pa*)','(num-predicate-extent-index *pa*)','(num-predicate-extent-index *pb*)','(length (gather-gaf-arg-index *i1* 1 *pa*))','(clyc-tstr (assertion-el-formula (find-gaf (list *pa* *i1* *e1*) *m*)))','(assertion-mt (find-gaf (list *pa* *i1* *e1*) *m*))','(assertion-direction (find-gaf (list *pa* *i1* *e1*) *m*))','(assertion-truth (find-gaf (list *pa* *i1* *e1*) *m*))','(assertion-strength (find-gaf (list *pa* *i1* *e1*) *m*))','(asserted-assertion? (find-gaf (list *pa* *i1* *e1*) *m*))','(deduced-assertion? (find-gaf (list *pa* *i1* *e1*) *m*))','(find-gaf (list *pa* *i2* *e1*) *m*)',Q('(pa ?X ?Y)'))
step('consts','(constant-name *i1*)','(eq (find-constant "ClycApItemA") *i1*)','(cyc-rename *i1* "ClycApItemA2")','(constant-name *i1*)','(find-constant "ClycApItemA")','(eq (find-constant "ClycApItemA2") *i1*)',NM('(instances *cc* *m*)'),Q('(pa ?X e1)'))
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

import re,sys
# fwdatoms: forward conclusions with a string or a number in a typed place.
# One source predicate r (untyped), and forward rules from it to predicates
# whose second place is typed in different ways (#$Thing, #$Integer,
# #$CharacterString, #$ProperNameString, quoted #$SubLString, quoted
# #$SubLInteger, #$PositiveInteger, a collection with no defn); the same
# sentences asserted directly afterwards.
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='fwdatoms'
kinds=[('thing','(#$arg2Isa %s #$Thing)'),('int','(#$arg2Isa %s #$Integer)'),('cstr','(#$arg2Isa %s #$CharacterString)'),('pname','(#$arg2Isa %s #$ProperNameString)'),('qstr','(#$arg2QuotedIsa %s #$SubLString)'),('qint','(#$arg2QuotedIsa %s #$SubLInteger)'),('pos','(#$arg2Isa %s #$PositiveInteger)'),('col','(#$arg2Isa %s col)'),('real','(#$arg2Isa %s #$RealNumber)'),('qstr2','(#$arg2QuotedIsa %s #$CycLTerm)')]
terms=[('m','ClycFaoMt'),('r','clycFaoR'),('col','ClycFaoCol'),('a','ClycFaoA'),('b','ClycFaoB')]+[('q'+k,'clycFaoQ'+k.capitalize()) for k,_ in kinds]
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
FW='(:direction :forward)'
vals=['5','-3','2.5','"str"','"Athens"','a']
step('setup',A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa col #$Collection)',UV),A('(#$isa a #$Individual)',UV),A('(#$isa b #$Individual)',UV),A('(#$isa r #$BinaryPredicate)',UV),A('(#$arg1Isa r #$Thing)',UV),A('(#$arg2Isa r #$Thing)',UV),
     *[x for k,decl in kinds for x in (A('(#$isa q%s #$BinaryPredicate)'%k,UV),A('(#$arg1Isa q%s #$Thing)'%k,UV),A(decl%('q'+k),UV))])
step('rules',*[A('(#$implies (r ?X ?V) (q%s ?X ?V))'%k,'m',FW) for k,_ in kinds])
step('facts',*[A('(r b %s)'%v) for v in vals],*[QA('(q%s b ?V)'%k) for k,_ in kinds])
for k,_ in kinds: step('direct-'+k,*[A('(q%s a %s)'%(k,v)) for v in vals],QA('(q%s a ?V)'%k))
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

import re,sys
# fcpfam: #$functionCorrespondingPredicate-Canonical: the KB's forward rule
# draws (P (F a b) a b) when a term of F is made. With plain terms, strings
# and numbers as arguments, typed and untyped places of P, and the
# correspondence declared before and after the terms exist.
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='fcpfam'
terms=[('m','ClycFcMt'),('f','ClycFcFn'),('f2','ClycFcTwoFn'),('f3','ClycFcThreeFn'),('p','clycFcP'),('p2','clycFcPtwo'),('p3','clycFcPthree'),('u','clycFcU'),('f4','ClycFcFourFn'),('f5','ClycFcFiveFn'),('f6','ClycFcSixFn'),('p4','clycFcPfour'),('p5','clycFcPfive'),('p6','clycFcPsix'),('c','ClycFcC'),('f7','ClycFcFn7'),('p7','clycFcP7'),('f8','ClycFcFn8'),('p8','clycFcP8'),('f9','ClycFcFn9'),('p9','clycFcP9'),('f10','ClycFcFn10'),('p10','clycFcP10'),('f11','ClycFcFn11'),('p11','clycFcP11'),('f12','ClycFcFn12'),('p12','clycFcP12'),('k','ClycFcK'),('a','ClycFcA'),('b','ClycFcB')]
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
BK='#$BaseKB'
step('setup',A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),
     *[x for fn in ('f','f2','f3') for x in (A('(#$isa %s #$BinaryFunction)'%fn,UV),A('(#$isa %s #$ReifiableFunction)'%fn,UV),A('(#$arg1Isa %s #$Thing)'%fn,UV),A('(#$arg2Isa %s #$Thing)'%fn,UV),A('(#$resultIsa %s #$Thing)'%fn,UV))],
     *[x for p in ('p','p2','p3') for x in (A('(#$isa %s #$TernaryPredicate)'%p,UV),A('(#$arg1Isa %s #$Thing)'%p,UV),A('(#$arg2Isa %s #$Thing)'%p,UV),A('(#$arg3Isa %s #$Thing)'%p,UV))],
     A('(#$isa u #$UnaryPredicate)',UV),A('(#$arg1Isa u #$Thing)',UV),A('(#$isa a #$Individual)',UV),A('(#$isa b #$Individual)',UV),
     A('(#$functionCorrespondingPredicate-Canonical f p 1)',UV))
args=['a b','a "str"','a 5','"str" b','"s1" "s2"','b a']
step('terms',*[A('(u (f %s))'%x) for x in args],QA('(p ?N ?A ?B)',BK),QA('(p ?N ?A ?B)'),QA('(#$assertedSentence (p ?N ?A ?B))',BK))
step('after',*[A('(u (f2 %s))'%x) for x in args],QA('(p2 ?N ?A ?B)',BK),A('(#$functionCorrespondingPredicate-Canonical f2 p2 1)',UV),QA('(p2 ?N ?A ?B)',BK))
step('in-mt',A('(#$functionCorrespondingPredicate-Canonical f3 p3 1)','m'),*[A('(u (f3 %s))'%x) for x in args[:3]],QA('(p3 ?N ?A ?B)',BK),QA('(p3 ?N ?A ?B)'))
def FN(fn): return [A('(#$isa %s #$BinaryFunction)'%fn,UV),A('(#$isa %s #$ReifiableFunction)'%fn,UV),A('(#$resultIsa %s #$Thing)'%fn,UV)]
def PR(p): return [A('(#$isa %s #$TernaryPredicate)'%p,UV),A('(#$arg1Isa %s #$Thing)'%p,UV)]
step('typed-setup',*FN('f4'),A('(#$arg1Isa f4 #$ProperNameString)',UV),A('(#$arg2Isa f4 #$Thing)',UV),*PR('p4'),A('(#$arg2Isa p4 #$ProperNameString)',UV),A('(#$arg3Isa p4 #$Thing)',UV),A('(#$functionCorrespondingPredicate-Canonical f4 p4 1)',UV),
     *FN('f5'),A('(#$arg1Isa f5 #$Thing)',UV),A('(#$arg2QuotedIsa f5 #$SubLString)',UV),A('(#$quotedArgument f5 2)',UV),A('(#$arg2Isa f5 #$CharacterString)',UV),*PR('p5'),A('(#$arg2Isa p5 #$Thing)',UV),A('(#$arg3QuotedIsa p5 #$SubLString)',UV),A('(#$functionCorrespondingPredicate-Canonical f5 p5 1)',UV),
     A('(#$isa c #$Collection)',UV),A('(#$isa k #$Individual)',UV),A('(#$isa k c)','m'),*FN('f6'),A('(#$arg1Isa f6 #$Thing)',UV),A('(#$arg2Isa f6 #$Thing)',UV),*PR('p6'),A('(#$arg2Isa p6 c)',UV),A('(#$arg3Isa p6 #$Thing)',UV),A('(#$functionCorrespondingPredicate-Canonical f6 p6 1)',UV))
step('typed',A('(u (f4 "Athens" a))'),A('(u (f4 "x y" b))'),QA('(p4 ?N ?A ?B)',BK),A('(u (f5 a "9.99"))'),A('(u (f5 b "z"))'),QA('(p5 ?N ?A ?B)',BK),A('(u (f6 k a))'),A('(u (f6 a a))'),QA('(p6 ?N ?A ?B)',BK),QA('(p6 ?N ?A ?B)'),
     A('(p4 (f4 "Athens" a) "Athens" a)',BK),A('(p5 (f5 a "9.99") a "9.99")',BK),A('(p6 (f6 k a) k a)',BK),A('(p6 (f6 a a) a a)',BK),QA('(p4 ?N ?A ?B)',BK),QA('(p5 ?N ?A ?B)',BK),QA('(p6 ?N ?A ?B)',BK))
def PAIR(i,fdecls,pdecls):
    return FN('f%d'%i)+[A(d%('f%d'%i),UV) for d in fdecls]+PR('p%d'%i)+[A(d%('p%d'%i),UV) for d in pdecls]+[A('(#$functionCorrespondingPredicate-Canonical f%d p%d 1)'%(i,i),UV)]
TH=['(#$arg2Isa %s #$Thing)','(#$arg3Isa %s #$Thing)']
step('split-setup',*PAIR(7,['(#$arg1Isa %s #$ProperNameString)','(#$arg2Isa %s #$Thing)'],TH),*PAIR(8,['(#$arg1Isa %s #$Thing)','(#$arg2Isa %s #$Thing)'],['(#$arg2Isa %s #$ProperNameString)','(#$arg3Isa %s #$Thing)']),
     *PAIR(9,['(#$arg1Isa %s #$CharacterString)','(#$arg2Isa %s #$Thing)'],TH),*PAIR(10,['(#$arg1Isa %s #$Integer)','(#$arg2Isa %s #$Thing)'],TH),
     *PAIR(11,['(#$arg1Isa %s #$Thing)','(#$arg2Isa %s #$Thing)'],['(#$arg2Isa %s #$CharacterString)','(#$arg3Isa %s #$Thing)']),*PAIR(12,['(#$arg1Isa %s #$Thing)','(#$arg2Isa %s #$Thing)'],['(#$arg2Isa %s #$Integer)','(#$arg3Isa %s #$Thing)']))
step('split',A('(u (f7 "Athens" a))'),QA('(p7 ?N ?A ?B)',BK),A('(u (f8 "Athens" a))'),QA('(p8 ?N ?A ?B)',BK),A('(u (f9 "Athens" a))'),QA('(p9 ?N ?A ?B)',BK),A('(u (f10 7 a))'),QA('(p10 ?N ?A ?B)',BK),A('(u (f11 "Athens" a))'),QA('(p11 ?N ?A ?B)',BK),A('(u (f12 7 a))'),QA('(p12 ?N ?A ?B)',BK),A('(u (f8 b a))'),QA('(p8 ?N ?A ?B)',BK))
step('unassert',U('(#$functionCorrespondingPredicate-Canonical f p 1)',UV),QA('(p ?N ?A ?B)',BK),'(cyc-kill (find-nart (list *f2* *a* *b*)))',QA('(p2 ?N ?A ?B)',BK))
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

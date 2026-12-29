import re,sys
# sentneg: sentence predicates negated, nested and joined: (#$not
# (#$knownSentence S)), (#$not (#$trueSentence S)), (#$not (#$unknownSentence
# S)), (#$not (#$ist M S)), one inside another, with an existential, a
# universal and a conjunction as the sentence, open after a binding literal
# and closed, in questions and in backward rules.
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='sentneg'
terms=[('m','ClycSnMt'),('m2','ClycSnMtTwo'),('p','clycSnP'),('q','clycSnQ'),('r','clycSnR'),('s1','clycSnS1'),('s2','clycSnS2'),('s3','clycSnS3'),('s4','clycSnS4'),('a','ClycSnA'),('b','ClycSnB'),('d','ClycSnD')]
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
def P(d): return '(:max-transformation-depth %d :max-time 20)'%d
def C2(s): return ' '.join([Q(s),Q(s,'m',P(1))])
uns='p q s1 s2 s3 s4'.split()
step('setup',A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa m2 #$Microtheory)',UV),A('(#$genlMt m2 m)',UV),*[A('(#$isa %s #$UnaryPredicate)'%x,UV) for x in uns],*[A('(#$arg1Isa %s #$Thing)'%x,UV) for x in uns],
     A('(#$isa r #$BinaryPredicate)',UV),A('(#$arg1Isa r #$Thing)',UV),A('(#$arg2Isa r #$Thing)',UV),*[A('(#$isa %s #$Individual)'%x,UV) for x in 'a b d'.split()],
     A('(p a)'),A('(p b)'),A('(p d)'),A('(q a)'),A('(#$not (q b))'),A('(r a b)'),A('(q d)','m2'))
step('closed-not',C2('(#$not (#$knownSentence (q a)))'),C2('(#$not (#$knownSentence (q b)))'),C2('(#$not (#$knownSentence (q d)))'),C2('(#$not (#$unknownSentence (q a)))'),C2('(#$not (#$unknownSentence (q d)))'),
     C2('(#$not (#$trueSentence (q a)))'),C2('(#$not (#$trueSentence (q b)))'),C2('(#$not (#$trueSentence (q d)))'),C2('(#$not (#$ist m (q a)))'),C2('(#$not (#$ist m (q b)))'),C2('(#$not (#$ist m2 (q b)))'))
step('closed-nested',C2('(#$unknownSentence (#$knownSentence (q d)))'),C2('(#$knownSentence (#$unknownSentence (q d)))'),C2('(#$trueSentence (#$unknownSentence (q d)))'),C2('(#$unknownSentence (#$unknownSentence (q d)))'),
     C2('(#$knownSentence (#$not (q b)))'),C2('(#$unknownSentence (#$not (q a)))'),C2('(#$ist m2 (#$unknownSentence (q d)))'),C2('(#$ist m (#$knownSentence (q a)))'),C2('(#$knownSentence (#$ist m2 (q d)))'))
step('closed-compound',C2('(#$knownSentence (#$and (q a) (p a)))'),C2('(#$unknownSentence (#$and (q a) (q d)))'),C2('(#$knownSentence (#$or (q d) (p a)))'),C2('(#$unknownSentence (#$or (q d) (q b)))'),
     C2('(#$knownSentence (#$thereExists ?Y (r a ?Y)))'),C2('(#$unknownSentence (#$thereExists ?Y (r b ?Y)))'))
step('open',QA('(#$and (p ?X) (#$not (#$knownSentence (q ?X))))'),QA('(#$and (p ?X) (#$not (#$unknownSentence (q ?X))))'),QA('(#$and (p ?X) (#$not (#$trueSentence (q ?X))))'),QA('(#$and (p ?X) (#$not (#$ist m (q ?X))))'),
     QA('(#$and (p ?X) (#$unknownSentence (#$knownSentence (q ?X))))'),QA('(#$and (p ?X) (#$knownSentence (#$not (q ?X))))'),QA('(#$and (p ?X) (#$unknownSentence (#$thereExists ?Y (r ?X ?Y))))'),QA('(#$and (p ?X) (#$knownSentence (#$thereExists ?Y (r ?X ?Y))))'),
     QA('(#$and (p ?X) (#$unknownSentence (#$and (q ?X) (r ?X b))))'),QA('(#$knownSentence (q ?X))'),QA('(#$not (#$knownSentence (q ?X)))'),QA('(#$ist ?M (q ?X))'))
step('rules',A('(#$implies (#$and (p ?X) (#$not (#$knownSentence (q ?X)))) (s1 ?X))'),A('(#$implies (#$and (p ?X) (#$knownSentence (#$not (q ?X)))) (s2 ?X))'),
     A('(#$implies (#$and (p ?X) (#$unknownSentence (#$knownSentence (q ?X)))) (s3 ?X))'),A('(#$implies (#$and (p ?X) (#$knownSentence (#$thereExists ?Y (r ?X ?Y)))) (s4 ?X))'),
     QA('(s1 ?X)','m',P(1)),QA('(s2 ?X)','m',P(1)),QA('(s3 ?X)','m',P(1)),QA('(s4 ?X)','m',P(1)),Q('(s1 b)','m',P(1)),Q('(s3 a)','m',P(1)),Q('(s4 a)','m',P(1)),QA('(s3 ?X)','m2',P(1)))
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

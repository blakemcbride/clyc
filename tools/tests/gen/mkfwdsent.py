import re,sys
# fwdsent: forward rules whose antecedent has a sentence predicate, and what
# becomes of their conclusions when the fact the sentence was answered from
# goes or comes: #$knownSentence, #$unknownSentence, #$assertedSentence,
# #$trueSentence of an existential and of a counted one, #$ist, a negated
# existential, #$different, #$evaluate, a comparison.
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='fwdsent'
terms=[('m','ClycFsMt'),('p','clycFsP'),('q','clycFsQ'),('r','clycFsR'),('n','clycFsN')]+[('s%d'%i,'clycFsS%d'%i) for i in range(1,10)]+[('a','ClycFsA'),('b','ClycFsB'),('d','ClycFsD')]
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


FW='(:direction :forward)'
def FG(s,mt='m'): return '(fif (find-gaf %s %s) T NIL)'%(S(s),emit(mt))
def ALL(): return ' '.join(Q('(s%d ?X)'%i) for i in range(1,10))
uns=['p','q']+['s%d'%i for i in range(1,10)]
step('setup',A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),*[A('(#$isa %s #$UnaryPredicate)'%x,UV) for x in uns],*[A('(#$arg1Isa %s #$Thing)'%x,UV) for x in uns],
     *[A('(#$isa %s #$BinaryPredicate)'%x,UV) for x in 'r n'.split()],*[A('(#$arg%dIsa %s #$Thing)'%(k,x),UV) for x in 'r n'.split() for k in (1,2)],*[A('(#$isa %s #$Individual)'%x,UV) for x in 'a b d'.split()])
step('rules',A('(#$implies (#$and (p ?X) (#$knownSentence (q ?X))) (s1 ?X))','m',FW),A('(#$implies (#$and (p ?X) (#$unknownSentence (q ?X))) (s2 ?X))','m',FW),
     A('(#$implies (#$and (p ?X) (#$assertedSentence (q ?X))) (s3 ?X))','m',FW),A('(#$implies (#$and (p ?X) (#$thereExists ?Y (r ?X ?Y))) (s4 ?X))','m',FW),
     A('(#$implies (#$and (p ?X) (#$thereExistAtLeast 1 ?Y (r ?X ?Y))) (s5 ?X))','m',FW),A('(#$implies (#$and (p ?X) (#$ist m (q ?X))) (s6 ?X))','m',FW),
     A('(#$implies (#$and (p ?X) (#$not (#$thereExists ?Y (r ?X ?Y)))) (s7 ?X))','m',FW),A('(#$implies (#$and (p ?X) (n ?X ?K) (#$greaterThan ?K 5)) (s8 ?X))','m',FW),
     A('(#$implies (#$and (p ?X) (#$unknownSentence (#$thereExists ?Y (r ?X ?Y)))) (s9 ?X))','m',FW))
step('start',A('(p a)'),A('(p b)'),ALL())
step('q-comes',A('(q a)'),ALL())
step('r-comes',A('(r a d)'),ALL())
step('n-comes',A('(n a 7)'),A('(n b 3)'),ALL())
step('q-goes',U('(q a)'),ALL())
step('r-goes',U('(r a d)'),ALL())
step('n-changes',U('(n a 7)'),A('(n b 9)'),ALL())
step('both-again',A('(q b)'),A('(r b a)'),A('(r b d)'),ALL(),U('(r b a)'),ALL(),U('(r b d)'),ALL())
step('p-goes',U('(p b)'),ALL(),U('(p a)'),ALL())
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

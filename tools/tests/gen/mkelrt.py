# elrt: sentences of many kinds asserted on new terms, then looked up by
# their own text (find-assertion-cycl, find-assertions-cycl), read back
# (assertion-el-formula of each assertion found), unasserted and looked up
# again. Every call goes through CALLF. Arguments that may be put in any
# order (a symmetric predicate, #$TheSet) are left out: both systems sort them
# by the external ids of the terms, which are drawn anew for each new term.
import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
SET=sys.argv[1] if len(sys.argv)>1 else '1'
name='elrt' if SET=='1' else 'elrt'+SET
UV='#$UniversalVocabularyMt'
terms=[(n,'ClycEr'+n.capitalize()) for n in 'm c1 c2 a b c'.split()]+[(n,'clycEr'+n.capitalize()) for n in 'p q r s u v f sym'.split()]
def tok(s): return re.findall(r'\(|\)|"[^"]*"|[^\s()]+',s)
def parse(ts):
    t=ts.pop(0)
    if t=='(':
        l=[]
        while ts[0]!=')': l.append(parse(ts))
        ts.pop(0); return l
    return t
def emit(x):
    if isinstance(x,list) and len(x)>2 and x[-2]=='.': return '(list* '+' '.join(emit(y) for y in x[:-2]+x[-1:])+')'
    if isinstance(x,list): return '(list '+' '.join(emit(y) for y in x)+')'
    if x.startswith('?'): return '(quote %s)'%x
    if x.startswith('#$') or x.startswith('"') or x.startswith(':') or re.match(r'^-?\d',x): return x
    return '*%s*'%x
def E(s): return emit(parse(tok(s)))
def C(f,*args): return "(callf (quote %s) (list %s))"%(f,' '.join(args))
body=['(csetq *%s* (cyc-create-new-ephemeral "%s"))'%t for t in terms]
def step(tag,*forms): body.append('(pr (list :%s %s))'%(tag,' '.join(forms)))
def A(s,mt='*m*'): return C('cyc-assert',E(s),mt)
setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa c1 #$Collection)',UV),A('(#$isa c2 #$Collection)',UV),A('(#$genls c2 c1)',UV)]
for p in 'p q r sym'.split(): setup+=[A('(#$isa %s #$BinaryPredicate)'%p,UV)]
for p in 's u v'.split(): setup+=[A('(#$isa %s #$UnaryPredicate)'%p,UV)]
setup+=[A('(#$isa sym #$SymmetricBinaryPredicate)',UV),A('(#$isa f #$UnaryFunction)',UV),A('(#$isa f #$ReifiableFunction)',UV),A('(#$resultIsa f c1)',UV),A('(#$isa a c1)'),A('(#$isa b c1)'),A('(#$isa c c2)')]
step('setup',*setup)
KINDS=['(p a b)','(#$not (p b a))','(#$implies (p ?X ?Y) (q ?X ?Y))','(#$implies (#$and (p ?X ?Y) (q ?Y ?Z)) (r ?X ?Z))','(#$implies (#$or (s ?X) (u ?X)) (v ?X))','(#$implies (s ?X) (#$or (u ?X) (v ?X)))',
 '(#$implies (#$and (s ?X) (#$not (u ?X))) (v ?X))','(#$forAll ?X (#$implies (u ?X) (s ?X)))','(#$equiv (s ?X) (v ?X))','(q (f a) b)','(#$implies (p ?X ?Y) (q (f ?X) ?Y))',
 '(#$implies (#$and (p ?X ?Y) (#$different ?X ?Y)) (r ?Y ?X))','(#$and (p a c) (q a c))','(#$or (s a) (u a))','(#$not (#$and (s b) (u b)))','(p a "abc")','(p a 5)','(#$thereExists ?Z (#$and (q ?Z a) (s ?Z)))','(sym a a)','(#$implies (s ?A) (#$thereExists ?B (q ?A ?B)))',
 '(#$ist m (r a b))','(#$implies (#$and (p ?X ?Y) (#$evaluate ?Z (#$PlusFn 1 2))) (r ?X ?Z))','(#$implies (s ?X) (#$thereExists ?Y (#$and (p ?X ?Y) (u ?Y))))','(#$thereExists ?Y (q a ?Y))',
 '(#$exceptWhen (u ?X) (#$implies (s ?X) (#$or (u ?X) (v ?X))))','(#$implies (r ?X ?Y) (r ?Y ?X))','(#$implies (p ?X ?X) (s ?X))','(s ?X)','(#$implies (#$and (#$isa ?X c1) (s ?X)) (u ?X))','(#$implies (#$isa ?X c2) (v ?X))',
 '(#$implies (p ?A ?B) (#$and (s ?A) (u ?B)))','(#$not (#$implies (s c) (u c)))','(#$implies (#$not (s ?X)) (r ?X ?X))','(#$implies (#$thereExists ?Y (p ?X ?Y)) (v ?X))','(#$implies (#$knownSentence (p ?X ?Y)) (q ?Y ?X))',
 '(#$implies (#$unknownSentence (s ?X)) (p ?X ?X))','(#$implies (#$and (p ?X ?Y) (p ?X ?Z)) (#$equals ?Y ?Z))','(#$xor (s a) (u b))','(#$implies (p ?X ?Y) (#$not (q ?Y ?X)))','(#$and (s c) (#$implies (v ?X) (u ?X)))']
KINDS2=['(#$not (#$thereExists ?Y (p a ?Y)))','(#$forAll ?X (#$forAll ?Y (#$implies (p ?X ?Y) (r ?Y ?X))))','(#$forAll ?X (s ?X))','(#$implies (s ?X) (#$trueSentence (#$not (u ?X))))',
 '(q (f (f a)) b)','(#$implies (q (f ?X) ?Y) (r ?X ?Y))','(#$implies (#$and (p ?X ?Y) (#$not (q ?X ?Y))) (r ?X ?Y))','(#$implies (#$and (#$isa ?X c1) (#$not (#$isa ?X c2))) (s ?X))',
 '(#$implies (#$and (s ?X) (#$equals ?X a)) (u ?X))','(#$implies (p ?X a) (q a ?X))','(#$implies (#$and (p ?X ?Y) (p ?Y ?Z) (p ?Z ?W)) (r ?X ?W))','(#$implies (#$and (s ?X) (u ?X) (v ?X)) (p ?X ?X))',
 '(#$or (#$not (s ?X)) (u ?X))','(#$or (p a b) (#$not (q a b)))','(#$implies (#$trueSentence (s ?X)) (u ?X))','(#$implies (s ?X) (#$trueSentence (u ?X)))','(#$implies (#$and (p ?X ?Y) (#$greaterThan ?Y 5)) (s ?X))',
 '(#$implies (#$and (p ?X ?Y) (#$evaluate ?Z (#$TimesFn ?Y 2))) (q ?X ?Z))','(#$implies (#$elementOf ?X (#$TheSet a)) (s ?X))','(#$implies (#$isa ?X c1) (#$thereExists ?Y (p ?X ?Y)))',
 '(#$implies (#$isa ?X c2) (#$thereExists ?Y (#$thereExists ?Z (r ?Y ?Z))))','(#$thereExists ?Y (u ?Y))','(#$implies (#$and (#$genls ?C c1) (#$isa ?X ?C)) (v ?X))',
 '(#$implies (?P a b) (s a))','(#$implies (#$and (#$isa ?P #$BinaryPredicate) (?P a ?X)) (u ?X))','(#$implies (s ?X) (#$isa ?X c2))','(#$implies (p ?X ?Y) (#$genls ?X ?Y))','(#$implies (p ?X ?Y) (#$and (q ?X ?Y) (r ?X ?Y) (s ?X)))',
 '(#$implies (#$or (p ?X ?Y) (q ?X ?Y)) (#$and (s ?X) (u ?Y)))','(#$equiv (p ?X ?Y) (q ?Y ?X))','(#$implies (#$not (#$not (s ?X))) (u ?X))','(#$not (#$not (s a)))','(#$implies (#$implies (s ?X) (u ?X)) (v ?X))',
 '(#$implies (s ?X) (#$implies (u ?X) (v ?X)))','(#$implies (#$and (s ?X) (#$termOfUnit ?N (f ?X))) (u ?N))','(#$implies (#$ist m (s ?X)) (u ?X))','(#$implies (s ?X) (#$ist m (u ?X)))','(#$holdsIn (#$YearFn 2001) (s a))',
 '(#$implies (#$holdsIn ?T (s ?X)) (u ?X))','(#$implies (#$and (s ?X) (#$assertedSentence (u ?X))) (v ?X))','(#$implies (#$and (s ?X) (#$unknownSentence (#$thereExists ?K (p ?X ?K)))) (v ?X))',
 '(#$implies (#$and (s . ?ARGS) (u a)) (v a))','(#$implies (#$and (p ?X ?Y) (#$quotedIsa ?X #$CycLConstant)) (s ?X))','(#$exceptFor a (#$implies (s ?X) (u ?X)))','(#$implies (#$thereExistExactly 1 ?Y (p ?X ?Y)) (s ?X))',
 '(#$implies (s ?X) (#$thereExistAtLeast 2 ?Y (p ?X ?Y)))','(#$implies (#$and (p ?X ?Y) (#$isa ?Y (#$CollectionUnionFn (#$TheSet c1)))) (s ?X))','(#$implies (#$and (#$natFunction ?N f) (s ?N)) (u ?N))',
 '(#$implies (#$and (p ?X ?Y) (#$sentenceTruth (s ?X) #$True)) (u ?Y))','(#$implies (#$and (p ?X ?Y) (#$equalSymbols ?X ?Y)) (s ?X))']
# Kept out, because the two systems differ in ways that are no fault (notes/kb-editing.md):
# an existential over a conjunction (the server reads the members back in its
# canonical order, which for new terms differs from run to run), a negated
# existential or a #$forAll in a conclusion (stored differently), a bound
# variable renamed inside #$unknownSentence, an existential of an #$isa alone
# (the server still finds it after the unassert).
KINDS2+=['(#$implies (#$and (#$trueSentence ?F) (#$argN ?F 1 ?X)) (s ?X))','(#$implies (#$and (#$isa ?A ?U) (q ?U ?E)) (#$trueSentence (#$thereExistAtMost 3 ?ARG (p ?A ?ARG))))',
 '(#$implies (#$and (#$isa ?A c1) (s ?A)) (#$trueSentence (#$thereExistAtMost 3 ?ARG (p ?A ?ARG))))','(#$implies (#$and (#$trueSentence ?F) (q ?P ?F) (#$evaluate ?P (#$FormulaArgFn 0 ?F)) (#$evaluate ?T (#$FormulaArgFn 1 ?F))) (s ?T))',
 '(#$implies (s ?X) (#$trueSentence (#$thereExistAtMost 3 ?K (p ?X ?K))))','(#$implies (s ?X) (#$trueSentence (#$implies (u ?X) (v ?X))))','(#$implies (#$trueSentence (#$thereExistAtMost 3 ?K (p ?X ?K))) (s ?X))',
 '(#$implies (#$and (u ?X) (#$trueSentence (#$thereExistAtLeast 3 ?K (p ?X ?K)))) (s ?X))','(#$implies (#$trueSentence (#$forAll ?K (p ?X ?K))) (s ?X))','(#$implies (#$and (q ?X ?N) (p ?X ?M) (s ?X) (#$evaluate ?N (#$PlusFn ?M 2))) (r ?X ?N))',
 '(#$implies (#$and (q ?X ?N) (p ?X ?M) (#$evaluate ?N (#$PlusFn ?M 2)) (#$evaluate ?K (#$TimesFn ?M 2)) (r ?X ?K)) (s ?X))',
 '(#$implies (#$trueSentence (#$and (s ?X) (#$not (u ?X)))) (v ?X))','(#$implies (#$trueSentence (#$not (s ?X))) (v ?X))','(#$not (#$trueSentence (s a)))','(#$implies (#$trueSentence (#$trueSentence (s ?X))) (u ?X))',
 '(#$implies (#$not (#$trueSentence (s ?X))) (u ?X))','(#$implies (#$trueSentence (#$thereExists ?K (p ?X ?K))) (u ?X))','(#$implies (#$trueSentence (#$implies (s ?X) (u ?X))) (v ?X))','(#$trueSentence (#$implies (s ?X) (u ?X)))',
 '(#$implies (#$and (s ?Y) (#$isa ?Y (#$CollectionUnionFn (#$TheSet a)))) (u ?Y))','(#$implies (#$and (s ?Y) (#$isa ?Y (#$CollectionUnionFn c1))) (u ?Y))','(#$implies (#$and (s ?Y) (#$isa ?Y (#$CollectionDifferenceFn c1 c2))) (u ?Y))']
if SET=='2': KINDS=KINDS2
FOUND="(clet ((r (callf (quote find-assertions-cycl) (list %s *m*)))) (fif (listp r) (list (length r) (sort (mapcar (function prin1-to-string) (mapcar (function assertion-el-formula) r)) (function string<))) r))"
for i,k in enumerate(KINDS):
    e=E(k)
    e2=e.replace('(quote ?Y)','(quote ?YY)')   # a name that keeps the alphabetical order (see notes/kb-editing.md)
    step('k%02d'%i,C('cyc-assert',e,'*m*'),C('find-assertion-cycl',e,'*m*'),FOUND%e,C('find-assertion-cycl',e2,'*m*'),C('cyc-unassert',e,'*m*'),C('find-assertion-cycl',e,'*m*'))
step('kill',*[C('cyc-kill','*%s*'%v) for v,_ in reversed(terms)])
open(T+name+'-steps.txt','w').write('\n'.join(body)+'\n')
hdr=['(in-package :clyc)',';; The same steps as %s-server.subl, both made from %s-steps.txt. Compare the (:TAG ...) lines.'%(name,name),
'(setf *inference-debug?* nil *print-circle* nil *print-pretty* nil)',
"(defmacro pr (form) `(handler-case (print ,form) (error (e) (print (list :error ',(second form) (remove #\\Newline (princ-to-string e)))))))",
' '.join('(defvar *%s* nil)'%v for v,_ in terms),
"(defun callf (f args) (if (fboundp f) (multiple-value-bind (v e) (ignore-errors (apply f args)) (if (and (null v) (typep e 'condition)) :error (if (or (constant-p v) (assertion-p v) (nart-p v)) :object v))) :undefined))"]
open(T+name+'-clyc.lisp','w').write('\n'.join(hdr+body)+'\n')
sub=["(define callf (f args) (clet ((msg nil) (v nil)) (pif (fboundp f) (progn (catch-error-message (msg) (csetq v (apply f args))) (ret (fif msg :error (fif (cor (constant-p v) (assertion-p v) (nart-p v)) :object v)))) (ret :undefined))))"]
def srv(l): return l.replace('(pr ','(print ',1) if l.startswith('(pr ') else l
open(T+name+'-server.subl','w').write('\n'.join(sub+[srv(l) for l in body])+'\n(halt-cyc-image)\n')

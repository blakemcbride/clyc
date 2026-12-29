import re,sys
# argufam: a sentence with arguments both ways. A fact asserted true and then
# false, a forward rule that concludes the negation of a stated fact, two
# forward rules that conclude a sentence and its negation, by default and
# monotonically. (Stripped in LarKC: PERFORM-ARGUMENTATION with a true and a
# false argument of the same strength, missing-larkc 35547 and 35548.)
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='argufam'
terms=[('m','ClycAgMt'),('p','clycAgP'),('q','clycAgQ'),('r','clycAgR'),('s','clycAgS'),('t','clycAgT'),('a','ClycAgA'),('b','ClycAgB'),('c','ClycAgC'),('d','ClycAgD'),('e1','ClycAgE'),('f','ClycAgF'),('g','ClycAgG'),('h','ClycAgH')]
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
MON='(:strength :monotonic)'
FWMON='(:direction :forward :strength :monotonic)'
def NQ(s,mt='m'): return Q('(#$not %s)'%s,mt)
def ST(s,mt='m'): return '(fif (find-gaf %s %s) (assertion-strength (find-gaf %s %s)) :none)'%(S(s),emit(mt),S(s),emit(mt))
def TR(s,mt='m'): return '(fif (find-gaf %s %s) (assertion-truth (find-gaf %s %s)) :none)'%(S(s),emit(mt),S(s),emit(mt))
step('setup',A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),*[A('(#$isa %s #$BinaryPredicate)'%x,UV) for x in 'p q r s t'.split()],*[A('(#$arg%dIsa %s #$Thing)'%(n,x),UV) for x in 'p q r s t'.split() for n in (1,2)],
     *[A('(#$isa %s #$Individual)'%x,UV) for x in 'a b c d e1 f g h'.split()])
# a fact stated true, then false
step('both',A('(p a b)'),Q('(p a b)'),A('(#$not (p a b))'),Q('(p a b)'),NQ('(p a b)'),TR('(p a b)'),ST('(p a b)'))
step('both-back',A('(p a b)'),Q('(p a b)'),NQ('(p a b)'),TR('(p a b)'),U('(p a b)'),Q('(p a b)'),NQ('(p a b)'),U('(#$not (p a b))'),Q('(p a b)'),NQ('(p a b)'))
# stated false monotonically, then true by default, and the other way round
step('mono',A('(#$not (p c d))','m',MON),A('(p c d)'),Q('(p c d)'),NQ('(p c d)'),TR('(p c d)'),ST('(p c d)'),A('(p e1 f)','m',MON),A('(#$not (p e1 f))'),Q('(p e1 f)'),NQ('(p e1 f)'),TR('(p e1 f)'),ST('(p e1 f)'))
# a forward rule concludes the negation of a stated fact
step('rule-neg',A('(#$implies (q ?X ?Y) (#$not (p ?X ?Y)))','m',FW),A('(p g h)'),A('(q g h)'),Q('(p g h)'),NQ('(p g h)'),TR('(p g h)'),A('(q h g)'),Q('(p h g)'),NQ('(p h g)'),A('(p h g)'),Q('(p h g)'),NQ('(p h g)'),TR('(p h g)'))
step('rule-neg-off',U('(q g h)'),Q('(p g h)'),NQ('(p g h)'),U('(p h g)'),Q('(p h g)'),NQ('(p h g)'),TR('(p h g)'))
# two forward rules conclude a sentence and its negation: neither is stated
step('two-rules',A('(#$implies (s ?X ?Y) (r ?X ?Y))','m',FW),A('(#$implies (t ?X ?Y) (#$not (r ?X ?Y)))','m',FW),A('(s a b)'),Q('(r a b)'),NQ('(r a b)'),A('(t a b)'),Q('(r a b)'),NQ('(r a b)'),TR('(r a b)'),ST('(r a b)'),
     A('(t c d)'),A('(s c d)'),Q('(r c d)'),NQ('(r c d)'),TR('(r c d)'))
step('two-rules-off',U('(t a b)'),Q('(r a b)'),NQ('(r a b)'),TR('(r a b)'),U('(s c d)'),Q('(r c d)'),NQ('(r c d)'),TR('(r c d)'),U('(s a b)'),Q('(r a b)'),NQ('(r a b)'))
# the same with monotonic rules
step('two-mono',A('(#$implies (s ?X ?Y) (q ?Y ?X))','m',FWMON),A('(#$implies (t ?X ?Y) (#$not (q ?Y ?X)))','m',FWMON),A('(s e1 f)','m',MON),Q('(q f e1)'),A('(t e1 f)','m',MON),Q('(q f e1)'),NQ('(q f e1)'),TR('(q f e1)'),ST('(q f e1)'),Q('(t e1 f)'),Q('(s e1 f)'))
# a default rule against a monotonic one
step('mixed',A('(s g h)','m',MON),Q('(q h g)'),A('(t g h)'),Q('(q h g)'),NQ('(q h g)'),TR('(q h g)'),ST('(q h g)'))
step('kill',*['(cyc-kill *%s*)'%v_ for v_,_ in terms])
creates=['(csetq *%s* (cyc-create-new-ephemeral "%s"))'%t for t in terms]
body=creates+steps
open(T+name+'-steps.txt','w').write('\n'.join(body)+'\n')
hdr=['(in-package :clyc)',';; The same steps as %s-server.subl, both made from %s-steps.txt. Compare the (:TAG ...) lines.'%(name,name),
'(setf *inference-debug?* nil *print-circle* nil *print-pretty* nil)',
"(defmacro pr (form) `(handler-case (print ,form) (error (e) (print (list :error ',(second form) (remove #\\Newline (princ-to-string e)))))))",
' '.join('(defvar *%s* nil)'%v for v,_ in terms)]
open(T+name+'-clyc.lisp','w').write('\n'.join(hdr+body)+'\n')
open(T+name+'-server.subl','w').write('\n'.join(l.replace('(pr ','(print ',1) if l.startswith('(pr ') else l for l in body)+'\n(halt-cyc-image)\n')

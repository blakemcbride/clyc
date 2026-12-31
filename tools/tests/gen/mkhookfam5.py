import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='hookfam5'
terms=[('m','ClycHfMt'),('a','ClycHfA'),('b','ClycHfB'),('c','ClycHfC'),('k','ClycHfKind'),('p','clycHfP'),('q','clycHfQ'),('u','ClycHfUnit'),('per','ClycHfPerson'),('e1','ClycHfEventOne'),('e2','ClycHfEventTwo')]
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



step('setup',A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa k #$Collection)',UV),A('(#$genls k #$Individual)',UV),
     A('(#$isa a k)',UV),A('(#$isa b #$Individual)',UV),A('(#$isa c #$Individual)',UV),A('(#$isa p #$BinaryPredicate)',UV),A('(#$isa q #$BinaryPredicate)',UV),
     A('(#$isa per #$Person)',UV),A('(#$isa e1 #$Event)',UV),A('(#$isa e2 #$Event)',UV),A('(p a c)'),A('(q c a)'))
# the equality predicates whose hook is decache-some-equality-assertions-somewhere
step('equals',A('(#$equals a b)'),Q('(#$equals a b)'),Q('(#$equals b a)'),Q('(#$isa b k)'),Q('(p b c)'),Q('(p b ?X)'),Q('(q c b)'),Q('(#$equals a ?X)'),Q('(#$equals ?X b)'))
step('equalsun',U('(#$equals a b)'),Q('(#$equals a b)'),Q('(#$isa b k)'),Q('(p b c)'))
step('sameas',A('(#$owl:sameAs a b)'),Q('(#$owl:sameAs a b)'),Q('(#$owl:sameAs b a)'),Q('(#$equals a b)'),Q('(#$isa b k)'),Q('(p b c)'),Q('(#$owl:sameAs a ?X)'))
step('sameasun',U('(#$owl:sameAs a b)'),Q('(#$owl:sameAs a b)'),Q('(#$isa b k)'))
step('valeq',A('(#$valueEquals a b)'),Q('(#$valueEquals a b)'),Q('(#$valueEquals b a)'),Q('(#$equals a b)'),Q('(p b c)'),U('(#$valueEquals a b)'),Q('(#$valueEquals a b)'))
step('rewrite',A('(#$rewriteOf a b)'),Q('(#$rewriteOf a b)'),Q('(#$equals a b)'),Q('(#$isa b k)'),Q('(p b c)'),Q('(p ?X c)'),U('(#$rewriteOf a b)'),Q('(p b c)'))
step('corewrite',A('(#$coRewriteOf a b)'),Q('(#$coRewriteOf a b)'),Q('(#$coRewriteOf b a)'),Q('(#$rewriteOf a b)'),Q('(#$rewriteOf b a)'),Q('(p b c)'),U('(#$coRewriteOf a b)'),Q('(#$rewriteOf a b)'))
step('cogenl',A('(#$coGenlPreds p q)',UV),Q('(#$genlPreds p q)'),Q('(#$genlPreds q p)'),Q('(q a c)'),Q('(p c a)'),Q('(q ?X ?Y)'),U('(#$coGenlPreds p q)',UV),Q('(#$genlPreds p q)'),Q('(q a c)'))
# bookkeeping kinds
step('merged',A('(#$mergedConstantGUID a "bd58daa0-9c29-11b1-9dad-c379636f7271")','#$BookkeepingMt'),Q('(#$mergedConstantGUID a ?G)','#$BookkeepingMt'),Q('(#$mergedConstantGUID ?X "bd58daa0-9c29-11b1-9dad-c379636f7271")','#$BookkeepingMt'),U('(#$mergedConstantGUID a "bd58daa0-9c29-11b1-9dad-c379636f7271")','#$BookkeepingMt'),Q('(#$mergedConstantGUID a ?G)','#$BookkeepingMt'))
step('sublid',A('(#$subLIdentifier a (#$SubLQuoteFn :CLYC-HF-A))',UV),Q('(#$subLIdentifier a ?S)',UV),Q('(#$subLIdentifier ?X (#$SubLQuoteFn :CLYC-HF-A))',UV),U('(#$subLIdentifier a (#$SubLQuoteFn :CLYC-HF-A))',UV),Q('(#$subLIdentifier a ?S)',UV))
# a new unit of measure
step('unit',A('(#$isa u #$UnitOfDistance)',UV),A('(#$unitMultiplicationFactor u #$Meter 3)',UV),Q('(#$unitMultiplicationFactor u #$Meter ?N)'),
     '(new-cyc-query (list #$evaluate (quote ?X) (list #$QuantityConversionFn #$Meter (list *u* 2))) *m*)',
     '(new-cyc-query (list #$evaluate (quote ?X) (list #$QuantityConversionFn *u* (list #$Meter 6))) *m*)',
     Q('(#$greaterThan (u 1) (#$Meter 2))'),Q('(#$greaterThan (#$Meter 2) (u 1))'),Q('(#$quantitySubsumes (u 1) (#$Meter 3))'))
step('unitun',U('(#$unitMultiplicationFactor u #$Meter 3)',UV),'(new-cyc-query (list #$evaluate (quote ?X) (list #$QuantityConversionFn #$Meter (list *u* 2))) *m*)',Q('(#$greaterThan (u 1) (#$Meter 2))'))
# the date predicates whose hook is add-temporal-relation
step('dates',A('(#$birthDate per (#$YearFn 1950))'),A('(#$dateOfDeath per (#$YearFn 2010))'),Q('(#$birthDate per ?D)'),Q('(#$startingDate per ?D)'),Q('(#$endingDate per ?D)'),Q('(#$temporallySubsumes (#$YearFn 1950) (#$StartFn per))'),
     Q('(#$startsAfterEndingOf per (#$YearFn 1940))'),Q('(#$endsAfterEndingOf (#$YearFn 2020) per)'),Q('(#$temporallyIntersects per (#$YearFn 1980))'),Q('(#$temporallySubsumes per (#$YearFn 1980))'))
step('events',A('(#$startingDate e1 (#$YearFn 2001))'),A('(#$endingDate e1 (#$YearFn 2002))'),A('(#$dateOfEvent e2 (#$YearFn 2005))'),Q('(#$startsAfterEndingOf e2 e1)'),Q('(#$temporallyDisjoint e1 e2)'),Q('(#$dateOfEvent e2 ?D)'),Q('(#$startingDate e2 ?D)'),
     Q('(#$temporallySubsumes (#$YearFn 2005) e2)'),Q('(#$startsAfterEndingOf e2 (#$YearFn 2002))'),Q('(#$endsAfterEndingOf e2 e1)'))
step('relations',A('(#$startsAfterEndingOf a b)'),Q('(#$startsAfterEndingOf a b)'),Q('(#$endsAfterEndingOf a b)'),Q('(#$temporallyDisjoint a b)'),Q('(#$startsAfterStartingOf a b)'),Q('(#$not (#$temporallyIntersects a b))'),
     A('(#$cotemporal b c)'),Q('(#$cotemporal c b)'),Q('(#$temporallyCooriginating b c)'),Q('(#$temporallyCoterminal b c)'),Q('(#$startsAfterEndingOf a c)'),Q('(#$temporalBoundsIdentical b c)'))
# after-wff-constraint-satisfied is on #$isa, #$genls and #$quotedIsa: does a fact
# refused for its type come in by itself once the type is given?
step('wffsat',A('(#$arg1Isa q k)',UV),A('(q b c)'),Q('(q b c)'),A('(#$isa b k)',UV),Q('(q b c)'),Q('(#$ist-Asserted ?M (q b c))','#$EverythingPSC'),A('(q b c)'),Q('(q b c)'),U('(#$isa b k)',UV),Q('(q b c)'),Q('(#$ist-Asserted ?M (q b c))','#$EverythingPSC'))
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

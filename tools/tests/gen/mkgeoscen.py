import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='geoscen'
terms=[(n,'ClycGs'+n.capitalize()) for n in 'reg cty ctr cnt eu af fr de ch eg par lyo ber mun brn cai m m2'.split()]+[(n,'clycGs'+n.capitalize()) for n in 'inreg borders capital near pop big landlocked coastal'.split()]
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


setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa m2 #$Microtheory)',UV),A('(#$genlMt m2 m)',UV)]
setup+=[A('(#$isa %s #$Collection)'%c,UV) for c in 'reg cty ctr cnt'.split()]+[A('(#$genls %s reg)'%c,UV) for c in 'cty ctr cnt'.split()]
setup+=[A('(#$disjointWith cty ctr)',UV),A('(#$disjointWith ctr cnt)',UV),A('(#$disjointWith cty cnt)',UV)]
for b_ in 'inreg borders capital near'.split():
    setup+=[A('(#$isa %s #$BinaryPredicate)'%b_,UV),A('(#$arg1Isa %s reg)'%b_,UV),A('(#$arg2Isa %s reg)'%b_,UV)]
setup+=[A('(#$isa inreg #$TransitiveBinaryPredicate)',UV),A('(#$isa borders #$SymmetricBinaryPredicate)',UV),A('(#$isa borders #$IrreflexiveBinaryPredicate)',UV),A('(#$arg2Isa capital cty)',UV),A('(#$arg1Isa capital ctr)',UV),A('(#$arg2Format capital #$SingleEntry)',UV)]
setup+=[A('(#$isa pop #$BinaryPredicate)',UV),A('(#$arg1Isa pop reg)',UV),A('(#$arg2Isa pop #$Integer)',UV),A('(#$isa big #$UnaryPredicate)',UV),A('(#$arg1Isa big reg)',UV),A('(#$isa landlocked #$UnaryPredicate)',UV),A('(#$arg1Isa landlocked ctr)',UV),A('(#$isa coastal #$UnaryPredicate)',UV),A('(#$arg1Isa coastal reg)',UV)]
step('setup',*setup)
facts=[A('(#$isa %s cnt)'%n) for n in 'eu af'.split()]+[A('(#$isa %s ctr)'%n) for n in 'fr de ch eg'.split()]+[A('(#$isa %s cty)'%n) for n in 'par lyo ber mun brn cai'.split()]
for a_,b_ in [('fr','eu'),('de','eu'),('ch','eu'),('eg','af'),('par','fr'),('lyo','fr'),('ber','de'),('mun','de'),('brn','ch'),('cai','eg')]: facts.append(A('(inreg %s %s)'%(a_,b_)))
for a_,b_ in [('fr','de'),('fr','ch'),('de','ch')]: facts.append(A('(borders %s %s)'%(a_,b_)))
for a_,b_ in [('fr','par'),('de','ber'),('ch','brn'),('eg','cai')]: facts.append(A('(capital %s %s)'%(a_,b_)))
for n_,p_ in [('par',2100),('lyo',500),('ber',3600),('mun',1500),('brn',130),('cai',9500),('fr',67000),('de',83000),('ch',8600),('eg',100000)]: facts.append(A('(pop %s %d)'%(n_,p_)))
facts+=[A('(coastal fr)'),A('(coastal de)'),A('(coastal eg)'),A('(pop ber 3700)','m2'),A('(#$not (coastal ch))')]
step('facts',*facts)
rules=[A('(#$implies (#$and (pop ?X ?N) (#$greaterThan ?N 2000)) (big ?X))'),
 A('(#$implies (#$and (#$isa ?X ctr) (#$not (coastal ?X))) (landlocked ?X))'),
 A('(#$implies (#$and (borders ?X ?Y) (capital ?X ?A) (capital ?Y ?B)) (near ?A ?B))'),
 A('(#$implies (#$and (inreg ?X ?R) (inreg ?Y ?R) (#$isa ?X cty) (#$isa ?Y cty) (#$different ?X ?Y)) (near ?X ?Y))'),
 A('(#$implies (capital ?X ?Y) (inreg ?Y ?X))','m',FW)]
step('rules',*rules)
D2='(:max-transformation-depth 2)'
def N(q,ds=(D1,D2),mt='m'): return [Q(q,mt)]+[Q(q,mt,d) for d in ds]
step('inreg',*N('(inreg ?X eu)',()),*N('(inreg par ?X)',()),*N('(inreg par eu)',()),*N('(#$and (inreg ?X eu) (#$isa ?X cty))',()),*N('(#$and (inreg ?X eu) (#$isa ?X ctr))',()),*N('(#$and (#$isa ?C cty) (inreg ?C ?K) (#$isa ?K cnt))',()),*N('(#$not (inreg par af))',()),*N('(#$and (inreg ?X ?Y) (inreg ?Y ?Z))',()),U('(inreg fr eu)'),*N('(inreg ?X eu)',()),A('(inreg fr eu)'),*N('(inreg ?X eu)',()))
step('borders',*N('(borders fr ?X)',()),*N('(borders ?X fr)',()),*N('(borders ch fr)',()),*N('(borders ?X ?Y)',()),*N('(#$not (borders fr fr))',()),*N('(#$and (borders fr ?X) (borders ?X ?Y) (#$different ?Y fr))',()),*N('(#$and (#$isa ?X ctr) (#$unknownSentence (borders ?X ?Y)))',()),*N('(near ?X ?Y)',(D1,)),*N('(near par ?X)',(D1,)),*N('(near ?X cai)',(D1,)))
step('pops',*N('(big ?X)',(D1,)),*N('(#$and (big ?X) (#$isa ?X cty))',(D1,)),*N('(#$and (#$isa ?X cty) (pop ?X ?N) (#$unknownSentence (#$thereExists ?Y (#$thereExists ?K (#$and (#$isa ?Y cty) (pop ?Y ?K) (#$greaterThan ?K ?N))))))',()),*N('(#$and (capital ?C ?X) (pop ?X ?N) (pop ?C ?K) (#$evaluate ?R (#$QuotientFn ?K ?N)) (#$greaterThan ?R 30))',()),*N('(pop ber ?N)',(),'m2'),*N('(big ber)',(D1,),'m2'),*N('(#$and (pop ?X ?N) (pop ?Y ?N) (#$different ?X ?Y))',()),*N('(#$extentCardinality (#$TheSetOf ?X (#$and (#$isa ?X cty) (inreg ?X eu))) ?N)',()),*N('(landlocked ?X)',(D1,)),*N('(#$not (landlocked fr))',(D1,)),*N('(landlocked ch)',(D1,)))
step('capitals',A('(capital fr lyo)'),*N('(capital fr ?X)',()),*N('(#$not (capital fr lyo))',()),*N('(#$not (capital fr ?X))',()),A('(capital par fr)'),A('(capital eu par)'),*N('(#$and (capital ?C ?X) (inreg ?X ?C))',()),*N('(#$isa par ?X)',()),*N('(#$and (#$isa ?X cty) (#$unknownSentence (capital ?C ?X)))',()),*N('(#$and (capital ?C ?X) (borders ?C ?D) (capital ?D ?Y) (pop ?X ?N) (pop ?Y ?K) (#$greaterThan ?N ?K))',()))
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

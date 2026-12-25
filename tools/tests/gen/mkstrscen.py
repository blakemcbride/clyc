import re,sys
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='strscen'
terms=[(n,'ClycSt'+n.capitalize()) for n in 'm person dept ann bob cal dee eve fay eng ops'.split()]+[(n,'clycSt'+n.capitalize()) for n in 'fullname email nick badge shout login initial roomstr roomlabel taglabel namelen room indept depttag before namesake sameinitial longname internal nonprofit plainnick external upstairs'.split()]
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


D2='(:max-transformation-depth 2)'
D3='(:max-transformation-depth 3)'
def NS(*qs,mt='m'): return [Q(q,mt) for q in qs]
setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa person #$Collection)',UV),A('(#$genls person #$Individual)',UV),A('(#$isa dept #$Collection)',UV)]
def bp(p,a,b): return [A('(#$isa %s #$BinaryPredicate)'%p,UV),A('(#$arg1Isa %s %s)'%(p,a),UV),A('(#$arg2Isa %s %s)'%(p,b),UV)]
STR='#$CharacterString'
for p_ in 'fullname email nick badge shout login initial roomstr roomlabel taglabel'.split(): setup+=bp(p_,'person',STR)
setup+=bp('namelen','person','#$Integer')+bp('room','person','#$Integer')+bp('indept','person','dept')+bp('depttag','dept',STR)+bp('before','person','person')+bp('namesake','person','person')+bp('sameinitial','person','person')
for u_ in 'longname internal nonprofit plainnick external upstairs'.split(): setup+=[A('(#$isa %s #$UnaryPredicate)'%u_,UV),A('(#$arg1Isa %s person)'%u_,UV)]
step('setup',*setup)
facts=[A('(#$isa %s person)'%p_) for p_ in 'ann bob cal dee eve fay'.split()]+[A('(#$isa %s dept)'%d_) for d_ in 'eng ops'.split()]
facts+=[A('(#$nameString ann "Ann Lee")'),A('(#$nameString bob "Robert Oppenheim")'),A('(fullname cal "Calvin de la Cruz")'),A('(fullname dee "Ann Lee")'),A('(fullname eve "eve adams")'),A('(#$givenNames fay "Fay")'),
 A('(nick ann "Annie")'),A('(nick bob "Bob")'),A('(nick cal "Calvin")'),A('(nick dee "ann")'),A('(nick eve "")'),A('(nick fay "Fay")'),
 A('(email ann "ann@acme.com")'),A('(email bob "bob@Acme.com")'),A('(email cal "cal@charity.org")'),A('(email dee "dee@acme.org")'),A('(email eve "eve@example.net")'),
 A('(indept ann eng)'),A('(indept bob eng)'),A('(indept cal ops)'),A('(indept dee ops)'),A('(depttag eng "ENG")'),A('(depttag ops "Ops")'),
 A('(roomstr ann "101")'),A('(roomstr bob "250")'),A('(roomstr cal "0312")'),A('(roomstr dee "twelve")')]
step('facts',*facts)
RS=['(#$implies (#$and (#$isa ?P person) (#$nameString ?P ?N)) (fullname ?P ?N))',
'(#$implies (#$and (fullname ?P ?N) (#$evaluate ?L (#$LengthOfStringFn ?N))) (namelen ?P ?L))',
'(#$implies (#$and (namelen ?P ?L) (#$greaterThan ?L 9)) (longname ?P))',
'(#$implies (#$and (fullname ?P ?N) (#$evaluate ?U (#$StringUpcaseFn ?N))) (shout ?P ?U))',
'(#$implies (#$and (nick ?P ?K) (indept ?P ?D) (depttag ?D ?T) (#$evaluate ?S (#$ConcatenateStringsFn ?T "-" ?K))) (badge ?P ?S))',
'(#$implies (#$and (email ?P ?E) (#$substring "@acme" ?E)) (internal ?P))',
'(#$implies (#$and (email ?P ?E) (#$suffixSubstring ".org" ?E)) (nonprofit ?P))',
'(#$implies (#$and (fullname ?P ?N) (nick ?P ?K) (#$prefixSubstring ?K ?N)) (plainnick ?P))',
'(#$implies (#$and (fullname ?A ?N) (fullname ?B ?M) (#$stringPrecedes ?N ?M)) (before ?A ?B))',
'(#$implies (#$and (nick ?P ?K) (#$evaluate ?D (#$StringDowncaseFn ?K)) (#$evaluate ?L (#$ConcatenateStringsFn ?D "@acme.com"))) (login ?P ?L))',
'(#$implies (#$and (fullname ?A ?N) (fullname ?B ?N) (#$different ?A ?B)) (namesake ?A ?B))',
'(#$implies (#$and (email ?P ?E) (#$unknownSentence (#$substring-CaseInsensitive "ACME" ?E))) (external ?P))',
'(#$implies (#$and (nick ?P ?K) (#$evaluate ?S (#$SubstringFn ?K 0 1))) (initial ?P ?S))',
'(#$implies (#$and (initial ?A ?S) (initial ?B ?S) (#$different ?A ?B)) (sameinitial ?A ?B))',
'(#$implies (#$and (roomstr ?P ?S) (#$evaluate ?N (#$StringToIntegerFn ?S))) (room ?P ?N))',
'(#$implies (#$and (room ?P ?N) (#$greaterThan ?N 200)) (upstairs ?P))',
'(#$implies (#$and (room ?P ?N) (#$evaluate ?S (#$ConcatenateStringsFn "R" (#$IntegerToStringFn ?N)))) (roomlabel ?P ?S))',
'(#$implies (#$and (indept ?P ?D) (depttag ?D ?T) (#$evaluate ?L (#$StringDowncaseFn ?T))) (taglabel ?P ?L))']
for i_,r_ in enumerate(RS): step('r%d'%i_,A(r_))
ALL=['(fullname ?P ?N)','(namelen ?P ?L)','(longname ?P)','(shout ?P ?U)','(badge ?P ?S)','(internal ?P)','(nonprofit ?P)','(plainnick ?P)','(before ?A ?B)','(login ?P ?L)','(namesake ?A ?B)','(external ?P)','(initial ?P ?S)','(sameinitial ?A ?B)','(room ?P ?N)','(upstairs ?P)','(roomlabel ?P ?S)','(taglabel ?P ?L)']
def allq(mt='m',ds=(D1,D2,D3)):
    fs=[]
    for q in ALL: fs+=[Q(q,mt,d) for d in ds]
    return fs
h=len(ALL)//2
step('all1',*allq()[:h*3])
step('all2',*allq()[h*3:])
CL=['(fullname ann "Ann Lee")','(fullname ann "ann lee")','(fullname ?P "Ann Lee")','(shout bob "ROBERT OPPENHEIM")','(shout ?P "ANN LEE")','(badge ann "ENG-Annie")','(badge ?P "Ops-ann")','(badge cal ?S)','(login ?P "bob@acme.com")','(login eve ?L)','(namelen cal 17)','(namelen ?P 8)','(initial eve ?S)','(initial ?P "A")','(initial ?P "a")','(room cal 312)','(room dee ?N)','(roomlabel bob "R250")','(taglabel ?P "ops")','(namesake ann dee)','(before ann bob)','(before eve ann)','(before ann dee)']
step('closed',*[Q(q,'m',D3) for q in CL])
EV=['(#$evaluate ?X (#$ConcatenateStringsFn "a" "b" "c"))','(#$evaluate ?X (#$LengthOfStringFn ""))','(#$evaluate ?X (#$StringUpcaseFn "MiXed 12"))','(#$evaluate ?X (#$SubstringFn "hello" 1 3))','(#$evaluate ?X (#$StringToIntegerFn "042"))','(#$evaluate ?X (#$IntegerToStringFn 7))','(#$substring "ell" "hello")','(#$substring "ELL" "hello")','(#$substring-CaseInsensitive "ELL" "hello")','(#$prefixSubstring "he" "hello")','(#$suffixSubstring "lo" "hello")','(#$stringPrecedes "abc" "abd")','(#$stringPrecedes "B" "a")','(#$stringPrecedes-CaseInsensitive "B" "a")','(#$equals "a" "a")','(#$equals "a" "A")','(#$different "a" "A")','(#$substring ?X "ab")','(#$not (#$substring "z" "hello"))','(#$evaluate "AB" (#$StringUpcaseFn "ab"))','(#$evaluate "ab" (#$StringUpcaseFn "ab"))']
step('eval',*NS(*EV))
step('edit',U('(fullname dee "Ann Lee")'),A('(fullname dee "Deirdre O Shea")'),U('(nick bob "Bob")'),A('(nick bob "robert")'),A('(email fay "FAY@ACME.COM")'),U('(depttag ops "Ops")'),A('(depttag ops "OPS")'),A('(roomstr dee "12")'),*allq(ds=(D2,)))
step('edit3',*allq(ds=(D3,)))
step('bad',A('(fullname ann 17)'),A('(namelen ann "seven")'),A('(nick "Ann" ann)'),A('(fullname ann "Ann Lee")'),A('(fullname ann "Ann  Lee")'),Q('(fullname ann ?N)','m',D2),Q('(namesake ?A ?B)','m',D2))
step('killed','(cyc-kill *nick*)','(csetq *nick* (cyc-create-new-ephemeral "clycStNick"))',*allq(ds=(D2,)),'(cyc-kill *bob*)','(csetq *bob* (cyc-create-new-ephemeral "ClycStBob"))',*allq(ds=(D2,)))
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

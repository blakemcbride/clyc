def AB(q,p='',mt='m',d=1): return '(abq (multiple-value-list (new-cyc-query %s %s (quote (:max-transformation-depth %d :abduction-allowed? t %s)))))'%(S(q),emit(mt),d,p)
setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV)]
setup+=[A('(#$isa %s #$Collection)'%c,UV) for c in 'thing animal plant secret'.split()]+[A('(#$genls thing #$Individual)',UV),A('(#$genls animal thing)',UV),A('(#$genls plant thing)',UV),A('(#$genls secret thing)',UV),A('(#$disjointWith animal plant)',UV),A('(#$isa secret #$NonAbducibleCollection)',UV)]
def up(p,a='thing'): return [A('(#$isa %s #$UnaryPredicate)'%p,UV),A('(#$arg1Isa %s %s)'%(p,a),UV)]
def bp(p,a,b): return [A('(#$isa %s #$BinaryPredicate)'%p,UV),A('(#$arg1Isa %s %s)'%(p,a),UV),A('(#$arg2Isa %s %s)'%(p,b),UV)]
for u_ in 'p r q w z u nap fed'.split(): setup+=up(u_)
setup+=up('grows','plant')+bp('s','thing','animal')+bp('eats','animal','plant')+bp('hid','thing','secret')+bp('na2','thing','thing')+bp('age','thing','#$Integer')
setup+=[A('(#$isa nap #$NonAbduciblePredicate)',UV),A('(#$notAbducibleForArg na2 2)',UV)]
step('setup',*setup)
facts=[A('(#$isa %s thing)'%x) for x in 'a b c'.split()]+[A('(#$isa d1 animal)'),A('(#$isa f1 plant)'),A('(p a)'),A('(p c)'),A('(#$not (r c))'),A('(s a d1)'),A('(u b)')]
step('facts',*facts)
RS=['(#$implies (#$and (p ?X) (r ?X)) (q ?X))','(#$implies (#$and (s ?X ?Y) (eats ?Y ?F)) (w ?X))','(#$implies (#$and (p ?X) (u ?X)) (z ?X))','(#$implies (#$and (eats ?A ?F) (grows ?F)) (fed ?A))']
step('rules',*[A(r) for r in RS])
QS=['(q a)','(q ?X)','(r a)','(r ?X)','(r c)','(#$not (r a))','(#$not (r c))','(#$not (p a))','(s a ?Y)','(s ?X d1)','(s ?X ?Y)','(q b)','(q c)','(#$and (p ?X) (r ?X))','(w a)','(w ?X)','(z a)','(z ?X)',
'(nap a)','(nap ?X)','(na2 a ?Y)','(na2 ?X a)','(na2 a b)','(hid a ?S)','(hid ?X ?S)','(eats d1 ?F)','(eats ?A f1)','(eats f1 ?X)','(eats d1 d1)','(fed d1)','(fed ?A)','(grows f1)','(grows d1)','(age a ?N)','(age a 5)',
'(#$isa a animal)','(#$isa d1 plant)','(#$isa ?X animal)','(#$isa a ?C)','(#$genls animal plant)','(#$and (s a ?Y) (eats ?Y ?F))','(#$and (r a) (#$not (r a)))','(#$or (r a) (u a))','(#$different a b)','(#$equals a b)','(#$greaterThan 1 2)','(#$thereExists ?Y (s b ?Y))']
def ask(tag,mt='m'):
    for d in (0,1):
        fs=[AB(q,'',mt,d) for q in QS]
        for k in range(0,len(fs),6): step('%s%d%d'%(tag,d,k//6),*fs[k:k+6])
    step(tag+'n',*[Q(q,mt,D1) for q in QS[:12]])
    step(tag+'s',*['(sort (mapcar (function prin1-to-string) (mapcar (function abs1) (mapcar (function second) (new-cyc-query %s %s (quote (:max-transformation-depth 1 :abduction-allowed? t :return :bindings-and-supports)))))) (function string<))'%(S(q),emit(mt)) for q in ['(q a)','(q b)','(r a)','(w a)','(z a)','(fed d1)']])
ask('t')
step('c1',A('(r a)'),A('(#$nonAbducibleRule ?R)') if False else A('(u a)'),U('(p c)'),A('(#$isa b animal)'))
ask('u')

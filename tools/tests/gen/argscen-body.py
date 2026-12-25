D2='(:max-transformation-depth 2)'
def AA(s,sups,mt='m',extra=''): return '(cyc-add-argument %s (list %s) %s%s)'%(S(s),' '.join(S(x) for x in sups),emit(mt),extra)
def RA(s,sups,mt='m'): return '(cyc-remove-argument %s (list %s) %s)'%(S(s),' '.join(S(x) for x in sups),emit(mt))
def RALL(s,mt='m'): return '(cyc-remove-all-arguments %s %s)'%(S(s),emit(mt))
setup=[A('(#$isa m #$Microtheory)',UV),A('(#$genlMt m #$BaseKB)',UV),A('(#$isa m2 #$Microtheory)',UV),A('(#$genlMt m2 m)',UV),A('(#$isa item #$Collection)',UV)]
for u_ in 'tested passed certified shipped flagged held ok ready'.split(): setup+=[A('(#$isa %s #$UnaryPredicate)'%u_,UV),A('(#$arg1Isa %s item)'%u_,UV)]
setup+=[A('(#$isa dep #$BinaryPredicate)',UV),A('(#$arg1Isa dep item)',UV),A('(#$arg2Isa dep item)',UV)]
step('setup',*setup)
its='a b c d e f g h'.split()
facts=[A('(#$isa w%s item)'%x) for x in its]+[A('(tested w%s)'%x) for x in 'abcdfgh']+[A('(passed w%s)'%x) for x in 'abdg']+[A('(tested we)','m2'),A('(dep wa wb)'),A('(dep wg wh)')]
step('facts',*facts)
F1='(#$implies (certified ?X) (shipped ?X))'
F2='(#$implies (#$and (shipped ?X) (dep ?X ?Y)) (flagged ?Y))'
B1='(#$implies (passed ?X) (ok ?X))'
B2='(#$implies (#$and (ok ?X) (#$unknownSentence (held ?X))) (ready ?X))'
step('rules',A(F1,'m',FW),A(F2,'m',FW),A(B1),A(B2))
ALL=[('(tested ?X)',D1),('(certified ?X)',D1),('(shipped ?X)',D1),('(flagged ?X)',D1),('(ok ?X)',D1),('(ready ?X)',D2),('(#$assertedSentence (certified ?X))',''),('(#$assertedSentence (shipped ?X))',''),('(#$assertedSentence (ok ?X))',''),('(#$not (held ?X))',D1),('(dep ?X ?Y)',D1)]
def allq(mt='m'): return [Q(q,mt,d) for q,d in ALL]
step('base',*allq())
step('a1',AA('(certified wa)',['(tested wa)','(passed wa)']),*allq())
step('a2',U('(tested wa)'),*allq(),A('(tested wa)'),*allq())
step('a3',AA('(certified wb)',['(tested wb)']),AA('(certified wb)',['(passed wb)']),*allq(),U('(tested wb)'),*allq(),U('(passed wb)'),*allq(),A('(tested wb)'),A('(passed wb)'))
step('a4',A('(certified wc)'),AA('(certified wc)',['(tested wc)']),*allq(),U('(certified wc)'),*allq(),RA('(certified wc)',['(tested wc)']),*allq())
step('a5',AA('(ok wd)',[B1,'(passed wd)']),*allq(),U(B1),*allq(),A(B1),*allq())
step('a6',AA('(certified we)',['(tested we)']),AA('(certified wh)',['(passed wh)']),AA('(certified we)',['(tested we)'],'m2'),*allq(),*allq('m2'))
step('a7',AA('(certified wf)',['(tested wf)'],'m',' nil t'),AA('(certified wh)',['(passed wh)'],'m',' nil t'),AA('(certified wf)',['(tested wf)'],'m',' nil nil'),*allq())
step('a8',AA('(dep wf wd)',['(tested wf)']),*allq(),RA('(dep wf wd)',['(tested wf)']),*allq(),RA('(dep wf wd)',['(tested wf)']))
step('a9',AA('(certified wg)',['(tested wg)']),A('(shipped wg)'),*allq(),RALL('(shipped wg)'),*allq(),RALL('(certified wg)'),*allq())
step('a10',AA('(#$not (held wa))',['(tested wa)']),A('(held wd)'),*allq(),U('(tested wa)'),*allq(),A('(tested wa)'))
step('a11',AA('(certified "x")',['(tested wa)']),AA('(certified wa)',[]),AA('(certified wa)',['(tested wa)']),AA('(certified wa)',['(tested wa)']),RA('(certified wa)',['(passed wa)']),*allq(),RA('(certified wa)',['(tested wa)']),*allq())
step('a12',AA('(certified wh)',['(tested wh)','(dep wg wh)']),*allq(),'(cyc-kill *wg*)','(csetq *wg* (cyc-create-new-ephemeral "ClycArIg"))',*allq())
step('a13',AA('(certified wd)',['(tested wd)']),'(cyc-kill *tested*)','(csetq *tested* (cyc-create-new-ephemeral "clycArTested"))',*allq(),*allq('m2'))

#!/usr/bin/env python3
# mkevdate.py: writes evdate-steps.txt, evdate-clyc.lisp and evdate-server.subl
# into tools/tests. Events with dates (dated within a year or a month, with a
# starting and an ending date, with one of the two, with none) and every time
# relation between pairs of them and between an event and a date, asked for
# and for its negation at depths 0 and 1. With Clyc's extensions off this is
# compared with the server (steps-test.sh evdate); with the group
# :event-dates on it is the test of that extension (evdateext-test.sh).
import os
T=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..')
names=[('m','ClycEvM')]+[('e%d'%i,'ClycEvE%d'%i) for i in range(1,10)]
Y=lambda y:'(list #$YearFn %d)'%y
M=lambda m,y:'(list #$MonthFn #$%s (list #$YearFn %d))'%(m,y)
facts=[('dateOfEvent','e1',Y(1999)),('dateOfEvent','e2',Y(2005)),('dateOfEvent','e3',Y(1999)),
       ('startingDate','e4',Y(1990)),('endingDate','e4',Y(2010)),
       ('dateOfEvent','e5',M('March',1999)),
       ('startingDate','e7',Y(2001)),('endingDate','e8',Y(1995)),
       ('startingDate','e9',M('June',1999)),('endingDate','e9',M('June',2005))]
rels=['startsAfterEndingOf','startsAfterStartingOf','endsAfterEndingOf','endsAfterStartingOf','temporallySubsumes','temporallyIntersects','temporallyDisjoint','cotemporal','contiguousAfter','startsDuring','endsDuring','temporalBoundsContain','temporallyCoterminal','temporallyCooriginating','overlapsStart']
ev=lambda n:'*%s*'%n
pairs=[('e2','e1'),('e1','e2'),('e1','e3'),('e4','e2'),('e2','e4'),('e4','e1'),('e5','e1'),('e1','e5'),('e1','e6'),('e6','e1'),
       ('e7','e8'),('e8','e7'),('e7','e1'),('e1','e7'),('e8','e2'),('e9','e1'),('e9','e2'),('e4','e9'),('e9','e4'),('e1','e1')]
dpairs=[('e2',Y(2000)),(Y(2000),'e2'),('e1',Y(1999)),(Y(1999),'e1'),('e4',Y(2000)),(Y(2000),'e4'),('e5',Y(1999)),(Y(1999),'e5'),('e7',Y(1990)),(Y(2020),'e8'),('e6',Y(2000)),(Y(1999),Y(2005))]
def term(x): return ev(x) if not x.startswith('(') else x
steps=[]
for v,n in names: steps.append('(csetq *%s* (cyc-create-new-ephemeral "%s"))'%(v,n))
setup=['(cyc-assert (list #$isa *m* #$Microtheory) #$UniversalVocabularyMt)','(cyc-assert (list #$genlMt *m* #$BaseKB) #$UniversalVocabularyMt)']
setup+=['(cyc-assert (list #$isa *e%d* #$Event) *m*)'%i for i in range(1,10)]
steps.append('(print (list :setup %s))'%' '.join(setup))
steps.append('(print (list :facts %s))'%' '.join('(cyc-assert (list #$%s *%s* %s) *m*)'%(p,e,d) for p,e,d in facts))
def q(sent,depth): return '(fif (new-cyc-query %s *m* (quote (:max-transformation-depth %d :max-time 20))) 1 0)'%(sent,depth)
k=0
for a,b in pairs+dpairs:
    for depth in (0,1):
        parts=[]
        for r in rels:
            s='(list #$%s %s %s)'%(r,term(a),term(b))
            parts.append(q(s,depth)); parts.append(q('(list #$not %s)'%s,depth))
        steps.append('(print (list :p%02dd%d (list %s)))'%(k,depth,' '.join(parts)))
    k+=1
# open questions: which events come after e1, which dates
steps.append('(print (list :open (length (new-cyc-query (list #$startsAfterEndingOf (quote ?X) *e1*) *m* (quote (:max-transformation-depth 0)))) (length (new-cyc-query (list #$and (list #$isa (quote ?X) #$Event) (list #$startsAfterEndingOf (quote ?X) *e1*)) *m* (quote (:max-transformation-depth 0 :max-time 30))))))')
steps.append('(print (list :kill %s))'%' '.join('(cyc-kill *%s*)'%v for v,n in names))
open(os.path.join(T,'evdate-steps.txt'),'w').write('\n'.join(steps)+'\n')
open(os.path.join(T,'evdate-server.subl'),'w').write('\n'.join(steps)+'\n')
head=['(in-package :clyc)',';; The same steps as evdate-server.subl, both made from evdate-steps.txt. Compare the (:TAG ...) lines.',
 '(setf *inference-debug?* nil *print-circle* nil *print-pretty* nil *read-default-float-format* (quote double-float))',
 "(defmacro pr (form) `(handler-case (print ,form) (error (e) (print (list :error ',(second form) (remove #\\Newline (princ-to-string e)))))))",
 ' '.join('(defvar *%s* nil)'%v for v,n in names)]
body=[s.replace('(print (list :','(pr (list :') for s in steps]
open(os.path.join(T,'evdate-clyc.lisp'),'w').write('\n'.join(head+body)+'\n')
print(len(steps),'steps,',len(pairs+dpairs),'pairs,',len(rels),'relations')

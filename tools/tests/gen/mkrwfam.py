# rwfam: :rewrite-allowed? on the three pairs of equivalent predicates the
# rewrite modules know. Writes rwfam-steps.txt, -clyc.lisp, -server.subl.
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='rwfam'
terms='m e1 e2 e3 e4 g1 g2 t1 t2'.split()
UV='#$UniversalVocabularyMt'
body=['(csetq *%s* (cyc-create-new-ephemeral "ClycRw%s"))'%(k,k.capitalize()) for k in terms]
st=['(cyc-assert (list #$isa *m* #$Microtheory) %s)'%UV,'(cyc-assert (list #$genlMt *m* #$BaseKB) %s)'%UV]
for e in 'e1 e2 e3 e4'.split(): st+=['(cyc-assert (list #$isa *%s* #$Collection) %s)'%(e,UV),'(cyc-assert (list #$genls *%s* #$Event) %s)'%(e,UV)]
for g in 'g1 g2'.split(): st+=['(cyc-assert (list #$isa *%s* #$Collection) %s)'%(g,UV),'(cyc-assert (list #$genls *%s* #$Group) %s)'%(g,UV)]
for t in 't1 t2'.split(): st+=['(cyc-assert (list #$isa *%s* #$Collection) %s)'%(t,UV),'(cyc-assert (list #$genls *%s* #$Individual) %s)'%(t,UV)]
body.append('(pr (list :setup %s))'%' '.join(st))
fa=['(cyc-assert (list #$subSituationTypes *e1* *e2*) *m*)','(cyc-assert (list #$relationAllExists #$subSituations *e3* *e4*) *m*)','(cyc-assert (list #$subEventTypes *e1* *e3*) *m*)','(cyc-assert (list #$relationAllExists #$subEvents *e2* *e4*) *m*)','(cyc-assert (list #$groupTypeMemberType *g1* *t1*) *m*)','(cyc-assert (list #$relationAllInstance #$groupMemberType *g2* *t2*) *m*)']
body.append('(pr (list :facts %s))'%' '.join(fa))
qs=["(list #$relationAllExists #$subSituations *e1* *e2*)","(list #$subSituationTypes *e3* *e4*)","(list #$relationAllExists #$subEvents *e1* *e3*)","(list #$subEventTypes *e2* *e4*)","(list #$relationAllInstance #$groupMemberType *g1* *t1*)","(list #$groupTypeMemberType *g2* *t2*)",
"(list #$subSituationTypes *e3* (quote ?X))","(list #$groupTypeMemberType (quote ?G) *t2*)","(list #$subSituationTypes *e1* *e4*)","(list #$relationAllExists #$subEvents *e4* *e2*)"]
ps=["(:max-transformation-depth 0)","(:max-transformation-depth 0 :rewrite-allowed? t)","(:max-transformation-depth 0 :rewrite-allowed? nil)","(:max-transformation-depth 1)","(:max-transformation-depth 1 :rewrite-allowed? t)"]
for k,q in enumerate(qs):
    body.append("(pr (list :r%d %s (rws (new-cyc-query %s *m* (quote (:max-transformation-depth 0 :rewrite-allowed? t :return :supports))))))"%(k,' '.join("(qh (multiple-value-list (new-cyc-query %s *m* (quote %s))))"%(q,p) for p in ps),q))
body.append('(pr (list :kill %s))'%' '.join('(cyc-kill *%s*)'%t for t in terms))
open(T+name+'-steps.txt','w').write('\n'.join(body)+'\n')
hdr=['(in-package :clyc)',';; The same steps as %s-server.subl, both made from %s-steps.txt. Compare the (:TAG ...) lines.'%(name,name),
'(setf *inference-debug?* nil *print-circle* nil *print-pretty* nil)',
"(defmacro pr (form) `(handler-case (print ,form) (error (e) (print (list :error ',(second form) (remove #\\Newline (princ-to-string e)))))))",
' '.join('(defvar *%s* nil)'%v for v in terms),
'(defun qh (r) (list (length (first r)) (second r)))',
# the supports of the first answer: assertions as :as, HL supports by module and sentence
"(defun rw1 (s) (if (assertion-p s) :as (list (first s) (second s))))","(defun rws (r) (mapcar #'rw1 (first r)))"]
open(T+name+'-clyc.lisp','w').write('\n'.join(hdr+body)+'\n')
sub=['(define qh (r) (ret (list (length (first r)) (second r))))',"(define rw1 (s) (ret (fif (assertion-p s) :as (list (first s) (second s)))))","(define rws (r) (ret (mapcar #'rw1 (first r))))"]
open(T+name+'-server.subl','w').write('\n'.join(sub+[l.replace('(pr ','(print ',1) if l.startswith('(pr ') else l for l in body])+'\n(halt-cyc-image)\n')

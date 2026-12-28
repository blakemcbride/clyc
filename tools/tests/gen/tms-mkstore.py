# mkstore.py CUT QTAG DEPTH OUT : the cut's question asked browsable on both systems, every problem printed
import sys,re
import os; S=os.environ.get('TMS_SCRATCH','/tmp/tms-scratch')+'/'
cut,qt,depth,out=sys.argv[1:5]
for ext in ('subl','lisp'):
    L=open(S+cut+'.'+ext).read().split('\n')
    k=[i for i,l in enumerate(L) if '(list :%s '%qt in l][0]
    m=re.search(r"\(callf \(quote new-cyc-query\) \(list (.*) (\*m[ab]?\*) \(quote \(:max-transformation-depth",L[k])
    q,mt=m.group(1),m.group(2)
    if ext=='subl':
        new=['(csetq *r* (multiple-value-list (new-cyc-query %s %s (quote (:max-transformation-depth %s :browsable? t)))))'%(q,mt,depth),
             '(print (list :ANS (first *r*) (second *r*)))','(csetq *inf* (third *r*))',
             '(cdotimes (i 400) (clet ((p (find-problem-by-id (inference-problem-store *inf*) i))) (pwhen p (print (list :PROB i p (problem-proof-count p) (problem-min-transformation-depth p *inf*))))))',
             '(cdotimes (i 400) (clet ((p (find-problem-by-id (inference-problem-store *inf*) i))) (pwhen p (cdolist (st (quote (:possible :executed :discarded))) (do-problem-tactics (tac p :status st) (print (list :TAC i st tac)))))))']
    else:
        new=['(defvar *r* nil) (defvar *inf* nil)','(clear-all-transformation-rule-statistics)','(setf *r* (multiple-value-list (new-cyc-query %s %s (quote (:max-transformation-depth %s :browsable? t)))))'%(q,mt,depth),
             '(print (list :ANS (first *r*) (second *r*)))','(setf *inf* (third *r*))',
             '(dotimes (i 400) (let ((p (find-problem-by-id (inference-problem-store *inf*) i))) (when p (print (list :PROB i (problem-status p) (let ((*print-pretty* nil)) (princ-to-string (problem-query p))) (problem-proof-count p) (problem-min-transformation-depth p *inf*) (let (r) (do-set (l (problem-argument-links p)) (push (list (problem-link-type l) (let (s) (do-problem-link-supporting-mapped-problems (mp l) (push (problem-suid (mapped-problem-problem mp)) s)) s)) r)) r))))))',
             '(dotimes (i 400) (let ((p (find-problem-by-id (inference-problem-store *inf*) i)) (*print-pretty* nil)) (when p (dolist (x (problem-tactics p)) (print (list :TAC i (tactic-status x) (hl-module-name (tactic-hl-module x)) (if (logical-tactic-p x) (ignore-errors (tactic-preference-level x)) (list (ignore-errors (tactic-original-productivity x)) (ignore-errors (tactic-completeness x)))) (ignore-errors (problem-suid (logical-tactic-lookahead-problem x)))))))))']
    L[k:k+1]=new
    open(S+out+'.'+ext,'w').write('\n'.join(L)+'\n')

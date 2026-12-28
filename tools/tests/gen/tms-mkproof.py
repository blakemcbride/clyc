# mkproof.py CUT QTAG DEPTH OUT TAGNAME : the cut's question QTAG asked browsable, its proofs printed as trees
import sys,re
import os; S=os.environ.get('TMS_SCRATCH','/tmp/tms-scratch')+'/'
cut,qt,depth,out=sys.argv[1:5]
s=open(S+cut+'.lisp').read().split('\n')
k=[i for i,l in enumerate(s) if '(pr (list :%s '%qt in l][0]
m=re.search(r"\(callf \(quote new-cyc-query\) \(list (.*) (\*m[ab]?\*) \(quote \(:max-transformation-depth",s[k])
q,mt=m.group(1),m.group(2)
new='''(defvar *inf* nil)
(defun pp-proof (proof depth)
  (let* ((link (proof-link proof)) (prob (proof-supported-problem proof)))
    (format t "~&  PF ~v@T~a P~a d~a ~a ~a ~a~%" (* 2 depth) (problem-link-type link) (problem-suid prob)
            (ignore-errors (problem-min-transformation-depth prob *inf*))
            (let ((*print-pretty* nil)) (princ-to-string (problem-query prob)))
            (if (eq :transformation (problem-link-type link)) (if (clyc-residual-link-motivating-transformation-link link) "RESIDUAL" "RULE") "")
            (proof-bindings proof))
    (dolist (sub (proof-direct-subproofs proof)) (pp-proof sub (1+ depth)))))
(multiple-value-bind (ans halt inf) (new-cyc-query QQQ MMM (quote (:max-transformation-depth DDD :max-time 20 :browsable? t)))
  (setf *inf* inf)
  (format t "~&RUN ~a ~a~%" ans halt)
  (let ((root (find-problem-by-id (inference-problem-store inf) 0)))
    (do-problem-proofs (proof root)
      (format t "~&  PF PROOF ~a~%" (proof-bindings proof))
      (pp-proof proof 0))))'''.replace('QQQ',q).replace('MMM',mt).replace('DDD',depth)
s[k]=new
open(S+out+'.lisp','w').write('\n'.join(s)+'\n')

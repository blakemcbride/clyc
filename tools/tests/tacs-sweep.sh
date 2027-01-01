#!/bin/bash
# tacs-sweep.sh NAME [--server] [STEPS]: the tactics each system makes for the
# query sentences in NAME-queries.txt (asked in #$EverythingPSC at depth 0,
# stopped after STEPS steps, default 1): for every problem of the store each
# tactic with its module, status, productivity and preference level or
# completeness (TACS_DEPTH=1 in the environment asks at rule depth 1).
# it again). Prints the queries where a problem both systems have has
# different tactics, and a count. See notes/planner.md, "The server's
# tactics can be read".
C=/home/blake/Backup/Cyc; T=$C/clyc/tools/tests; n=$1; steps=1
srv=; for a in "${@:2}"; do if [ "$a" = --server ]; then srv=y; else steps=$a; fi; done
W=$(mktemp -d /tmp/clyc-tacs.XXXXXX)
props="(quote (:max-transformation-depth ${TACS_DEPTH:-0} :browsable? t :max-step $steps))"
if [ -n "$srv" ]; then
  $T/check-names.sh $T/$n-queries.txt || exit 1
  { i=0; while IFS= read -r q; do i=$((i+1)); printf '(clet ((*print-length* nil) (*print-level* nil) (inf (third (multiple-value-list (new-cyc-query (quote %s) #$EverythingPSC %s))))) (pwhen inf (cdotimes (j 40) (clet ((p (find-problem-by-id (inference-problem-store inf) j))) (pwhen p (print (list :P %d p)) (cdolist (st (quote (:possible :executed :discarded))) (do-problem-tactics (tac p :status st) (print (list :T %d p st tac)))))))) nil)\n' "$q" "$props" $i $i; done < $T/$n-queries.txt; echo '(halt-cyc-image)'; } > $W/ask.subl
  timeout 1200 $C/opencyc-4.0/start.sh --isolated < $W/ask.subl 2>&1 | head -c 60000000 | grep -a '^(:[PT] ' | sed 's/ *\[Time: [0-9.]* secs\] *$//' | awk '!s[$0]++' > $T/$n-tacs-server.txt
fi
{ echo '(in-package :clyc)'
  echo "(setf *print-pretty* nil *print-circle* nil)"
  echo '(defun tacs-problem-string (p) (format nil "<~a ~a>" (problem-status p) (problem-query p)))'
  i=0; while IFS= read -r q; do i=$((i+1)); printf '(let ((inf (third (multiple-value-list (ignore-errors (new-cyc-query (quote %s) #$EverythingPSC %s)))))) (when inf (dotimes (j 40) (let ((p (find-problem-by-id (inference-problem-store inf) j))) (when p (format t "~&(:P %d ~a)~%%" (tacs-problem-string p)) (dolist (x (problem-tactics p)) (format t "~&(:T %d ~a ~s <~a TACTIC :(~a ~a)>)~%%" (tacs-problem-string p) (tactic-status x) (hl-module-name (tactic-hl-module x)) (if (logical-tactic-p x) nil (ignore-errors (tactic-productivity x))) (if (logical-tactic-p x) (ignore-errors (tactic-preference-level x)) (ignore-errors (tactic-completeness x))))))))))\n' "$q" "$props" $i $i; done < $T/$n-queries.txt; } > $W/ask.lisp
$C/clyc/tools/run-forms.sh $W/ask.lisp 900 100000 2>&1 | grep -a '^(:[PT] ' > $W/clyc.txt
python3 - $T/$n-tacs-server.txt $W/clyc.txt $T/$n-queries.txt <<'Q'
import sys,re,collections
# Clyc answers the four rule macro predicates with one module of its own
NAMES={'REMOVAL-SUBSETOF-THESET-THESET-POS':'REMOVAL-SUBSET-OF-SETS','REMOVAL-NAT-FUNCTION-CHECK-POS':'REMOVAL-NAT-FUNCTION','REMOVAL-NAT-ARGUMENT-CHECK-POS':'REMOVAL-NAT-ARGUMENT','REMOVAL-ADMITTED-ARGUMENT-CHECK-POS':'REMOVAL-ADMITTED-ARGUMENT-CHECK','REMOVAL-NEAREST-ISA-CHECK':'REMOVAL-NEAREST-ISA','REMOVAL-NEAREST-GENLS-FORT-CHECK':'REMOVAL-NEAREST-GENLS','REMOVAL-KNOWN-SENTENCE-POS-GAF':'REMOVAL-KNOWN-SENTENCE','REMOVAL-UNKNOWN-SENTENCE-POS-GAF':'REMOVAL-UNKNOWN-SENTENCE','REMOVAL-MEMBER-OF-LIST-CHECK':'REMOVAL-MEMBER-OF-LIST','REMOVAL-TERM-CHOSEN-POS':'REMOVAL-TERM-CHOSEN','REMOVAL-ADMITTED-SENTENCE-POS':'REMOVAL-ADMITTED-SENTENCE','REMOVAL-CONSISTENT-POS':'REMOVAL-CONSISTENT','REMOVAL-EVALUATE-BIND':'REMOVAL-EVALUATE','REMOVAL-ISA-DEFN-POS':'REMOVAL-ISA-NON-FORT','PRUNE-NON-WFF-CONJUNCTION':'RESIDUAL-TRANSFORMATION-NON-WFF','REMOVAL-MAX-NEGATIONINVERSE':'REMOVAL-NEGATION-INVERSE-INHERITED','REMOVAL-NEGATIONINVERSE-CHECK':'REMOVAL-NEGATION-INVERSE-INHERITED','REMOVAL-MAX-NEGATIONPREDS':'REMOVAL-NEGATION-PREDS-INHERITED','REMOVAL-NEGATIONPREDS-CHECK':'REMOVAL-NEGATION-PREDS-INHERITED','REMOVAL-ALL-GENL-INVERSES':'REMOVAL-GENL-INVERSE-ALL','REMOVAL-ALL-SPEC-INVERSES':'REMOVAL-GENL-INVERSE-ALL','REMOVAL-GENLINVERSE-CHECK':'REMOVAL-GENL-INVERSE-ALL','REMOVAL-ALL-CONCEPTUALLY-RELATED':'REMOVAL-CONCEPTUALLY-RELATED-INHERITED','REMOVAL-MAX-CONCEPTUALLY-RELATED-TO':'REMOVAL-CONCEPTUALLY-RELATED-INHERITED','REMOVAL-CONCEPTUALLY-RELATED':'REMOVAL-CONCEPTUALLY-RELATED-INHERITED','REMOVAL-DEFINING-TIME-UNIT-ARG2-UNIFY':'REMOVAL-DEFINING-TIME-UNIT','REMOVAL-DEFINING-TIME-UNIT-ARG1-UNIFY':'REMOVAL-DEFINING-TIME-UNIT','REMOVAL-MAX-DISJOINTWITH':'REMOVAL-DISJOINTWITH-UNIFY','REMOVAL-RELATION-ALL-INSTANCE-CHECK':'REMOVAL-RELATION-TYPE','REMOVAL-RELATION-INSTANCE-ALL-CHECK':'REMOVAL-RELATION-TYPE','REMOVAL-ALL-GENLMT':'REMOVAL-ALL-GENLMTS','REMOVAL-RELATION-ALL-INSTANCE-ITERATE':'REMOVAL-RELATION-TYPE','REMOVAL-RELATION-ALL-INSTANCE-UNIFY':'REMOVAL-RELATION-TYPE','REMOVAL-RELATION-INSTANCE-ALL-UNIFY':'REMOVAL-RELATION-TYPE','REMOVAL-RELATION-INSTANCE-ALL-ITERATE':'REMOVAL-RELATION-TYPE'}
def rd(f):
    d=collections.defaultdict(lambda: collections.defaultdict(list)); st={}
    for l in open(f,errors='replace'):
        l=l.strip()
        l=re.sub(r'#<\((?:[^()]|\((?:[^()]|\([^()]*\))*\))*\)>','NART',l); l=re.sub(r'#S\(NART :ID \d+\)','NART',l)
        m=re.match(r'\(:([PT]) (\d+) <(\S+) (?:PROBLEM [\d.]+:)?(.*?)>(?: :(\S+) <(\S+) TACTIC [\d.]*:\((\S+) (\S+)\)>)?\)$',l)
        if not m: continue
        k,i,pst,q,tst,mod,prod,lev=m.groups(); i=int(i)
        if k=='P': d[i][q]; st[(i,q)]=pst; continue
        if tst!='POSSIBLE': prod='-'
        mod=NAMES.get(mod,mod)
        if mod=='DETERMINE-NEW-SPLIT-TACTICS': lev='-'
        d[i][q].append((mod,tst,prod,lev))
    return d,st
s,ss=rd(sys.argv[1]); c,cs=rd(sys.argv[2]); qs=open(sys.argv[3]).read().split('\n')
nq=nd=np=npd=0; kinds=collections.Counter()
for i in sorted(set(s)|set(c)):
    out=[]
    for q in sorted(set(s[i])|set(c[i])):
        if q in s[i] and q in c[i]:
            np+=1
            a=sorted(s[i][q]); b=sorted(c[i][q])
            if a!=b:
                npd+=1
                ma={t[0]:t for t in a}; mb={t[0]:t for t in b}
                for m_ in set(ma)|set(mb):
                    if m_ not in mb: kinds['only S '+m_]+=1
                    elif m_ not in ma: kinds['only C '+m_]+=1
                    elif ma[m_][2]!=mb[m_][2]: kinds['productivity '+m_]+=1
                    elif ma[m_][3]!=mb[m_][3]: kinds['level '+m_+' S '+ma[m_][3]+' C '+mb[m_][3]]+=1
                    elif ma[m_][1]!=mb[m_][1]: kinds['status '+m_]+=1
                out.append('  %s\n    S %s\n    C %s'%(q[:150],' '.join('%s/%s/%s/%s'%t for t in a if t not in b) or '=',' '.join('%s/%s/%s/%s'%t for t in b if t not in a) or '='))
        else: out.append('  only %s: %s'%('S' if q in s[i] else 'C',q[:150]))
    nq+=1
    if out: nd+=1; print('Q%d %s'%(i,qs[i-1][:160])); print('\n'.join(out))
for k_,v_ in kinds.most_common(40): print('KIND %4d %s'%(v_,k_))
print('TACS queries %d differing %d problems-in-both %d with-different-tactics %d'%(nq,nd,np,npd))
Q
rm -rf "${W:?}"

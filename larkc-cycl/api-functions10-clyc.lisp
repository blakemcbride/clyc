;;; -*- Mode: LISP; Package: CLYC -*-
;;;
;;; [Clyc] NEW (2027-01-01). More API functions of the OpenCyc 4.0 server with
;;; no body in the LarKC release, written from the server's answers at its
;;; prompt (tools/tests/real3-forms.txt). None changes the KB, reads a file
;;; or reaches outside the image.

(in-package :clyc)

;; RECONSTRUCTED from the declarations in inference-worker-residual-
;; transformation.lisp: a residual transformation link has one supporting
;; problem, the residual conjunction.
(defun clyc-check-residual-transformation-link (link)
  (unless (residual-transformation-link-p link)
    (error "~s is not of type STRUCTURE." link)))

(defun residual-transformation-link-supporting-mapped-problem (residual-transformation-link)
  "[Cyc] The mapped problem that supports RESIDUAL-TRANSFORMATION-LINK."
  (clyc-check-residual-transformation-link residual-transformation-link)
  (problem-link-sole-supporting-mapped-problem residual-transformation-link))

(defun residual-transformation-link-supporting-problem (residual-transformation-link)
  "[Cyc] The problem that supports RESIDUAL-TRANSFORMATION-LINK."
  (mapped-problem-problem
   (residual-transformation-link-supporting-mapped-problem residual-transformation-link)))

(defun residual-transformation-link-residual-problem (residual-transformation-link)
  "[Cyc] The residual problem of RESIDUAL-TRANSFORMATION-LINK, which is the
problem that supports it."
  (residual-transformation-link-supporting-problem residual-transformation-link))

(defun problem-store-unmanifested-non-focal-count (store)
  "[Cyc] How many non-focal problems of STORE were never made.
ASSUMPTION: Clyc makes every problem it names, so none; the server gave 0 for
the two stores asked (one literal, and a conjunction at rule depth 1)."
  (unless (problem-store-p store)
    (error "~s is not of type STRUCTURE." store))
  0)

(defun cyc-html-table-data-variable-arity (arguments)
  "[Cyc] The evaluation function of the HTML table cell with any number of
parts. OpenCyc gives no value for it; what is no list is refused."
  (unless (consp arguments)
    (error "The value ~s failed to match the pattern (FIRST . REST)." arguments))
  (throw :unevaluatable t))
(register-api-predefined-function 'cyc-html-table-data-variable-arity)

;; No value on the server for every pair of arguments tried (strings, lists,
;; NIL): the evaluation functions of the HTML terms.
(clyc-define-unevaluatable cyc-html-division cyc-html-table cyc-html-table-row)

;; NIL for everything on the server.
(clyc-hollow-constant add-rule-template-direction 2 NIL)
(clyc-hollow-constant remove-rule-template-direction 2 NIL)
(clyc-hollow-constant xml-server-status 0 NIL)
(clyc-hollow-constant xml-server-defaults 0 NIL)
(clyc-hollow-constant format-navigator-preferences 0 NIL)
;; The server's own answer outside a rewrite: an error.
(clyc-hollow-error current-rewrite-mt 0 "NIL is not of type STRUCTURE.")
(clyc-hollow-constant initialize-all-sbhl-caching 0 NIL)

(defun clyc-inference-total-steps (inference)
  "[Clyc] NEW 2027-01-02. The metric :TOTAL-STEPS. ASSUMPTION: the server
counts one step more than the steps the strategy took (16 for 15, 10 for 9,
662 for 661 on three questions), the last look that finds nothing to do."
  (1+ (inference-cumulative-step-count inference)))

;;; [Clyc] NEW 2027-01-02. Inference metrics the OpenCyc server computes and
;;; Clyc gave back by name or as NIL, found by asking one conjunction for
;;; each of 48 metric names on both systems (tools/tests/metrics-forms.txt).
;;; The counts are read off the problem store; times are seconds as floats.

(defun clyc-metric-seconds (time)
  "[Clyc] TIME as seconds: an integer is in internal time units (the elapsed
times kept with each answer), anything else is seconds already."
  (cond ((null time) nil)
        ((integerp time) (float (/ time internal-time-units-per-second) 1.0d0))
        ((realp time) (float time 1.0d0))
        (t time)))

(defun clyc-inference-total-time-metric (inference)
  (clyc-metric-seconds (inference-cumulative-time inference)))

(defun clyc-inference-first-answer-time-metric (inference)
  (clyc-metric-seconds (inference-first-answer-elapsed-time inference)))

(defun clyc-inference-last-answer-time-metric (inference)
  (clyc-metric-seconds (inference-last-answer-elapsed-time inference)))

(defun clyc-inference-time-per-answer-metric (inference)
  (let ((time (clyc-inference-total-time-metric inference))
        (count (inference-answer-count inference)))
    (and (realp time) (plusp count) (/ time count))))

(defun clyc-inference-wasted-time-metric (inference)
  "[Clyc] ASSUMPTION: the time after the last answer, 0.0 with no answer."
  (let ((total (clyc-inference-total-time-metric inference))
        (last (clyc-inference-last-answer-time-metric inference)))
    (if (and (realp total) (realp last))
        (max 0.0d0 (- total last))
        0.0d0)))

(defun clyc-store-link-count-of-types (store types)
  (let ((count 0))
    (do-problem-store-links (id link store)
      (when (member (problem-link-type link) types) (incf count)))
    count))

(deflexical *clyc-content-link-types* '(:removal :transformation :rewrite :removal-conjunctive))

(defun clyc-store-removal-link-count (store)
  (clyc-store-link-count-of-types store '(:removal :removal-conjunctive)))

(defun clyc-store-transformation-link-count (store)
  (clyc-store-link-count-of-types store '(:transformation)))

(defun clyc-store-content-link-count (store)
  (clyc-store-link-count-of-types store *clyc-content-link-types*))

(defun clyc-store-structural-link-count (store)
  "[Clyc] Every link that is no content link, the answer link among them
(660 links on the server were 645 content and 15 structural)."
  (let ((count 0))
    (do-problem-store-links (id link store)
      (unless (member (problem-link-type link) *clyc-content-link-types*) (incf count)))
    count))

(defun clyc-store-problem-count-if (store test)
  (let ((count 0))
    (do-problem-store-problems (id problem store)
      (when (funcall test problem) (incf count)))
    count))

(defun clyc-store-problem-count-of-tactical-status (store status)
  (clyc-store-problem-count-if
   store (lambda (problem)
           (eq status (ignore-errors (tactical-status-from-problem-status (problem-status problem)))))))

(defun clyc-store-unexamined-problem-count (store) (clyc-store-problem-count-of-tactical-status store :unexamined))
(defun clyc-store-examined-problem-count (store) (clyc-store-problem-count-of-tactical-status store :examined))
(defun clyc-store-possible-problem-count (store) (clyc-store-problem-count-of-tactical-status store :possible))
(defun clyc-store-pending-problem-count (store) (clyc-store-problem-count-of-tactical-status store :pending))
(defun clyc-store-finished-problem-count (store) (clyc-store-problem-count-of-tactical-status store :finished))

(defun clyc-store-single-literal-problem-count (store)
  (clyc-store-problem-count-if store #'single-literal-problem-p))

(defun clyc-store-conjunctive-problem-count (store)
  (clyc-store-problem-count-if store #'multi-literal-problem-p))

(defun clyc-problem-has-tactic-of-modules? (problem names)
  (dolist (tactic (problem-tactics problem) nil)
    (when (member (ignore-errors (hl-module-name (tactic-hl-module tactic))) names)
      (return t))))

(defun clyc-store-join-problem-count (store)
  (clyc-store-problem-count-if
   store (lambda (problem) (clyc-problem-has-tactic-of-modules? problem '(:join-ordered :join)))))

(defun clyc-store-split-problem-count (store)
  (clyc-store-problem-count-if
   store (lambda (problem) (clyc-problem-has-tactic-of-modules? problem '(:split)))))

(defun clyc-store-disjunctive-problem-count (store)
  (clyc-store-problem-count-if
   store (lambda (problem) (clyc-problem-has-tactic-of-modules? problem '(:union)))))

(toplevel
  (declare-inference-metric :total-time 'clyc-inference-total-time-metric :inference)
  (declare-inference-metric :time-to-first-answer 'clyc-inference-first-answer-time-metric :inference)
  (declare-inference-metric :time-to-last-answer 'clyc-inference-last-answer-time-metric :inference)
  (declare-inference-metric :time-per-answer 'clyc-inference-time-per-answer-metric :inference)
  (declare-inference-metric :wasted-time-after-last-answer 'clyc-inference-wasted-time-metric :inference)
  (declare-inference-metric :removal-link-count 'clyc-store-removal-link-count :store)
  (declare-inference-metric :transformation-link-count 'clyc-store-transformation-link-count :store)
  (declare-inference-metric :content-link-count 'clyc-store-content-link-count :store)
  (declare-inference-metric :structural-link-count 'clyc-store-structural-link-count :store)
  (declare-inference-metric :unexamined-problem-count 'clyc-store-unexamined-problem-count :store)
  (declare-inference-metric :examined-problem-count 'clyc-store-examined-problem-count :store)
  (declare-inference-metric :possible-problem-count 'clyc-store-possible-problem-count :store)
  (declare-inference-metric :pending-problem-count 'clyc-store-pending-problem-count :store)
  (declare-inference-metric :finished-problem-count 'clyc-store-finished-problem-count :store)
  (declare-inference-metric :single-literal-problem-count 'clyc-store-single-literal-problem-count :store)
  (declare-inference-metric :conjunctive-problem-count 'clyc-store-conjunctive-problem-count :store)
  (declare-inference-metric :join-problem-count 'clyc-store-join-problem-count :store)
  (declare-inference-metric :split-problem-count 'clyc-store-split-problem-count :store)
  (declare-inference-metric :disjunctive-problem-count 'clyc-store-disjunctive-problem-count :store))

;; [Clyc] The three counts by provability, from the server's numbers on eight
;; stores: a problem is good when it has a proof, no good when its status
;; says so, and neutral when it is not no good (so good and neutral overlap:
;; 14, 0 and 14 for a join of 14 problems; 13, 1 and 13 with one part failed).
(defun clyc-store-no-good-problem-count (store)
  (clyc-store-problem-count-if
   store (lambda (problem)
           (eq :no-good (ignore-errors (provability-status-from-problem-status (problem-status problem)))))))

(defun clyc-store-good-problem-count (store)
  (clyc-store-problem-count-if
   store (lambda (problem) (ignore-errors (plusp (problem-proof-count problem))))))

(defun clyc-store-neutral-problem-count (store)
  (- (problem-store-problem-count store) (clyc-store-no-good-problem-count store)))

(toplevel
  (declare-inference-metric :good-problem-count 'clyc-store-good-problem-count :store)
  (declare-inference-metric :no-good-problem-count 'clyc-store-no-good-problem-count :store)
  (declare-inference-metric :neutral-problem-count 'clyc-store-neutral-problem-count :store))

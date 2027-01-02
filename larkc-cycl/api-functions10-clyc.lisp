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

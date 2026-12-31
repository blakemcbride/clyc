;;; -*- Mode: LISP; Package: CLYC -*-
;;;
;;; [Clyc] NEW. More functions the OpenCyc 4.0 server defines whose bodies
;;; were not in the LarKC release, written from their names and the server's
;;; answers (tools/tests/gap15-forms.txt, gap16-forms.txt; 2026-12-31).

(in-package :clyc)

;;; How general a term is

;; [Clyc] Declared with no body in cardinality-estimates.lisp (one argument).
;; RECONSTRUCTED from the table the KB dump holds for it
;; (*GENERALITY-ESTIMATE-TABLE*, 132,814 terms): every stored figure is the
;; term's instances and specs together, times *GENERALITY-ESTIMATE-SCALE-FACTOR*,
;; divided by the number of its generalizations and cut to an integer. It is
;; worked out anew here, so that a term made or changed since the dump has
;; its figure too (the server ranks a new collection with one spec above a
;; new one with none).
(defun generality-estimate (term)
  "[Clyc] How general TERM is: 0 for anything that is no FORT."
  (if (fort-p term)
      (let ((uses (+ (instance-cardinality term) (spec-cardinality term))))
        (if (zerop uses)
            0
            (values (floor (* uses *generality-estimate-scale-factor*)
                           (max 1 (genl-cardinality term))))))
      0))

;;; The term filters of the graph browser ("Blue"): each takes a list of
;;; terms and a microtheory and gives back the terms it keeps.

(defun clyc-most-general-terms (terms n)
  "The N most general of TERMS, the most general first; terms that are equally general keep their order."
  (check-type terms list)
  (let ((sorted (stable-sort (copy-list terms) #'> :key #'generality-estimate)))
    (if (> (length sorted) n) (subseq sorted 0 n) sorted)))

(defun bff-most-general-5 (terms mt)
  "[Clyc] The five most general of TERMS, the most general first."
  (declare (ignore mt))
  (clyc-most-general-terms terms 5))

(defun bff-most-general-10 (terms mt)
  "[Clyc] The ten most general of TERMS, the most general first."
  (declare (ignore mt))
  (clyc-most-general-terms terms 10))

(defun bff-most-general-20 (terms mt)
  "[Clyc] The twenty most general of TERMS, the most general first."
  (declare (ignore mt))
  (clyc-most-general-terms terms 20))

(defun clyc-terms-not-instances-of (terms collection)
  "TERMS without the instances of COLLECTION (in any microtheory), in reverse order as the server gives them."
  (check-type terms list)
  (let ((kept nil))
    (dolist (term terms)
      (unless (and collection (fort-p term)
                   (ignore-errors (isa-in-any-mt? term collection)))
        (push term kept)))
    kept))

(defun bff-arbitrary-unions (terms mt)
  "[Clyc] TERMS without the collections that are an #$ArbitraryUnion (the
microtheory makes no difference on the server), last first."
  (declare (ignore mt))
  (clyc-terms-not-instances-of terms #$ArbitraryUnion))

(defun bff-cyc-kb-subset-collections (terms mt)
  "[Clyc] TERMS without the instances of CycKBSubsetCollection, last first.
The OpenCyc KB has no such constant, so there every term is kept."
  (declare (ignore mt))
  (clyc-terms-not-instances-of terms (find-constant "CycKBSubsetCollection")))

;;; Regular expressions

;; The server answers with "Native Java Regular Expressions". Each match is
;; looked for in what is left of the string after the one before, so an
;; anchor at the start matches again: "^a" in "aaa" gives three. A pattern
;; that matches the empty string ends the search here (the server gives NIL
;; for "" and does not come back for "a*").
(defun find-all-matches-for-regular-expression (pattern string)
  "[Clyc] The substrings of STRING that the regular expression PATTERN matches, in order."
  (check-type pattern string)
  (check-type string string)
  (unless (clyc-regex-parse pattern)
    (error "~s is not a regular expression that is understood here." pattern))
  (let ((matches nil) (rest string))
    (loop
      (multiple-value-bind (start end) (clyc-regex-search pattern rest)
        (when (or (null start) (= start end))
          (return (nreverse matches)))
        (push (subseq rest start end) matches)
        (setf rest (subseq rest end))))))

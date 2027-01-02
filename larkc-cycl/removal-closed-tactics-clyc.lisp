;;; -*- Mode: Lisp; Package: CLYC -*-
;;; [Clyc] NEW 2027-01-01. Not ported code.
;;;
;;; The cost and the completeness of Clyc's own check modules on a closed
;;; literal, as the tactics of the OpenCyc 4.0 server have them
;;; (tools/tests/tacs-sweep.sh tqx: the server's tactic for each of these
;;; literals, read from its problem store). The modules written for Clyc with
;;; DEFINE-TUPLE-REMOVAL-MODULE all cost 2 and count as incomplete; the
;;; server's module for the same closed literal costs 0.4 to 1.5, and most
;;; are complete, so that a literal they do not prove is finished and no rule
;;; is tried for it. The open forms of the same modules keep what they had.

(in-package :clyc)

(defvar *clyc-closed-tactic-former* (make-hash-table :test #'eq)
  "Module name -> the cost properties it had before DEFINE-CLYC-CLOSED-TACTICS.")

(defun clyc-closed-tactic-former-cost (name asent)
  (let* ((former (gethash name *clyc-closed-tactic-former*))
         (expression (getf former :cost-expression))
         (function (getf former :cost)))
    (or (and expression (ignore-errors (let ((value (eval expression))) (and (numberp value) value))))
        (and function (fboundp function) (ignore-errors (funcall function asent)))
        *clyc-core-module-cost*)))

(defun clyc-both-the-set-asent? (asent)
  "Whether both arguments of ASENT are (#$TheSet ...) terms."
  (flet ((the-set? (object)
           (let ((term (if (nart-p object) (nart-el-formula object) object)))
             (and (consp term) (eq (first term) #$TheSet)))))
    (and (the-set? (formula-arg asent 1))
         (the-set? (formula-arg asent 2)))))

(defmacro define-clyc-closed-tactics (&rest entries)
  "Each entry is (MODULE COST COMPLETE? [TEST]): on a closed literal (that
passes TEST, a function of the literal, when one is given) MODULE costs COST
and, with COMPLETE?, is complete."
  `(progn
     ,@(loop for (name cost complete? test) in entries
             for function = (intern (format nil "~a-CLYC-CLOSED-COST" (symbol-name name)) :clyc)
             for closed? = (intern (format nil "~a-CLYC-CLOSED?" (symbol-name name)) :clyc)
             collect `(defun ,closed? (asent)
                        (and (fully-bound-p asent)
                             ,@(when test `((,test asent)))
                             t))
             collect `(defun ,function (asent &optional sense)
                        (declare (ignore sense))
                        (if (,closed? asent)
                            ,cost
                            (clyc-closed-tactic-former-cost ,name asent)))
             collect `(let ((module (find-hl-module-by-name ,name)))
                        (when module
                          (let ((plist (copy-list (hl-mod-plist module))))
                            (unless (gethash ,name *clyc-closed-tactic-former*)
                              (setf (gethash ,name *clyc-closed-tactic-former*)
                                    (list :cost-expression (getf plist :cost-expression)
                                          :cost (getf plist :cost))))
                            (cl:remf plist :cost-expression)
                            (setf (getf plist :cost) ',function)
                            ,@(when complete?
                                `((unless (getf plist :completeness)
                                    (setf (getf plist :complete-pattern)
                                          (list :test ',closed?)))))
                            (setf (hl-mod-plist module) plist)))))))

(define-clyc-closed-tactics
  (:removal-isa-non-fort 0.4 nil)
  (:removal-quoted-isa-check 0.4 nil)
  (:removal-nat-function 0.5 t)
  (:removal-nat-argument 0.5 t)
  (:removal-admitted-argument-check 0.9 t)
  (:removal-nearest-isa 0.5 nil)
  (:removal-nearest-genls 0.5 nil)
  (:removal-known-sentence 0.5 t)
  ;; [Clyc] 2027-01-02: no entry for :removal-unknown-sentence. With the
  ;; server's cost (0.5, complete) the clinic scenarios lost rule answers
  ;; (clinprops 19 of 25, clinscen 142 of 153, clindeep 76 of 79; found by
  ;; full regression all113): the cheap check then ran before the rule
  ;; steps of the join it stands in.
  (:removal-member-of-list 0.5 t)
  (:removal-term-chosen 0 t)
  (:removal-admitted-sentence 1 t)
  (:removal-consistent 1.5 t)
  ;; the ported check of #$disjointWith costs 0.5; the server's costs 2
  (:removal-disjointwith-check 2 nil)
  ;; (the server's module is REMOVAL-SUBSETOF-THESET-THESET-POS)
  (:removal-subset-of-sets 0.5 t clyc-both-the-set-asent?))

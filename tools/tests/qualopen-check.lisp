(in-package :clyc)
;; qualopen-check.lisp: loaded inside a scenario of the qualitative extension
;; (after the facts, before the terms are killed). The answers for one open
;; argument must be the things for which the closed question is answered:
;; for every predicate P of PREDICATES and every thing B of THINGS,
;; (P ?X B) must give exactly the things A of THINGS with (P A B), B itself
;; among them where the port says so, and (P B ?X) those with (P B A). The closed answers are checked elsewhere.
(defun qual-open-check (predicates things mt)
  (let ((questions 0) (agree 0) (answers 0) (shown 0))
    (dolist (predicate predicates)
      (dolist (bound things)
        (dolist (variable-first? '(t nil))
          (let* ((open (mapcar (lambda (b) (cdr (first b)))
                               (new-cyc-query (if variable-first?
                                                  (list predicate '?X bound)
                                                  (list predicate bound '?X))
                                              mt '(:max-transformation-depth 0))))
                 (open (remove-if-not (lambda (x) (member x things)) open))
                 (closed (remove-if-not
                          (lambda (other)
                            (new-cyc-query (if variable-first?
                                               (list predicate other bound)
                                               (list predicate bound other))
                                           mt '(:max-transformation-depth 0)))
                          things)))
            (incf questions)
            (incf answers (length closed))
            (if (and (subsetp open closed) (subsetp closed open))
                (incf agree)
                (when (< shown 6)
                  (incf shown)
                  (format t "~&OPEN-DIFFERS ~a ~a ~a open ~a closed ~a~%" predicate bound variable-first? open closed)))))))
    (format t "~&(:OPEN-CHECK :questions ~d :agree ~d :answers ~d)~%" questions agree answers)))

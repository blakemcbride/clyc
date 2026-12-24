;;; api-sweep.lisp: a check that needs no server. About fifty of the common
;;; API accessors are called on some 900 terms spread over the KB (constants
;;; and function terms), and the English generator and five assertion
;;; accessors on 560 assertions. Nothing is compared: a call must only not
;;; signal an error. Run with tools/tests/api-sweep.sh. Prints one API line of
;;; totals and an ERR line, with an example term, for each kind of error.
(in-package :clyc)
(setf *print-pretty* nil)
(defun short (e) (let ((s (remove #\Newline (princ-to-string e)))) (subseq s 0 (min 150 (length s)))))
(let ((errors (make-hash-table :test #'equal)) (calls 0) (terms nil) (samples (make-hash-table :test #'equal)))
  (loop for id from 7 below (constant-count) by 311
        for c = (find-constant-by-internal-id id)
        when (and c (valid-constant? c) (stringp (constant-name c))) do (push c terms))
  (loop for id from 5 below (nart-count) by 163
        for n = (find-nart-by-id id) when n do (push n terms))
  (flet ((try (name thunk term)
           (incf calls)
           (handler-case (funcall thunk)
             (error (e) (let ((key (format nil "~a: ~a" name (short e))))
                          (incf (gethash key errors 0))
                          (unless (gethash key samples) (setf (gethash key samples) term)))))))
    (dolist (term terms)
      (macrolet ((c (name &rest args) `(try ',name (lambda () (,name ,@args)) term)))
        (c comment term) (c isa term) (c min-isa term) (c all-isa term) (c genls term) (c min-genls term) (c all-genls term)
        (c specs term) (c instances term) (c all-specs term) (c isa? term #$Thing) (c isa? term #$Collection)
        (c genl? term #$Thing) (c collection? term) (c predicate? term) (c arity term) (c arg1-isa term) (c arg2-isa term)
        (c argn-isa term 1) (c result-isa term) (c genl-predicates term) (c all-genl-predicates term) (c spec-predicates term)
        (c genl-inverses term) (c disjoint-with? term #$Dog) (c max-not-isa term) (c quoted-isa? term #$CycLTerm)
        (c all-quoted-isa term) (c local-disjoint-with term) (c collection-leaves term) (c isa-siblings term)
        (c gather-term-assertions term) (c num-index term) (c fort-el-formula term) (c generate-phrase term)
        (c cyclist-notes term) (c creator term) (c creation-time term) (c defining-defns term) (c sufficient-defns term)
        (c all-term-assertions term) (c min-ceiling-cols (list term #$Dog)) (c why-isa? term #$Thing) (c why-genl? term #$Thing)
        (c max-floor-mts-of-isa-paths term #$Thing) (c inter-arg-isa1-2 term) (c arg2-format term) (c all-instances-among term (list #$PlanetMars))
        (c stringify-term term (make-broadcast-stream)) (c cycl-nart-p term) (c hl-term-p term)))
    ;; English for assertions
    (loop for id from 9 below (assertion-count) by 3371
          for a = (find-assertion-by-id id)
          when (and a (valid-assertion? a))
            do (try 'generate-sentence (lambda () (generate-sentence a)) a)
               (try 'assertion-el-formula (lambda () (assertion-el-formula a)) a)
               (try 'assertion-ist-formula (lambda () (assertion-ist-formula a)) a)
               (try 'assertion-mentions-term? (lambda () (assertion-mentions-term? a #$Dog)) a)
               (try 'deduced-assertion? (lambda () (deduced-assertion? a)) a)))
  (format t "~%API terms ~d calls ~d errors ~d kinds ~d~%" (length terms) calls (let ((c 0)) (maphash (lambda (k v) (declare (ignore k)) (incf c v)) errors) c) (hash-table-count errors))
  (let (l) (maphash (lambda (k v) (push (list v k (gethash k samples)) l)) errors)
    (dolist (x (sort l #'> :key #'first)) (format t "~%ERR ~d ~a | e.g. ~s" (first x) (second x) (third x)))))

#|
  Copyright (c) 2019 White Flame

  This file is part of Clyc
 
  Clyc is free software: you can redistribute it and/or modify
  it under the terms of the GNU Affero General Public License as published by
  the Free Software Foundation, either version 3 of the License, or
  (at your option) any later version.
 
  Clyc is distributed in the hope that it will be useful,
  but WITHOUT ANY WARRANTY; without even the implied warranty of
  MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
  GNU Affero General Public License for more details.
 
  You should have received a copy of the GNU Affero General Public License
  along with Clyc.  If not, see <https://www.gnu.org/licenses/>.
|#

;; Bits and bobs for providing SubL and Java stdlib stuff

(defpackage :clyc
  (:use :common-lisp)
  (:shadow cl:check-type
           cl:defvar
           cl:defparameter
           cl:defconstant
           cl:sxhash
           cl:variable
           cl:remf
           ;; [Clyc] 2026-12-30: SubL has a function BOOLEAN (below)
           cl:boolean
           ;; [Clyc] 2026-12-30: SubL's keep the first of equal elements (below)
           cl:remove-duplicates
           cl:delete-duplicates
           ;; [Clyc] 2027-01-02: SubL's order of the result (below)
           cl:union
           cl:nunion
           cl:set-exclusive-or
           cl:nset-difference
           ;; [Clyc] 2027-01-02: SubL's SORT is stable (below)
           cl:sort))

(in-package :clyc)

;; [Clyc] NEW 2027-01-02. The order in which SubL's set functions give their
;; result, asked of the OpenCyc server, where Lisp leaves it open and SBCL
;; does otherwise (INTERSECTION and SET-DIFFERENCE agree already):
;;   (union '(1 2 3) '(5 4 3))            (4 5 1 2 3)   SBCL (2 1 5 4 3)
;;   (nunion '(1 2 3) '(5 4 3))           (1 2 3 5 4)   SBCL (2 1 5 4 3)
;;   (set-exclusive-or '(1 2 3) '(3 4 5)) (2 1 5 4)     SBCL (5 4 2 1)
;;   (nset-difference '(1 2 3 4) '(2))    (1 3 4)       SBCL (4 3 1)
;; The port called Lisp's, so a list the original built with one of these
;; could come out in another order than Cyc's. These are SubL's, taking
;; Lisp's keywords. Long lists with a standard test go through a hash table.
(defun clyc-set-function-hash-test (test)
  (cond ((member test (list 'eq #'eq)) 'eq)
        ((member test (list 'eql #'eql)) 'eql)
        ((member test (list 'equal #'equal)) 'equal)
        ((member test (list 'equalp #'equalp)) 'equalp)
        (t nil)))

(defun union (list1 list2 &key key (test #'eql) test-not)
  "SubL's order: LIST1, with each element of LIST2 that is not there yet put in front."
  (when test-not
    (return-from union (cl:union list1 list2 :key key :test-not test-not)))
  (let ((result list1)
        (hash-test (and (or (nthcdr 20 list1) (nthcdr 20 list2))
                        (clyc-set-function-hash-test test))))
    (flet ((key-of (x) (if key (funcall key x) x)))
      (if hash-test
          (let ((table (make-hash-table :test hash-test)))
            (dolist (x list1) (setf (gethash (key-of x) table) t))
            (dolist (x list2)
              (let ((k (key-of x)))
                (unless (gethash k table)
                  (setf (gethash k table) t)
                  (push x result)))))
          (dolist (x list2)
            (unless (member (key-of x) result :test test :key key)
              (push x result)))))
    result))

(defun nunion (list1 list2 &key key (test #'eql) test-not)
  "SubL's order: LIST1 and then the elements of LIST2 that are not in it."
  (when test-not
    (return-from nunion (cl:nunion list1 list2 :key key :test-not test-not)))
  (let ((new nil)
        (hash-test (and (or (nthcdr 20 list1) (nthcdr 20 list2))
                        (clyc-set-function-hash-test test))))
    (flet ((key-of (x) (if key (funcall key x) x)))
      (if hash-test
          (let ((table (make-hash-table :test hash-test)))
            (dolist (x list1) (setf (gethash (key-of x) table) t))
            (dolist (x list2)
              (let ((k (key-of x)))
                (unless (gethash k table)
                  (setf (gethash k table) t)
                  (push x new)))))
          (dolist (x list2)
            (let ((k (key-of x)))
              (unless (or (member k list1 :test test :key key)
                          (member k new :test test :key key))
                (push x new))))))
    (nconc list1 (nreverse new))))

(defun set-exclusive-or (list1 list2 &key key (test #'eql) test-not)
  "SubL's order: what only LIST1 has, last first, then what only LIST2 has, last first."
  (when test-not
    (return-from set-exclusive-or
      (cl:set-exclusive-or list1 list2 :key key :test-not test-not)))
  (flet ((only (a b)
           (let ((result nil))
             (dolist (x a result)
               (unless (member (if key (funcall key x) x) b :test test :key key)
                 (push x result))))))
    (append (only list1 list2) (only list2 list1))))

(defun nset-difference (list1 list2 &key key (test #'eql) test-not)
  "SubL's order: the elements of LIST1 that are not in LIST2, as they stand in LIST1."
  (when test-not
    (return-from nset-difference
      (cl:nset-difference list1 list2 :key key :test-not test-not)))
  (let ((hash-test (and (nthcdr 20 list2) (clyc-set-function-hash-test test))))
    (flet ((key-of (x) (if key (funcall key x) x)))
      (if hash-test
          (let ((table (make-hash-table :test hash-test)))
            (dolist (x list2) (setf (gethash (key-of x) table) t))
            (delete-if (lambda (x) (gethash (key-of x) table)) list1))
          (delete-if (lambda (x) (member (key-of x) list2 :test test :key key)) list1)))))

;; [Clyc] NEW 2027-01-02. SubL's SORT keeps equal elements in the order they
;; had, for a vector as for a list (asked of the OpenCyc server with forty
;; elements of four keys). SBCL's does for a list and does not for a vector,
;; so where the original sorted a vector, ties could come out differently.
(declaim (inline sort))
(defun sort (sequence predicate &rest keys)
  (apply #'cl:stable-sort sequence predicate keys))

;; [Clyc] NEW 2026-12-30. SubL's REMOVE-DUPLICATES and DELETE-DUPLICATES keep
;; the FIRST of equal elements, Lisp's the last: on the OpenCyc server
;; (remove-duplicates '(1 2 1 3 2)) is (1 2 3), in Lisp (1 3 2). The port
;; called Lisp's, so wherever the original dropped duplicates the order of
;; what was left could differ from Cyc's. These are SubL's, taking Lisp's
;; keywords; a caller that gives :FROM-END itself gets what it asks for.
;; A long list with one of the standard tests goes through a hash table.
(defun remove-duplicates (sequence &rest keys &key (test nil test?) (key nil key?) (from-end t from-end?)
                                               (start 0) end test-not)
  (declare (ignorable from-end))
  (cond (from-end?
         (apply #'cl:remove-duplicates sequence keys))
        ((and (listp sequence) (null test-not) (eql start 0) (null end)
              (cddr sequence) (nthcdr 20 sequence)
              (let ((test (if test? test #'eql)))
                (or (member test (list #'eq #'eql #'equal #'equalp))
                    (member test '(eq eql equal equalp)))))
         (let ((seen (make-hash-table :test (if test? test #'eql)))
               (result nil))
           (dolist (element sequence)
             (let ((element-key (if (and key? key) (funcall key element) element)))
               (unless (gethash element-key seen)
                 (setf (gethash element-key seen) t)
                 (push element result))))
           (nreverse result)))
        (t (apply #'cl:remove-duplicates sequence :from-end t keys))))

(defun delete-duplicates (sequence &rest keys &key (from-end t from-end?) &allow-other-keys)
  (declare (ignorable from-end))
  (if (and (not from-end?) (listp sequence))
      (apply #'remove-duplicates sequence keys)
      (apply #'cl:delete-duplicates sequence keys)))

;; TODO - code probably has some alexandria prefixes left in it
;; Cherry pick from alexandria to minimize potential conflicts
(import '(alexandria:symbolicate
          alexandria:when-let
          alexandria:when-let*
          alexandria:if-let
          alexandria:deletef
          alexandria:once-only
          alexandria:with-gensyms))


(cl:defvar *macro-helpers* nil
  "a-list of defun name to macro name. There might be multiple entries for each defun name, if they're used by more than one macro.")

(cl:defvar *obsolete-functions* nil
  "List of function names marked as obsolete.")

;;------
;; Variable definitions

;; There's 2 main options in defining variables, which creates 4 ways of binding them.  The two options are:
;;  dynamic = can have dynamic bindings per thread
;;  reinitializing = if the code is (re)loaded, the initialization value overwrites the prior value.

;;  defglobal    = plain baseline variable, initialized once on creation
;;  deflexical   = reinitializing (eg, this file lexically "owns" the value dec)
;;  defvar       = dynamic (same as CL)
;;  defparameter = dynamic + reinitializing (same as CL)
;;
;;  defconstant  = plain variable, but the binding is immutable

(defmacro defglobal (name val &optional doc)
  "Plain variable.  Like defvar — only sets on first load, preserves on reload."
  `(cl:defvar ,name ,val ,@ (and doc (list doc))))

(defmacro deflexical (name val &optional doc)
  "Reinitialized variable.  The 'lexical' in the name implies this file 'owns' the var, since it is in charge of setting its value."
  ;; Evaluate val BEFORE defglobal binds the variable, so that reload guards
  ;; like (if (boundp '*foo*) *foo* (init-form)) see the correct boundp state.
  ;; SBCL's defglobal works like defvar (only sets on first definition),
  ;; so we manually setf on reload.
  #+sbcl (let ((g (gensym "DEFLEXICAL-VAL")))
           `(let ((,g ,val))
              (sb-ext:defglobal ,name nil ,@ (and doc (list doc)))
              (setf ,name ,g)))
  #-sbcl `(cl:defparameter ,name ,val ,@ (and doc (list doc))))


(defmacro defvar (name val &optional doc)
  "Dynamic variable."
  `(cl:defvar ,name ,val ,@ (and doc (list doc))))

(defmacro defparameter (name val &optional doc)
  "Dynamic, reinitialized variable."
  `(cl:defparameter ,name ,val ,@ (and doc (list doc))))

(defmacro defconstant (name val &optional doc)
  "Constant variable binding. If the value is composite, its internals can still be changed."
  ;; The Cyc codebase uses *-earmuffed constant names instead of '+',
  ;; which is a SBCL runtime style warning
  `(eval-when (:compile-toplevel :load-toplevel :execute)
     (handler-bind (#+sbcl(sb-kernel:asterisks-around-constant-variable-name #'muffle-warning))
       (unless (boundp ',name)
         (cl:defconstant ,name ,val ,doc)))))



;;------
;; Cross referencing tools

;; Left as a macro to hook in file-load behavior, if necessary
(defmacro toplevel (&body rest) `(progn ,@rest))

;; SubL `fif` is a functional if: (fif test then else). In SubL all args are
;; evaluated eagerly (function-call semantics), but since the return is the
;; then-or-else value, a macro wrapping CL IF gives the same result.
(defmacro fif (test then else) `(if ,test ,then ,else))

(defparameter *file-defs* (make-hash-table :test #'eq)
  "symbol -> declaration in the form of (<filename> <defintion-type> <symbol>).")
(defparameter *file-refs* (make-hash-table :test #'equal)
  "filename -> list of declarations as above.  Intermediately, this holds just filename->list-of-symbol mappings until the final computation.")

(defun reset-file-cross-references ()
  (clrhash *file-defs*)
  (clrhash *file-refs*))

(defun cross-reference-files ()
  (maphash (lambda (filename syms)
             ;; unceremoniously trampling the value
             (setf (gethash filename *file-refs*)
                   ;; Try to find each sym in the defs table
                   (loop for sym in syms
                      for def = (gethash sym *file-defs*)
                      ;; Filter out refs that are defined in this file
                      when (and def (not (equal filename (first def))))
                      collect def)))
           *file-refs*))

(defmacro macro-helpers (macro-name &body body)
  ;; TODO - verify the macros exist, and that no other references to the function does
  (declare (ignore macro-name))
  `(progn
     ,@body))

;; TODO - add (%meta ...) into defun & defmacro
;;  :inline t
;;  :deprecate <favored function>
;;  :private t
;; also scan the body for cross-reference purposes

(defmacro file (filename &body body)
  ;; Analyze the body for what it defines, for dependency tracking
  (let (;; List of (defun funcname) etc
        (defs nil)
        ;; List of non-imported symbols used in the body, includes locals, literals, etc
        ;; This will be pruned by searching the union of all defs later.
        ;; Of course a true code walker would be handy, but that filter will work.
        (raw-refs nil))
    (labels ((scan-for-defs (form)
               (when (consp form)
                 (let ((head (car form)))
                   ;; Anything starting with DEF is assumed to have a naming symbol
                   (if (string= "DEF" (subseq (symbol-name head) 0 3))
                       (push (list filename (first form) (second form)) defs)
                       ;; Scall all the subelements, as the toplevel might be wrapping defs
                       (mapc #'scan-for-defs form)))))
             (scan-for-refs (form)
               (cond
                 ((consp form) (progn (scan-for-refs (car form))
                                      (scan-for-refs (cdr form))))
                 (t (when (and (symbolp form)
                               (eq *package* (symbol-package form)))
                      (pushnew form raw-refs))))))
      (mapc #'scan-for-defs body)
      (scan-for-refs body))
    ;; Now the actual expansion.
    `(progn
       ;; Cross-reference stuff only runs at toplevel, not compile-time
       (dolist (def ',defs) (setf (gethash (third def) *file-defs*) def))
       (setf (gethash ',filename *file-refs*) ',raw-refs)
       ;; The actual body must be available at compile-time for access from subsequent files
       (eval-when (:compile-toplevel :load-toplevel :execute)
         ,@body))))







;;------
;; Random stuff to fill in stdlib, accreted as needed.  TODO - organize when it's settled in.


(defun declare-defglobal (global)
  "Mark GLOBAL as a world-reinitialized variable. No-op in the CL port."
  (declare (ignore global))
  nil)

;; [Clyc] Stripped calls signal their own condition type, so that callers which
;; can do without the stripped code (see WITH-STRIPPED-CODE-SKIPPED) can tell it
;; apart from a real error. *MISSING-LARKC-SKIPPED* counts the ones skipped.
(define-condition missing-larkc-error (error)
  ((id :initarg :id :reader missing-larkc-error-id))
  (:report (lambda (condition stream)
             (let ((id (missing-larkc-error-id condition)))
               (if (stringp id)
                   (write-string id stream)
                   (format stream "This call was replaced for LarKC purposes. Originally a method was called. Refer to number ~a" id))))))

(defvar *missing-larkc-skipped* (make-hash-table :test 'equal)
  "Maps (WHAT . ID) to the number of times stripped code was skipped there.")

(defmacro missing-larkc (id)
  `(error 'missing-larkc-error :id ,id))

(defmacro with-stripped-code-skipped ((what &optional default) &body body)
  "Run BODY. If it reaches code that LarKC stripped, count that under WHAT and
return DEFAULT instead of signalling."
  (alexandria:with-gensyms (c)
    `(handler-case (progn ,@body)
       (missing-larkc-error (,c)
         (incf (gethash (cons ,what (missing-larkc-error-id ,c)) *missing-larkc-skipped* 0))
         ,default)
       ;; A function LarKC declared and never defined is stripped code too.
       (undefined-function (,c)
         (incf (gethash (cons ,what (cell-error-name ,c)) *missing-larkc-skipped* 0))
         ,default))))

(defmacro missing-function-implementation (name)
  `(defun ,name (&rest args)
     (error "LarKC declared, referenced, but didn't implement function: ~s" (cons ',name args))))

(let ((package (find-package "KEYWORD")))
  (defun make-keyword (str)
    (intern (string str) package)))

(defun register-macro-helper (funcname macro-names)
  (dolist (macroname (if (listp macro-names)
                         macro-names
                         (list macro-names)))
    (pushnew (cons funcname macroname) *macro-helpers* :test #'equal)))

(defmacro defun* (name params (&key inline ignore macro-helper obsolete) &body body)
  "Ignore will ignore all params for empty bodies, usually for missing or default behavior."
  `(progn
     ,(when inline
        `(declaim (inline ,name)))
     ,(when macro-helper
        `(register-macro-helper ',name ',macro-helper))
     ,(when obsolete
        `(pushnew ',name *obsolete-functions*))
     (defun ,name ,params
       ,@(when ignore
           `((declare (ignore ,@params))))
       ,@body)))

;; [Clyc] Was an inline function, which still evaluated its arguments, so calls
;; such as (check-type id fixnum) read an unbound variable. A macro drops them.
(defmacro check-type (obj type-symbol)
  "This is configured to be ignored in the LarKC version."
  (declare (ignore obj type-symbol))
  nil)

(defun enforce-type (obj predicate)
  "The predicate is a symbol which names a unary function, as well as can be printed."
  (unless (funcall predicate obj)
    (error "Got invalid type for object: ~s. Wanted type: ~a Actual type: ~s" obj predicate (type-of obj))))

(defmacro csome ((var list exit-test) &body body)
  "This is often used in general list iteration processing, not necessarily as an exists check. DONE-FORM is a form called before each iteration. If it returns non-NIL the loop is aborted. VAR and LIST work like dolist. Returns the last computed value from the body, or NIL if no iteration ran, which is the main difference from CL:SOME. If the result is simply a boolean, it can probably be reduced to CL:SOME."
  `(let ((result nil))
     (dolist (,var ,list)
       (when ,exit-test
         (return result))
       (setf result (progn ,@body)))))

;; [Clyc] SubL macros that the port still uses under their SubL names.
(defmacro dosome ((var list exit-test) &body body)
  `(csome (,var ,list ,exit-test) ,@body))

(defmacro cdolist ((var list) &body body)
  `(dolist (,var ,list) ,@body))

(defmacro pif (test then else)
  `(if ,test ,then ,else))

(defmacro pwhen (test &body body)
  `(when ,test ,@body))

;; SubL's CAND and COR give T or NIL: (cand t #$Dog) is T on the server.
(defmacro cand (&rest forms)
  `(if (and ,@forms) t nil))

(defmacro ret (form)
  "SubL's return statement. Only valid as the last form of a function body."
  form)

;; [Clyc] NEW: SubL's DEFINE, which API clients use to define a function of
;; their own in the image (the OpenCyc Java client's unit tests do). The API
;; evaluator is Lisp's EVAL, so this is an ordinary DEFUN; inside it RET
;; returns from the function wherever it stands.
(defmacro define (name arglist &body body)
  ;; [Clyc] 2026-12-30 (sublsem2): a function made by DEFINE gives what RET
  ;; is handed and NIL when its body ends without one, as on the server; the
  ;; value of the last form came back.
  (let ((block-name (gensym "DEFINE")))
    `(defun ,name ,arglist
       (block ,block-name
         (macrolet ((ret (&optional form) `(return-from ,',block-name ,form)))
           ,@body
           nil)))))

;; [Clyc] NEW 2026-12-30 (sublsem2): SubL's loop over a hash table.
(defmacro cdohash ((key value table) &body body)
  `(progn
     (maphash (lambda (,key ,value) (declare (ignorable ,key ,value)) ,@body) ,table)
     nil))

(defmacro do-hash-table ((key value table &key done) &body body)
  (alexandria:with-gensyms (k v)
    `(block nil
       (maphash (lambda (,k ,v)
                  ,@(when done `((when ,done (return nil))))
                  (let ((,key ,k) (,value ,v))
                    (declare (ignorable ,key ,value))
                    ,@body))
                ,table))))

;; [Clyc] Used by DO-ASSERTION-LITERALS but never defined. RECONSTRUCTED from
;; its name and call: the literals of a clause with the given SENSE (:neg or
;; :pos), or of both senses when SENSE is NIL. Kept here because it must be
;; defined before the files that use it; NEG-LITS and POS-LITS come later.
(defmacro do-all-lits-as-asents ((lit-var clause &key sense done) &body body)
  (alexandria:with-gensyms (clause-var sense-var)
    `(let ((,clause-var ,clause)
           (,sense-var ,sense))
       (block nil
         (dolist (,lit-var (append (unless (eq ,sense-var :pos) (neg-lits ,clause-var))
                                   (unless (eq ,sense-var :neg) (pos-lits ,clause-var))))
           (when ,done (return))
           ,@body)))))

;; Dictionaries and dictionary-contents are plain hash tables in Clyc.
(defmacro do-dictionary ((key value dictionary &optional done) &body body)
  `(do-hash-table (,key ,value ,dictionary :done ,done) ,@body))

(defmacro do-dictionary-contents ((key value contents &key done) &body body)
  `(do-hash-table (,key ,value ,contents :done ,done) ,@body))

(defun singletonp (list)
  (and (consp list) (null (cdr list))))

(defun memberp (item list &optional (test #'eql))
  (and (member item list :test test) t))

(defun last-char (string)
  (char string (1- (length string))))

(defun split-list (list n)
  "Return the first N elements of LIST and the rest, as two values."
  (values (subseq list 0 n) (nthcdr n list)))

(defmacro push-last (val place)
  (alexandria:with-gensyms (new-cons list)
    `(let ((,new-cons (cons ,val nil))
           (,list ,place))
       (if ,list
           (rplacd-last ,list ,new-cons)
           (setf ,place ,new-cons)))))

(defmacro pushnew-last (val place &optional (test #'eql))
  (alexandria:once-only (val)
    `(unless (member ,val ,place :test ,test)
       (push-last ,val ,place))))

(defmacro npush-list (list place)
  `(setf ,place (nconc ,list ,place)))

(defun put (symbol key val)
  (setf (get symbol key) val))

(defvar *ignore-musts?* nil)

(defmacro must (expr &rest error-stuff)
  `(unless *ignore-musts?*
     (unless ,expr
       (error ,@error-stuff))))

(defmacro must-not (expr &rest rest)
  `(must (not ,expr) ,@rest))

(defmacro while (expr &body body)
  `(loop while ,expr do (progn ,@body)))

(defmacro until (expr &body body)
  `(loop until ,expr do (progn ,@body)))

(declaim (inline gethash-without-values))
(defun gethash-without-values (key hash-table &optional default)
  (gethash key hash-table default))

(declaim (inline sublisp-boolean))
(defun sublisp-boolean (object)
  "[Cyc] Convert OBJECT to T or NIL."
  (not (null object)))

(declaim (inline fixnump))
(defun fixnump (expr)
  (typep expr 'fixnum))

(declaim (inline doublep))
(defun doublep (expr)
  (typep expr 'double-float))

(defun function-spec-p (object)
  "SubL isFunctionSpec() — true if OBJECT is a valid function specifier:
either a function object or a symbol naming a bound function."
  (or (functionp object)
      (and (symbolp object)
           (fboundp object))))

(defmacro do-plist ((key val list) &body body)
  `(loop for (,key ,val) on ,list by #'cddr
        do (progn ,@body)))

(defmacro do-alist ((key val list) &body body)
  (alexandria:with-gensyms (cell)
    `(dolist (,cell ,list)
       (let ((,key (car ,cell))
             (,val (cdr ,cell)))
         ,@body))))

(defmacro dohash ((key val hashtable) &body body)
  `(block nil
     (maphash (lambda (,key ,val)
                (declare (ignorable ,key ,val))
                ,@body)
              ,hashtable)))

(defmacro dovector ((index val vector) &body body)
  ;; TODO - convert to DO, probably faster as this version maintains a hidden index anyway
  ;; All subl vectors are simple, saves some good speed
  `(loop for ,val across (the simple-vector ,vector)
         for ,index fixnum from 0
      do (progn ,@body)))

(defmacro dolistn ((index val list) &body body)
  "Like dolist, but also binds a 0-based index variable as the iteration progresses."
  `(let ((,index 0))
     (declare (fixnum ,index))
     (dolist (,val ,list)
       ,@body
       (incf ,index))))

(declaim (inline simple-reader-error))
(defun simple-reader-error (&rest rest)
  (apply #'error rest))

(declaim (inline make-vector))
(defun make-vector (size &optional initial-element)
  (make-array (list size) :initial-element initial-element))

;; These two are used as default functions, like IDENTITY
(defun true (&rest rest)
  (declare (ignore rest))
  t)

(defun false (&rest rest)
  (declare (ignore rest))
  nil)

(defun putf (plist indicator value)
  "Destructively returns a list with the added/changed, instead of mutating a place."
  (or (loop
         for cell on plist by #'cddr
         when (eq indicator (car cell))
         return (progn
                  (setf (car (cdr cell)) value)
                  plist))
      (cons indicator (cons value plist))))

;; [Clyc] 2026-12-30, NEW. SubL's BOOLEAN: T for anything but NIL
;; ((boolean 0) and (boolean "") are T on the server). The OpenCyc Java
;; client wraps its yes-or-no requests in it. In Common Lisp the name is only
;; a type, so the package shadows it and keeps the type under the new name.
(deftype boolean () 'cl:boolean)

(defun boolean (object)
  (and object t))

(defun remf (plist indicator)
  "Destructively returns a plist without the given key/indicator."
  (loop
     for prev = nil then cell
     for cell on plist by #'cddr
     do (when (eq indicator (car cell))
          (return-from remf
            (if prev
                (progn
                  (setf (cdr (cdr prev)) (cdr (cdr cell)))
                  plist)
                (cdr (cdr cell))))))
  plist)

(defmacro symbol-mapping (&rest plist)
  `(progn
     ,@ (loop for (from to) on plist by #'cddr
           collect `(progn
                      (define-symbol-macro ,from ',to)
                      (defmacro ,from (&rest rest) (cons ',to rest))))))

(defun read-32bit-be (stream)
  "Reads a 4-byte, unsigned, big-endian binary number from the stream."
  ;; TODO - might be faster if we read a single 4-byte sequence, then assemble from that.
  (logior (ash (read-byte stream) 24)
          (ash (read-byte stream) 16)
          (ash (read-byte stream) 8)
          (read-byte stream)))

;; [Clyc] SubL file functions that had no definition.
(defun open-binary (filename direction)
  (ecase direction
    (:input (open filename :direction :input :element-type '(unsigned-byte 8)))
    (:output (open filename :direction :output :element-type '(unsigned-byte 8)
                            :if-exists :supersede))))

(defun open-text (filename direction)
  (ecase direction
    (:input (open filename :direction :input :external-format :utf-8))
    (:output (open filename :direction :output :external-format :utf-8
                            :if-exists :supersede))))

(defun get-file-position (stream)
  (file-position stream))

(defun directory-p (path)
  (let ((p (probe-file path)))
    (and p (null (pathname-name p)) (null (pathname-type p)) t)))

;; [Clyc] SXHASH is shadowed so that KB objects can supply methods, but it had
;; no default method and did not descend into conses, so hashing anything that
;; was not a KB object failed.
(defgeneric sxhash (object))

(defmethod sxhash (object)
  (cl:sxhash object))

(defmethod sxhash ((object cons))
  (let ((hash 17) (count 0))
    (loop for cell = object then (cdr cell)
          while (and (consp cell) (< count 16))
          do (setf hash (logand most-positive-fixnum (+ (* 31 hash) (sxhash (car cell)))))
             (incf count)
          finally (when (and cell (atom cell))
                    (setf hash (logand most-positive-fixnum (+ (* 31 hash) (sxhash cell))))))
    hash))

;; [Clyc] Hash-combining helpers used by hand-expanded memoized functions.
(defun sxhash-calc-n (&rest objects)
  (sxhash objects))

(macrolet ((def (&rest names)
             `(progn ,@(loop for name in names
                             collect `(defun ,name (&rest objects) (sxhash objects))))))
  (def sxhash-calc-2 sxhash-calc-3 sxhash-calc-4 sxhash-calc-5 sxhash-calc-6 sxhash-calc-7))

;; [Clyc] SubL runtime functions that had no definition.
(defun current-process ()
  (bt:current-thread))

(defun compute-with-process-resource-tracking-results (start-internal-real-time)
  "[Clyc] SubL returned the CPU time used since tracking began, as a plist in
units of 100 nanoseconds. The port passes the starting value of
GET-INTERNAL-REAL-TIME, so this reports elapsed real time as user time."
  (list :user-time (round (* (- (get-internal-real-time) start-internal-real-time)
                             10000000)
                          internal-time-units-per-second)
        :system-time 0))

(defun valid-process-p (object)
  (and (bt:threadp object) (bt:thread-alive-p object)))

(defun booleanp (object)
  (or (eq object t) (null object)))

(defun not-eq (a b)
  (not (eq a b)))

(defun cconcatenate (sequence &rest sequences)
  (apply #'concatenate
         (cond ((stringp sequence) 'string)
               ((listp sequence) 'list)
               (t 'vector))
         sequence sequences))

;; [Clyc] SubL runtime variables that had no definition.
(defvar *suspend-type-checking?* nil)
(defvar *null-input* (make-concatenated-stream))
(defvar *null-output* (make-broadcast-stream))

(defun file-exists? (path)
  (and (probe-file path) t))

(declaim (inline set-file-position))
(defun set-file-position (stream index)
  (file-position stream index))

(defmacro on-error (form &body handler)
  `(handler-case ,form
     (error () ,@handler)))

(defmacro setf-error (place &body body)
  "If an error is raised in running BODY, store it in PLACE and return."
  ;; [Clyc] 2026-12-30: a stack or heap that ran out is caught too. The API
  ;; servers run each request under this macro, and a request of 20,000
  ;; nested parentheses (the reader runs out of stack) ended the whole image
  ;; (tools/tests/api-ill-requests-test.sh).
  `(handler-case (progn ,@body)
     ((or error storage-condition) (e) (setf ,place e))))

(declaim (inline get-process-id))
(defun get-process-id ()
  (sb-posix:getpid))

(defun gethash-and-remove (key hashtable &optional default)
  (multiple-value-bind (val found?) (gethash key hashtable)
    (if found?
        (progn
          (remhash key hashtable)
          val)
        default)))

(defmacro defpolymorphic (name args &body body)
  "Default args & body for the non-specialized default implementation."
  `(progn
     (cl:defgeneric ,name ,args)
     (cl:defmethod ,name ,args ,@body)))

;; duplicate function-spec-p removed — already defined at line 288

(defmacro prog1-let (((name val)) &body body)
  "Creates a single LET binding for a value to be returned."
  `(let ((,name ,val))
     ,@body
     ,name))

(defmacro prog1-when (val &body body)
  (alexandria:once-only (val)
    `(prog1 ,val
       (when ,val
         ,@body))))

;; A java ReentrantReadWriteLock allows multiple readers as long as there's no writer, or a single exclusive writer with no readers. So all will lock a central lock, check if it can work, or wait on an appropriate condition variable, and release the central lock. Exiting a "lock" will again gain the central lock, deregister itself, and notify any appropriate cv.
;; For optimization, fairness, and good ordering semantics, writers could be queued in order of attempt, and readers can block if a writer is already queued instead of starting new read work when write work is waiting.
;; TODO HACK - just to get this up and running, I'll serialize all access for now. Plus, I don't know how often this is used anyway.

(defstruct (rw-lock (:constructor %make-rw-lock))
  lock)

(defun new-rw-lock (name)
  (%make-rw-lock :lock (bt:make-recursive-lock name)))

(defmacro with-rw-read-lock ((rw-lock) &body body)
  `(bt:with-recursive-lock-held ((rw-lock-lock ,rw-lock))
     ,@body))

(defmacro with-rw-write-lock ((rw-lock) &body body)
  `(bt:with-recursive-lock-held ((rw-lock-lock ,rw-lock))
     ,@body))

;;; SubL process-wait — condition-variable based replacement for SubL's
;;; polling process_wait. The original SubL runtime polled with 1s sleeps;
;;; this implementation blocks on a condition variable so callers that signal
;;; the CV get instant wakeup, while a timeout handles periodic checks.

(defvar *process-wait-lock* (bt:make-lock "Process Wait Lock"))
(defvar *process-wait-cv* (bt:make-condition-variable :name "Process Wait CV"))

(defun process-wait (whostate predicate)
  "Block the calling thread until PREDICATE (a zero-arg function) returns non-NIL.
WHOSTATE is a descriptive string for debugging (ignored at present).
The predicate is polled, not run in a separate thread.

Implementation uses a condition variable (*process-wait-cv*) with a 1s fallback
timeout.  Code that changes state the predicate tests should call
  (bt:condition-notify *process-wait-cv*)
to wake the waiter immediately instead of waiting up to 1s."
  (declare (ignore whostate))
  (unless (funcall predicate)
    (bt:with-lock-held (*process-wait-lock*)
      (loop until (funcall predicate)
            do (bt:condition-wait *process-wait-cv* *process-wait-lock*
                                  :timeout 1))))
  t)

(defun process-wait-with-timeout (timeout whostate predicate)
  "Like PROCESS-WAIT, but gives up after TIMEOUT seconds.
Returns T if predicate became true, NIL on timeout.
Same condition-variable wakeup mechanism as process-wait."
  (declare (ignore whostate))
  (when (funcall predicate)
    (return-from process-wait-with-timeout t))
  (let ((deadline (+ (get-internal-real-time)
                     (* timeout internal-time-units-per-second))))
    (bt:with-lock-held (*process-wait-lock*)
      (loop
        (when (funcall predicate)
          (return t))
        (let ((remaining (/ (- deadline (get-internal-real-time))
                            internal-time-units-per-second)))
          (when (<= remaining 0)
            (return nil))
          (bt:condition-wait *process-wait-cv* *process-wait-lock*
                             :timeout (min remaining 1)))))))

(defun construct-filename (dir-list filename &optional ext rel?)
  ;; [Clyc] 2026-12-30 (forms test fistamp): built as text. Through
  ;; MAKE-PATHNAME the dot of the extension came back escaped ("/a/b/c\\.txt"),
  ;; which names no file; the server gives "/a/b/c.txt".
  (with-output-to-string (out)
    (unless rel? (write-string "/" out))
    (dolist (dir dir-list)
      (write-string (string dir) out)
      (write-string "/" out))
    (write-string filename out)
    (when ext
      (write-string "." out)
      (write-string ext out))))

(defun seed-random (&optional seed)
  (setf *random-state* (if seed
                           ;; Only SBCL provides a repeatable numeric random seeding
                           (sb-ext:seed-random-state seed)
                           (make-random-state t))))
                           


;;; [Clyc] The port uses predicate names as type specifiers, as in
;;; (declare (type assertion-p x)), following SubL's check-type. These make
;;; them real types. The predicates are defined later in the system.
(macrolet ((def (&rest names)
             `(progn ,@(loop for n in names
                             collect `(deftype ,n () '(satisfies ,n))))))
  (def assertion-p balanced-strategy-p binding-list-p cnf-p connected-conjunction-link-p constant-p direction-p el-fort-p el-strength-p executable-strategem-p fort-or-chlmt-p fort-p heuristic-balanced-strategy-p hl-module-p hl-support-module-p hlmt-p join-link-p join-ordered-link-p join-tactic-p mapped-problem-p possibly-naut-p problem-link-p problem-link-to-goal-p problem-p problem-store-p proof-p removal-link-p restriction-link-p sbhl-predicate-p strategy-p support-p tactic-p transformation-link-p transformation-tactic-p variable-p))

(macrolet ((def (&rest names)
             `(progn ,@(loop for n in names
                             collect `(deftype ,n ()
                                        '(satisfies ,(intern (format nil "~a-P" n) :clyc)))))))
  (def continuable-inference direction dnf fort simplest-inference new-inference))

;; [Clyc] SubL runtime switches that the API servers bind. They had no
;; definitions, so the bindings were lexical and did nothing; they still do
;; nothing here, but are now the special bindings the code means.
(cl:defvar *ignore-warns?* nil)
(cl:defvar *ignore-breaks?* nil)
(cl:defvar *continue-cerror?* nil)

;;; [Clyc] SubL forms that API clients send. The port's own code was translated
;;; out of these, so they had no definitions; a request such as
;;; (clet ((x 1)) (csetq x 2)) needs them.
(defmacro clet (bindings &body body) `(let* ,bindings ,@body))
(defmacro csetq (&rest pairs) `(setq ,@pairs))
(defmacro cmultiple-value-bind (vars form &body body) `(multiple-value-bind ,vars ,form ,@body))
(defmacro cor (&rest forms) `(if (or ,@forms) t nil))
(defmacro cnot (form) `(not ,form))
(defmacro cdotimes ((var count &optional result) &body body) `(dotimes (,var ,count ,result) ,@body))
(defmacro punless (test &body body) `(unless ,test ,@body))
(defmacro pcond (&rest clauses) `(cond ,@clauses))
(defmacro cinc (place &optional (delta 1)) `(incf ,place ,delta))
(defmacro cdec (place &optional (delta 1)) `(decf ,place ,delta))
(defmacro cpush (item place) `(push ,item ,place))
;; SubL's CPOP gives the list that is left, not the item taken off: on the
;; server (clet (a b) (csetq a '(1 2 3)) (csetq b (cpop a)) (list a b)) is
;; ((2 3) (2 3)) (the Java client's unit test).
(defmacro cpop (place) `(setf ,place (cdr ,place)))

;; [Clyc] SubL's IGNORE is a function that takes any arguments and returns NIL.
;; In CL the symbol names a declaration only, so the port's 'IGNORE handlers
;; were calls to an undefined function.
(defun subl-ignore (&rest args)
  (declare (ignore args))
  nil)

;; [Clyc] NEW: more of SubL's own operators, for forms that API clients send
;; (the OpenCyc Java client's unit tests script the image with them).
;; (ccatch TAG VAR FORM...) runs the forms; a value thrown to TAG is stored in
;; VAR.
(defmacro ccatch (tag var &body body)
  (let ((finished (gensym "FINISHED")) (value (gensym "VALUE")))
    `(let* ((,finished nil)
            (,value (catch ,tag ,@body (setq ,finished t) nil)))
       (unless ,finished (setq ,var ,value))
       nil)))
(defmacro cunwind-protect (protected &body cleanup) `(unwind-protect ,protected ,@cleanup))
;; [Clyc] 2027-01-02: DO*, not DO. SubL's CDO steps its variables one after
;; the other, so a later step sees the new value of an earlier variable: on
;; the OpenCyc server (cdo ((i 0 (+ i 1)) (acc nil (cons i acc))) ((= i 3) acc))
;; is (3 2 1), and was (2 1 0) here (forms test sublforms).
(defmacro cdo (vars end &body body) `(do* ,vars ,end ,@body))
(defmacro csetf (&rest pairs) `(setf ,@pairs))
(defmacro pcase (key &body clauses) `(case ,key ,@clauses))
(defmacro cprogv (symbols values &body body) `(progv ,symbols ,values ,@body))
(defmacro fwhen (test &body body) `(when ,test ,@body))
(defmacro funless (test &body body) `(unless ,test ,@body))

;; IGNORE called as a function, as SubL has it: (ignore a b) in a function a
;; client defines. The symbol is Common Lisp's, which names only a
;; declaration; giving it a function as well changes nothing else.
(eval-when (:load-toplevel :execute)
  (unless (fboundp 'cl:ignore)
    (sb-ext:unlock-package :common-lisp)
    (unwind-protect
         (setf (fdefinition 'cl:ignore) #'subl-ignore)
      (sb-ext:lock-package :common-lisp))))

(deftype problem-link-to-goal-p () '(satisfies problem-link-to-goal-p))

;; Their predicates were stripped in LarKC, so nothing is checked.
(macrolet ((def (&rest names)
             `(progn ,@(loop for n in names collect `(deftype ,n () t)))))
  (def argument argument-p assertion-type-p balanced-strategy-motivation-p bindings-p happiness-p hl-justification-p hl-term-p inference-dynamic-properties list-of-collections-p motivation-strategem-p multi-literal-problem-query-depth-signature-p possibly-cycl-sentence-p problem-query-depth-signature-p query-dynamic-properties ready-inference removal-strategem-p removal-strategy-p strategem-p strategic-context-p structural-proof-p subclause-spec-p transformation-strategem-p truth-p tv-p variable-map-p))

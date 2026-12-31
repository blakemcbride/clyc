#|
  Copyright (c) 2026 Clyc contributors

  This file is part of Clyc

  Licensed under the Apache License, Version 2.0 (the "License");
  you may not use this file except in compliance with the License.
  You may obtain a copy of the License at

      http://www.apache.org/licenses/LICENSE-2.0

  Unless required by applicable law or agreed to in writing, software
  distributed under the License is distributed on an "AS IS" BASIS,
  WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
  See the License for the specific language governing permissions and
  limitations under the License.
|#

(in-package :clyc)

;;; [Clyc] EXTENSION. NEW; nothing here is ported.
;;;
;;; The switch for what Clyc does beyond Cyc. An extension is anything the
;;; OpenCyc server does not answer and Clyc does. Each belongs to a group, and
;;; a group works only while it is in *CLYC-EXTENSIONS*: its inference
;;; modules test the list in their :required function, so a group that is
;;; off is never considered and costs nothing, and its facts (the files of
;;; kb-extensions/) are not loaded. With the list empty Clyc answers as Cyc
;;; does, and every comparison with the server is run that way.
;;;
;;; A group joins *CLYC-DEFAULT-EXTENSIONS* when its work is finished and
;;; tested; the groups in that list are on unless the start script is told
;;; otherwise (tools/clyc.sh --no-extensions, --extensions=LIST).

(defparameter *clyc-extension-groups*
  '(:units :event-dates :qualitative :metric-time :trends :abduction :sksi)
  "Every group of extensions there is or is planned.")

(defparameter *clyc-default-extensions* '(:units :event-dates)
  "The groups that are finished and tested: on unless asked otherwise.")

(defvar *clyc-extensions* *clyc-default-extensions*
  "The groups of extensions that are on.")

(defvar *clyc-loaded-extensions* nil
  "The groups whose facts have been loaded into this image. A saved world keeps
this, so that a world is not used with another setting than it was made with.")

(defparameter *clyc-extensions-directory*
  (merge-pathnames "kb-extensions/"
                   (make-pathname :name nil :type nil :version nil
                                  :defaults #.(or *compile-file-truename* *load-truename*)))
  "Where the fact files of the extension groups are: GROUP.lisp for each.")

(defparameter *clyc-extensions-mt-name* "ClycExtensionsMt")

(defvar *sksi-suppress?* nil
  "T while a sentence is asked of the KB alone (#$kbSentence, #$sourceSentence
with #$TheCurrentCycKB): the sources of the :sksi group then answer nothing.")

(defvar *sksi-only-source* nil
  "A source constant while a sentence is asked of that source alone.")

(defun clyc-extension-enabled? (group)
  "T when the extension group GROUP (a keyword) is on."
  (and (member group *clyc-extensions*) t))

(defun clyc-extensions-string (&optional (groups *clyc-extensions*))
  "GROUPS as the start script writes them: names in order, with commas; \"none\" for no group."
  (if groups
      (format nil "~(~{~a~^,~}~)" (sort (mapcar #'symbol-name groups) #'string<))
      "none"))

(defun parse-clyc-extensions (string)
  "The list of groups STRING names: names with commas between, or \"none\",
\"all\" or \"default\". An unknown name is an error."
  (let ((text (string-trim " " (string-downcase string))))
    (cond ((or (string= text "") (string= text "none")) nil)
          ((string= text "default") (copy-list *clyc-default-extensions*))
          ((string= text "all") (copy-list *clyc-extension-groups*))
          (t
           (let ((result nil)
                 (start 0))
             (loop
               (let* ((end (or (position #\, text :start start) (length text)))
                      (name (string-trim " " (subseq text start end)))
                      (group (find name *clyc-extension-groups*
                                   :key #'symbol-name :test #'string-equal)))
                 (when (plusp (length name))
                   (unless group
                     (error "No such group of extensions: ~a (there are: ~(~{~a~^, ~}~))"
                            name *clyc-extension-groups*))
                   (pushnew group result))
                 (when (>= end (length text))
                   (return))
                 (setf start (1+ end))))
             ;; in the order of the list of groups
             (remove-if-not (lambda (group) (member group result))
                            *clyc-extension-groups*))))))

(defun set-clyc-extensions (groups)
  "Turn on exactly GROUPS: a list of keywords, or a string as PARSE-CLYC-EXTENSIONS
takes. Facts are not loaded or removed by this; see LOAD-CLYC-EXTENSION-FACTS."
  (let ((groups (if (stringp groups) (parse-clyc-extensions groups) groups)))
    (dolist (group groups)
      (unless (member group *clyc-extension-groups*)
        (error "No such group of extensions: ~s" group)))
    (setf *clyc-extensions* (copy-list groups))))

(defun clyc-extension-file (group)
  (merge-pathnames (format nil "~(~a~).lisp" (symbol-name group))
                   *clyc-extensions-directory*))

(defun clyc-extensions-mt ()
  "The microtheory the facts of the extensions are in, made if it is not there."
  ;; the reader for constants belongs to a later file: they are found by name
  (let ((mt (find-constant *clyc-extensions-mt-name*))
        (vocabulary-mt (find-constant "UniversalVocabularyMt")))
    (unless (and mt (valid-constant? mt))
      (setf mt (cyc-create-new-permanent *clyc-extensions-mt-name*))
      (cyc-assert (list (find-constant "isa") mt (find-constant "Microtheory")) vocabulary-mt)
      (cyc-assert (list (find-constant "genlMt") mt (find-constant "BaseKB")) vocabulary-mt)
      (cyc-assert (list (find-constant "comment") mt
                        "[Clyc] The facts that Clyc's extensions add to the knowledge base: they are not part of OpenCyc.")
                  vocabulary-mt))
    mt))

(defun load-clyc-extension-file (file)
  "Assert the sentences of FILE. Its forms: (:constant \"Name\") makes a constant
that is not there yet, (:in MT) names the microtheory for what follows (at
first the extensions' own), and any other list is a sentence. Nothing is
evaluated and nothing goes to the journal. Returns the number asserted and
the number that failed."
  (let ((asserted 0)
        (failed 0)
        (mt nil))
    ;; the journal's variable belongs to a later file: bound by name
    (progv '(*kb-journal-file*) '(nil)
      (setf mt (clyc-extensions-mt))
      (with-open-file (stream file :direction :input :external-format :utf-8)
        (let ((*read-eval* nil)
              ;; 16387.064 is read as written, not cut to a single float
              (*read-default-float-format* 'double-float)
              (*package* (find-package :clyc)))
          (loop
            (let ((form (read stream nil :eof)))
              (when (eq form :eof)
                (return))
              (cond ((and (consp form) (eq (car form) :constant))
                     (let ((name (second form)))
                       (unless (and (stringp name) (find-constant name)
                                    (valid-constant? (find-constant name)))
                         (cyc-create-new-permanent name))))
                    ((and (consp form) (eq (car form) :in))
                     (setf mt (second form)))
                    ((and (consp form)
                          (not (tree-find-if (lambda (object)
                                               (and (constant-p object)
                                                    (not (valid-constant? object))))
                                             form))
                          (ignore-errors (cyc-assert form mt)))
                     (incf asserted))
                    (t
                     (incf failed)
                     (warn "Extension file ~a: not asserted: ~s" (file-namestring file) form))))))))
    (values asserted failed)))

(defun load-clyc-extension-facts (&optional (groups *clyc-extensions*))
  "Load the facts of each of GROUPS that this image does not hold yet. Returns
the number of sentences asserted and the number that failed."
  (let ((asserted 0)
        (failed 0))
    (dolist (group groups)
      (unless (member group *clyc-loaded-extensions*)
        (let ((file (clyc-extension-file group)))
          (when (probe-file file)
            (multiple-value-bind (file-asserted file-failed) (load-clyc-extension-file file)
              (incf asserted file-asserted)
              (incf failed file-failed))))
        (push group *clyc-loaded-extensions*)))
    (values asserted failed)))

(defun clyc-extensions-match-image? ()
  "T when the facts this image holds are those of the groups that are on. A
group cannot be taken out of an image again, so a world made with other
groups has to be built anew."
  (and (subsetp *clyc-loaded-extensions* *clyc-extensions*)
       (subsetp *clyc-extensions* *clyc-loaded-extensions*)))

(defun clyc-extensions-report (&optional (stream *standard-output*))
  "One line that says which extensions are on, for the start script and the tests."
  (format stream "~&;;; Clyc extensions: ~a~%" (clyc-extensions-string))
  *clyc-extensions*)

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
 
This file derives from work covered by the following copyright
and permission notice:

  Copyright (c) 1995-2009 Cycorp Inc.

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

;; TODO - this will not work as send-api-result is missing-larkc, but can be reconstituted.

;; Reconstructed from Internal Constants: $sym11$ CLET, $list12$ = binding list for
;; (*API-INPUT-PROTOCOL* *DEFAULT-API-INPUT-PROTOCOL*) etc. across the four protocol/method pairs.
(defmacro with-api-protocol-bindings (&body body)
  `(let ((*api-input-protocol* *default-api-input-protocol*)
         (*api-validate-method* *default-api-validate-method*)
         (*api-result-method* *default-api-result-method*)
         (*api-output-protocol* *default-api-output-protocol*))
     ,@body))

(defun api-server-handler (in-stream out-stream)
  (api-server-top-level in-stream out-stream))

(defparameter *within-api-server* nil)

;; [Clyc] Java wraps the server loop in Threads.set_process_priority to temporarily
;; boost priority for the duration of the connection, restoring the original on exit.
;; bordeaux-threads exposes no portable priority API (verified by searching its package
;; for PRIO — zero results), so this simplification drops the priority boost and only
;; sets up the dynamic bindings around the catch. If a priority hook is ever needed,
;; the path forward is an sbcl-only shim in subl-support.lisp using sb-thread:thread-os-thread
;; plus sb-posix:setpriority (POSIX nice values aren't a perfect match for SubL's numeric
;; priorities, so the mapping needs care).
(defun api-server-top-level (in-stream out-stream)
  (let ((*package* (find-package "CLYC"))
        (*read-default-float-format* 'double-float)
        (*print-readably* nil)
        (*read-eval* nil)
        (*within-api-server* t))
    (catch :api-quit
      (api-server-loop in-stream out-stream))))

(defun api-quit ()
  "[Cyc] Explicitly quit this API connection."
  (when *within-api-server*
    (throw :api-quit nil)))

;; (defun abort-api-server-process (process) ...) -- active declaration, no body

(defparameter *default-api-input-protocol* 'default-api-input-protocol
    "[Cyc] The default API input protocol to use.")
(defparameter *api-input-protocol* *default-api-input-protocol*)
(defparameter *default-api-validate-method* 'default-validate-api-request
    "[Cyc] The default API input validator to use.")
(defparameter *api-validate-method* *default-api-validate-method*
    "[Cyc] When non-NIL, a function which is called to validate any API request before evaluation.")
(deflexical *default-api-result-method* nil)
(defparameter *api-result-method* *default-api-result-method*
    "[Cyc] When non-NIL, a function which is called to transform any API result before returning the output.")
(defparameter *default-api-output-protocol* 'default-api-output-protocol
    "[Cyc] The default API output protocol to use.")
(defparameter *api-output-protocol* *default-api-output-protocol*)
(defun api-input-protocol ()
  *api-input-protocol*)

(defun api-output-protocol ()
  *api-output-protocol*)

(defparameter *api-in-stream* nil
    "[Cyc] The API input stream (for use by the java-api-kernel).")
(defparameter *api-out-stream* nil
    "[Cyc] The API output stream (for use by the java-api-kernel).")

(defun api-server-loop (in-stream out-stream)
  (let* ((*use-local-queue?* nil)
         (*the-cyclist* (the-cyclist))
         (*ke-purpose* *default-ke-purpose*)
         (*api-in-stream* in-stream)
         (*api-out-stream* out-stream)
         (*api-input-protocol* *default-api-input-protocol*)
         (*api-validate-method* *default-api-validate-method*)
         (*api-result-method* *default-api-result-method*)
         (*api-output-protocol* *default-api-output-protocol*)
         (*eval-in-api-env* (initialize-eval-in-api-env))
         (*eval-in-api-traced-fns* nil)
         (*eval-in-api-trace-log* "")
         (*ignore-warns?* t)
         (*ignore-breaks?* t)
         (*silent-progress?* t)
         (*continue-cerror?* t)
         (*standard-output* *null-output*)
         (*error-output* *null-output*))
    (while t
      (api-server-one-complete-request in-stream out-stream))))

(defun api-server-one-complete-request (in-stream out-stream)
  (let ((error-message nil)
        (api-request nil)
        (api-result nil))
    (setf-error error-message
      (setf api-request (read-api-request in-stream)))
    (unless error-message
      (setf-error error-message
        (validate-api-request api-request)))
    (unless error-message
      (setf-error error-message
        (record-api-request api-request)))
    ;; [Clyc] a request that is not a list (42, a string) ended the connection
    ;; without a reply: CAR was taken of it here. It now gets the error line.
    (if (and (consp api-request)
             (eq 'task-processor-request (car api-request)))
        (progn
          (bt:with-recursive-lock-held (*api-task-process-pool-lock*)
            (unless (api-task-processors-initialized-p)
              (initialize-api-task-processors)))
          (destructuring-bind (function request id priority requestor client-bindings uuid-string)
              api-request
            (declare (ignore function))
            (task-processor-request request id priority requestor client-bindings uuid-string)))
        (progn
          (unless error-message
            (setf-error error-message
              (setf api-result (perform-api-request api-request))))
          (if error-message
              (progn
                (send-api-result out-stream error-message t)
                (record-api-result error-message t))
              (progn
                (send-api-result out-stream api-result nil)
                (record-api-result api-result nil)))
          (update-api-protocol)))))

(defglobal *api-input-eof-marker* (make-symbol "API Input EOF Marker"))

(defun read-api-request (in-stream)
  (let ((request (funcall (api-input-protocol)
                          in-stream nil *api-input-eof-marker*)))
    (when (eq request *api-input-eof-marker*)
      (api-quit))
    request))

(defun validate-api-request (api-request)
  (if *api-validate-method*
      (funcall *api-validate-method* api-request)
      t))

;; [Clyc] Had no body in LarKC. A request must be a form whose operator names
;; something that can be called or expanded.
(defun default-validate-api-request (api-request)
  (when (clyc-nested-too-deep? api-request) ; [Clyc] 2026-12-30
    (error "Invalid API Request: nested more than ~d deep" *clyc-max-nesting-depth*))
  ;; [Clyc] 2026-12-31 (API sweep): Y-OR-N-P and YES-OR-NO-P are no API
  ;; functions on the server; here they made the request wait on the console.
  (unless (and (consp api-request)
               (symbolp (car api-request))
               (not (member (car api-request) '(y-or-n-p yes-or-no-p)))
               (or (fboundp (car api-request))
                   (special-operator-p (car api-request))))
    (error "Invalid API Request: ~s is not a valid API function symbol"
           (if (consp api-request) (car api-request) api-request)))
  t)

(defun valid-api-function-symbol (symbol)
  (and (symbolp symbol)
       (fboundp symbol)))

(defparameter *record-api-messages?* nil)
(defparameter *api-message-sink* nil
    "[Cyc] Either a list or a stream. If a list, the messages are stuck on the list. If a stream, the messages are output to it.")

(defun record-api-request (api-request)
  (when *record-api-messages?*
    (let ((sink *api-message-sink*))
      (cond
        ((streamp sink) (progn
                          (prin1 api-request sink)
                          (terpri sink)
                          (force-output sink)))
        ((listp sink) (push api-request *api-message-sink*))))))

(defun record-api-result (result error?)
  (when *record-api-messages?*
    (let ((sink *api-message-sink*))
      (cond
        ((streamp sink) (default-api-output-protocol sink result error?))
        ((listp sink) (push (list error? result) *api-message-sink*))))))

;; [Clyc] NEW. Each API connection and each task runs in its own thread, and
;; the engine was not written for two of them changing the KB, or one changing
;; it under another's query. Requests are therefore evaluated one at a time.
;; The Lisp prompt does not take this lock.
(deflexical *api-request-lock* (bt:make-recursive-lock "API request lock"))

(defmacro with-api-request-lock (&body body)
  `(bt:with-recursive-lock-held (*api-request-lock*)
     ,@body))

(defun perform-api-request (api-request)
  (reset-fi-error-state)
  ;; [Clyc] A request that ends another request (the Java client's cancel
  ;; and abort, TERMINATE-ACTIVE-TASK-PROCESS) is not made to wait for the
  ;; request it is to end.
  (let ((result (if (funcall 'clyc-task-termination-request-p api-request)
                    (cyc-api-eval api-request)
                    (with-api-request-lock (cyc-api-eval api-request)))))
    ;; [Clyc] The stripped call (11154) turned an FI error into an API error.
    (when (fi-error-signaled?)
      (reset-fi-error-state))
    (if *api-result-method*
        (funcall *api-result-method* result)
        result)))

;; (defun daml-api-result-transform (result) ...) -- active declaration, no body

(defun send-api-result (out-stream api-result error?)
  "[Cyc] Send API-RESULT to OUT-STREAM respecting ERROR?"
  ;; TODO - this contained a nonsensical (+ 1 2)?
  ;; TODO - should be easy to reimplement, likely api-output-protocol?  don't want to edit it in in translation yet though
  (on-error (funcall (api-output-protocol) out-stream api-result error?) ; [Clyc] was stripped (31555)
    (api-quit)))

;; [Clyc] Had no body in LarKC: one form of text.
(defun default-api-input-protocol (stream &optional eof-error-p eof-value)
  (read stream eof-error-p eof-value))

(defparameter *api-success-code* 200)
(defparameter *api-error-code* 500)

(defun default-api-output-protocol (out-stream api-result &optional error?)
  (let ((result-code (if error? *api-error-code* *api-success-code*)))
    ;; [Clyc] The reply is one line, and an error is sent as its message.
    (let ((*print-pretty* nil)
          (*print-circle* nil)
          (*print-length* nil)
          (*print-level* nil))
      (format out-stream "~d ~s" result-code
              (if (typep api-result 'condition)
                  (remove #\Newline (princ-to-string api-result))
                  api-result))))
  (terpri out-stream) ; [Clyc] was stripped (7458); the reply is one line
  (force-output out-stream)
  api-result)

;; (defun change-api-protocol (input-protocol output-protocol) ...) -- active declaration, no body
;; (defun change-api-result-method (result-method) ...) -- active declaration, no body

(defparameter *new-api-input-protocol* nil)
(defparameter *new-api-output-protocol* nil)

(defun update-api-protocol ()
  (when (and *new-api-input-protocol*
             *new-api-output-protocol*)
    (set-api-input-protocol *new-api-input-protocol*)
    (set-api-output-protocol *new-api-output-protocol*)
    (setf *new-api-input-protocol* nil)
    (setf *new-api-output-protocol* nil)))

(defun set-api-input-protocol (input-protocol)
  ;; TODO Java does checkType(input-protocol, FUNCTION-SPEC-P); function-spec-p is
  ;; referenced in this codebase (forward-modules.lisp) but not yet defined.
  (setf *api-input-protocol* input-protocol)
  t)

(defun set-api-output-protocol (output-protocol)
  ;; TODO Java does checkType(output-protocol, FUNCTION-SPEC-P); see above.
  (setf *api-output-protocol* output-protocol)
  t)

(defun api-port ()
  "[Cyc] Returns the local api-port according to defined system parameters."
  (+ *base-tcp-port* *fi-port-offset*))

;; (defun cyc-api-remote-eval (api-request machine port) ...) -- active declaration, no body, Cyc API
;; (defun cyc-api-channel-eval (api-request channel) ...) -- active declaration, no body
;; (defun cyc-api-channel-eval-internal (api-request channel) ...) -- active declaration, no body
;; (defun cyc-api-channel-output (channel api-result) ...) -- active declaration, no body
;; (defun cyc-api-channel-input (channel api-request) ...) -- active declaration, no body
;; (defun fi-server-top-level (in-stream out-stream) ...) -- active declaration, no body
;; (defun fi-quit () ...) -- active declaration, no body
;; (defun fi-port () ...) -- active declaration, no body

(deflexical *cyc-api-eof-exception* :eof)


;;; Setup

(toplevel
  (register-tcp-server-type :cyc-api 'api-server-handler :text)
  (declare-defglobal '*api-input-eof-marker*))


;;; Cyc API registrations

(register-cyc-api-function 'api-quit 'nil
    "Explicitly quit this api connection."
    'nil
    'nil)


(register-cyc-api-function 'cyc-api-remote-eval '(api-request machine port)
    "Evaluate API-REQUEST on MACHINE using the CYC-API server at TCP PORT"
    '((api-request consp) (machine stringp) (port integerp))
    'nil)


;;; [Clyc] Starting the servers. NEW. LarKC starts them from Java.

(defun default-unset-system-parameters ()
  "Give every system parameter that no parameters file has set its declared default."
  (dolist (entry *system-parameters*)
    (let ((name (first entry)))
      (when (and (boundp name)
                 (system-parameter-value-unset-p (symbol-value name)))
        (setf (symbol-value name) (second entry)))))
  nil)

(defun start-api-server (&optional (port (progn (default-unset-system-parameters) (api-port))))
  "Start the text API server: a client sends one form per request and gets back
one line, 200 and the result or 500 and an error message. Returns the port."
  (start-tcp-server port 'api-server-top-level)
  port)

(defun start-cfasl-server (&optional (port (progn (default-unset-system-parameters) (cfasl-port))))
  "Start the binary (CFASL) API server, the one the Java client uses."
  (start-tcp-server port 'cfasl-server-top-level '(unsigned-byte 8))
  port)

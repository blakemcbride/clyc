#|
  Copyright (c) 2026 Blake McBride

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

(in-package :clyc)

;;; [Clyc] EXTENSION :sksi. NEW, not ported. Encrypted connections (TLS) for
;;; the sources that are reached over the network, through the OpenSSL
;;; library of the machine (libssl). Like libsqlite3 it is loaded when first
;;; asked for, and its functions are found by name at each call, so an image
;;; built or started without it runs as before.
;;;
;;; A source asks for it with :TLS
;;;   T            encrypted, and the server's certificate must be signed by
;;;                an authority this machine trusts (or by :TLS-CA-FILE) and
;;;                be made out to the host's name
;;;   :NO-VERIFY   encrypted, the certificate not looked at: safe from one
;;;                who only listens, not from one who sits in the path
;;;   NIL          not encrypted
;;; TLS 1.2 is the oldest version taken.

(defparameter *sksi-tls-library-names*
  '("libssl.so.3" "libssl.so" "libssl.3.dylib" "libssl.dylib" "libssl-3-x64.dll"))

(defun sksi-tls-load ()
  (unless (sb-sys:find-foreign-symbol-address "SSL_CTX_new")
    (or (some (lambda (name)
                (ignore-errors (sb-alien:load-shared-object name :dont-save t) t))
              *sksi-tls-library-names*)
        (error "The OpenSSL library (libssl) is not installed on this machine, so no encrypted connection can be made.")))
  (unless (and (sb-sys:find-foreign-symbol-address "SSL_set1_host")
               (sb-sys:find-foreign-symbol-address "TLS_client_method"))
    (error "The OpenSSL library on this machine is too old (1.1.0 or later is needed)."))
  t)

(defmacro sksi-tls-call (name type &rest args)
  "Call the function NAME of libssl or libcrypto, found by name when called."
  `(sb-alien:alien-funcall
    (sb-alien:sap-alien
     (sb-sys:int-sap (or (sb-sys:find-foreign-symbol-address ,name)
                         (error "The OpenSSL library has no ~a." ,name)))
     ,type)
    ,@args))

(defun sksi-tls-error-text ()
  "The text of the oldest error OpenSSL holds for this thread, or NIL; the rest are dropped."
  (let ((code (sksi-tls-call "ERR_get_error" (function sb-alien:unsigned-long)))
        (text nil))
    (unless (zerop code)
      (let ((buffer (make-array 256 :element-type '(unsigned-byte 8) :initial-element 0)))
        (sb-sys:with-pinned-objects (buffer)
          (sksi-tls-call "ERR_error_string_n"
                         (function sb-alien:void sb-alien:unsigned-long
                                   sb-sys:system-area-pointer sb-alien:unsigned-long)
                         code (sb-sys:vector-sap buffer) 255))
        (setf text (sksi-utf8-string buffer 0 (or (position 0 buffer) 255))))
      (loop until (zerop (sksi-tls-call "ERR_get_error" (function sb-alien:unsigned-long)))))
    text))

(defclass sksi-tls-stream (sb-gray:fundamental-binary-input-stream
                           sb-gray:fundamental-binary-output-stream)
  ((ssl :initarg :ssl :accessor sksi-tls-ssl)
   (context :initarg :context :accessor sksi-tls-context)
   (verified? :initarg :verified? :reader sksi-tls-verified?)
   (input :initform (make-array 16384 :element-type '(unsigned-byte 8)) :reader sksi-tls-input)
   (input-position :initform 0 :accessor sksi-tls-input-position)
   (input-end :initform 0 :accessor sksi-tls-input-end)
   (output :initform (make-array 16384 :element-type '(unsigned-byte 8)) :reader sksi-tls-output)
   (output-end :initform 0 :accessor sksi-tls-output-end))
  (:documentation "A stream of bytes over a TLS connection."))

(defmethod stream-element-type ((stream sksi-tls-stream))
  '(unsigned-byte 8))

(defun sksi-tls-fill (stream)
  "Read what the connection has into the buffer; NIL at its end."
  (let* ((buffer (sksi-tls-input stream))
         (ssl (or (sksi-tls-ssl stream) (error "The encrypted connection is closed.")))
         (count (sb-sys:with-pinned-objects (buffer)
                  (sksi-tls-call "SSL_read"
                                 (function sb-alien:int sb-sys:system-area-pointer
                                           sb-sys:system-area-pointer sb-alien:int)
                                 ssl (sb-sys:vector-sap buffer) (length buffer)))))
    (cond ((plusp count)
           (setf (sksi-tls-input-position stream) 0
                 (sksi-tls-input-end stream) count)
           t)
          (t
           (let ((kind (sksi-tls-call "SSL_get_error"
                                      (function sb-alien:int sb-sys:system-area-pointer sb-alien:int)
                                      ssl count)))
             ;; 6: the other side closed the connection in good order
             (if (= kind 6)
                 nil
                 (error "The encrypted connection failed while reading~@[: ~a~]."
                        (sksi-tls-error-text))))))))

(defmethod sb-gray:stream-read-byte ((stream sksi-tls-stream))
  (if (or (< (sksi-tls-input-position stream) (sksi-tls-input-end stream))
          (sksi-tls-fill stream))
      (prog1 (aref (sksi-tls-input stream) (sksi-tls-input-position stream))
        (incf (sksi-tls-input-position stream)))
      :eof))

(defmethod sb-gray:stream-read-sequence ((stream sksi-tls-stream) (sequence vector)
                                         &optional (start 0) end)
  (let ((end (or end (length sequence)))
        (index start))
    (loop while (< index end)
          do (when (and (>= (sksi-tls-input-position stream) (sksi-tls-input-end stream))
                        (not (sksi-tls-fill stream)))
               (return))
             (let ((count (min (- end index)
                               (- (sksi-tls-input-end stream) (sksi-tls-input-position stream)))))
               (replace sequence (sksi-tls-input stream)
                        :start1 index :end1 (+ index count)
                        :start2 (sksi-tls-input-position stream))
               (incf index count)
               (incf (sksi-tls-input-position stream) count)))
    index))

(defun sksi-tls-flush (stream)
  (let ((buffer (sksi-tls-output stream))
        (end (sksi-tls-output-end stream))
        (ssl (or (sksi-tls-ssl stream) (error "The encrypted connection is closed.")))
        (start 0))
    (setf (sksi-tls-output-end stream) 0)
    (loop while (< start end)
          do (let ((count (sb-sys:with-pinned-objects (buffer)
                            (sksi-tls-call "SSL_write"
                                           (function sb-alien:int sb-sys:system-area-pointer
                                                     sb-sys:system-area-pointer sb-alien:int)
                                           ssl (sb-sys:sap+ (sb-sys:vector-sap buffer) start)
                                           (- end start)))))
               (unless (plusp count)
                 (error "The encrypted connection failed while writing~@[: ~a~]."
                        (sksi-tls-error-text)))
               (incf start count)))
    nil))

(defmethod sb-gray:stream-write-byte ((stream sksi-tls-stream) byte)
  (when (>= (sksi-tls-output-end stream) (length (sksi-tls-output stream)))
    (sksi-tls-flush stream))
  (setf (aref (sksi-tls-output stream) (sksi-tls-output-end stream)) byte)
  (incf (sksi-tls-output-end stream))
  byte)

(defmethod sb-gray:stream-write-sequence ((stream sksi-tls-stream) (sequence vector)
                                          &optional (start 0) end)
  (loop for index from start below (or end (length sequence))
        do (sb-gray:stream-write-byte stream (aref sequence index)))
  sequence)

(defmethod sb-gray:stream-finish-output ((stream sksi-tls-stream))
  (sksi-tls-flush stream))

(defmethod sb-gray:stream-force-output ((stream sksi-tls-stream))
  (sksi-tls-flush stream))

(defmethod close ((stream sksi-tls-stream) &key abort)
  (let ((ssl (sksi-tls-ssl stream))
        (context (sksi-tls-context stream)))
    (setf (sksi-tls-ssl stream) nil
          (sksi-tls-context stream) nil)
    (when ssl
      (unless abort
        (ignore-errors
         (sksi-tls-call "SSL_shutdown" (function sb-alien:int sb-sys:system-area-pointer) ssl)))
      (sksi-tls-call "SSL_free" (function sb-alien:void sb-sys:system-area-pointer) ssl))
    (when context
      (sksi-tls-call "SSL_CTX_free" (function sb-alien:void sb-sys:system-area-pointer) context))
    t))

(defun sksi-tls-mode (tls)
  "TLS, what a caller gave for :TLS, as NIL, :VERIFY or :NO-VERIFY."
  (case tls
    ((nil) nil)
    ((t :verify) :verify)
    (:no-verify :no-verify)
    (t (error "For :TLS give T (encrypted, the certificate checked), :NO-VERIFY (encrypted, not checked) or NIL."))))

(defun sksi-tls-wrap (socket host tls &optional ca-file)
  "Start TLS on the connected usocket SOCKET to HOST and return the stream to
use from here on (never the socket's own again). TLS is :VERIFY or
:NO-VERIFY; CA-FILE, a file of certificates in PEM form, is trusted beside
the authorities of the machine."
  (sksi-tls-load)
  (let* ((mode (or (sksi-tls-mode tls) (error "No TLS was asked for.")))
         (native (usocket:socket socket))
         (descriptor (sb-bsd-sockets:socket-file-descriptor native))
         (null-sap (sb-sys:int-sap 0))
         (context nil) (ssl nil) (done? nil))
    (when (and ca-file (not (probe-file ca-file)))
      (error "There is no file ~a." ca-file))
    ;; OpenSSL reads and writes the descriptor itself and waits on it
    (setf (sb-bsd-sockets:non-blocking-mode native) nil)
    (sksi-tls-error-text)
    (unwind-protect
         (progn
           (setf context
                 (sksi-tls-call "SSL_CTX_new"
                                (function sb-sys:system-area-pointer sb-sys:system-area-pointer)
                                (sksi-tls-call "TLS_client_method"
                                               (function sb-sys:system-area-pointer))))
           (when (zerop (sb-sys:sap-int context))
             (setf context nil)
             (error "OpenSSL gave no context~@[: ~a~]." (sksi-tls-error-text)))
           ;; SSL_CTRL_SET_MIN_PROTO_VERSION = 123, TLS 1.2 = #x0303
           (sksi-tls-call "SSL_CTX_ctrl"
                          (function sb-alien:long sb-sys:system-area-pointer sb-alien:int
                                    sb-alien:long sb-sys:system-area-pointer)
                          context 123 #x0303 null-sap)
           (when (eq mode :verify)
             (sksi-tls-call "SSL_CTX_set_default_verify_paths"
                            (function sb-alien:int sb-sys:system-area-pointer) context)
             (when ca-file
               (unless (= 1 (sksi-tls-call "SSL_CTX_load_verify_locations"
                                           (function sb-alien:int sb-sys:system-area-pointer
                                                     (sb-alien:c-string :external-format :utf-8)
                                                     sb-sys:system-area-pointer)
                                           context (namestring (truename ca-file)) null-sap))
                 (error "~a holds no certificates OpenSSL can read~@[: ~a~]."
                        ca-file (sksi-tls-error-text)))))
           ;; SSL_VERIFY_PEER = 1, SSL_VERIFY_NONE = 0
           (sksi-tls-call "SSL_CTX_set_verify"
                          (function sb-alien:void sb-sys:system-area-pointer sb-alien:int
                                    sb-sys:system-area-pointer)
                          context (if (eq mode :verify) 1 0) null-sap)
           (setf ssl (sksi-tls-call "SSL_new"
                                    (function sb-sys:system-area-pointer sb-sys:system-area-pointer)
                                    context))
           (when (zerop (sb-sys:sap-int ssl))
             (setf ssl nil)
             (error "OpenSSL gave no connection~@[: ~a~]." (sksi-tls-error-text)))
           (unless (= 1 (sksi-tls-call "SSL_set_fd"
                                       (function sb-alien:int sb-sys:system-area-pointer sb-alien:int)
                                       ssl descriptor))
             (error "OpenSSL did not take the connection~@[: ~a~]." (sksi-tls-error-text)))
           ;; the name asked for (SSL_CTRL_SET_TLSEXT_HOSTNAME = 55), unless
           ;; the host is given as an address
           (unless (or (every (lambda (char) (or (digit-char-p char) (char= char #\.))) host)
                       (find #\: host))
             (sksi-tls-call "SSL_ctrl"
                            (function sb-alien:long sb-sys:system-area-pointer sb-alien:int
                                      sb-alien:long (sb-alien:c-string :external-format :utf-8))
                            ssl 55 0 host))
           (when (eq mode :verify)
             ;; the certificate must be made out to this host
             (unless (= 1 (sksi-tls-call "SSL_set1_host"
                                         (function sb-alien:int sb-sys:system-area-pointer
                                                   (sb-alien:c-string :external-format :utf-8))
                                         ssl host))
               (error "OpenSSL did not take the host's name.")))
           (unless (= 1 (sksi-tls-call "SSL_connect"
                                       (function sb-alien:int sb-sys:system-area-pointer) ssl))
             (let ((result (sksi-tls-call "SSL_get_verify_result"
                                          (function sb-alien:long sb-sys:system-area-pointer) ssl))
                   (text (sksi-tls-error-text)))
               (if (and (eq mode :verify) (/= 0 result))
                   (error "The certificate of ~a was not accepted (OpenSSL's verify result ~d~@[: ~a~]). It must be signed by an authority this machine trusts, or by :TLS-CA-FILE, and be made out to that name."
                          host result text)
                   (error "No encrypted connection to ~a could be made~@[: ~a~]." host text))))
           (when (and (eq mode :verify)
                      (/= 0 (sksi-tls-call "SSL_get_verify_result"
                                           (function sb-alien:long sb-sys:system-area-pointer) ssl)))
             (error "The certificate of ~a was not accepted." host))
           (setf done? t)
           (make-instance 'sksi-tls-stream :ssl ssl :context context
                                           :verified? (eq mode :verify)))
      (unless done?
        (when ssl
          (sksi-tls-call "SSL_free" (function sb-alien:void sb-sys:system-area-pointer) ssl))
        (when context
          (sksi-tls-call "SSL_CTX_free" (function sb-alien:void sb-sys:system-area-pointer)
                         context))))))

(defun sksi-stream-verified-tls? (stream)
  "T when STREAM is an encrypted connection whose certificate was checked."
  (and (typep stream 'sksi-tls-stream) (sksi-tls-verified? stream) t))

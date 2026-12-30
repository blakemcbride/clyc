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
;; Originally larkc-3.0/src/main/java/com/cyc/tool/subl/jrtl/nativeCode/subLisp/Tcp.java

(defvar *retain-client-socket?* nil)
(defvar *tcp-localhost-only? nil)
(defvar *remote-hostname* nil)
(defvar *remote-address* nil)

(defvar *port-to-server-socket-process-map* (make-hash-table :synchronized t)
  "Maps numeric port to usocket listener socket")

(defun open-tcp-stream (host port)
  ;; java.net.ServerSocket deals with bytes
  (usocket:socket-connect host port :element-type '(unsigned-byte 8)))

;; [Clyc] The servers evaluate what a client sends, so by default they listen on
;; the loopback address only. Bind this to another address (or NIL for every
;; interface) only on a network you trust.
(defvar *tcp-server-bind-host* "127.0.0.1"
  "The address TCP servers listen on.")

(defun tcp-server-serve-connection (connection handler)
  "Run HANDLER on CONNECTION's stream, then close it unless the handler asked to
keep it by setting *RETAIN-CLIENT-SOCKET?*, as the Java API's passive socket does."
  (let ((*retain-client-socket?* nil)
        (stream (usocket:socket-stream connection)))
    (unwind-protect
         ;; [Clyc] 2026-12-30: a stack or heap that ran out while one
         ;; connection was served ends that connection, not the image
         (handler-case (funcall handler stream stream)
           ((or error storage-condition) () nil))
      (unless *retain-client-socket?*
        (ignore-errors (usocket:socket-close connection))))))

(defun start-tcp-server (port handler &optional (element-type 'character))
  ;; [Clyc] Rewritten. The first version used USOCKET:SOCKET-SERVER, which ran
  ;; in the calling thread, bound every interface, passed the handler one
  ;; stream where the Cyc handlers take two, and always closed the connection.
  (let* ((listener (usocket:socket-listen *tcp-server-bind-host* port
                                          :reuse-address t
                                          :element-type element-type))
         (name (format nil "Socket Server (port: ~a handler: ~a)" port handler)))
    (bt:make-thread
     (lambda ()
       (unwind-protect
            (loop
              (let ((connection (usocket:socket-accept listener :element-type element-type)))
                (bt:make-thread (lambda () (tcp-server-serve-connection connection handler))
                                :name (format nil "~a connection" name))))
         (ignore-errors (usocket:socket-close listener))))
     :name name)
    (setf (gethash port *port-to-server-socket-process-map*) listener)))

(defun stop-tcp-server (port)
  (or (sb-ext:with-locked-hash-table (*port-to-server-socket-process-map*)
        (gethash-and-remove port *port-to-server-socket-process-map*))
      (error "~s is not a TCP server port designator." port)))


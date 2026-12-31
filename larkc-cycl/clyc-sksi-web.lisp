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

;;; [Clyc] EXTENSION :sksi. NEW, not ported. A file on a web server as a
;;; source: (sksi-register-source KS :driver :csv :url "https://host/file.csv")
;;; or :driver :ntriples. Cyc's web sources (#$WebPage-AIS) are pages read by
;;; a parsing program the KB names (#$httpdRequestSubLParsingProgramForSKS);
;;; that would let a fact in the KB choose code to run, so it is not done.
;;; Here the address comes from the Lisp prompt only, as for every source,
;;; and what is fetched is read as CSV or N-Triples, never by the Lisp reader.
;;;
;;; One GET, through the client of the SPARQL driver (clyc-sksi-sparql.lisp):
;;; no redirect is followed, an https address has its certificate checked
;;; unless :tls :no-verify, a password goes only to this machine or over a
;;; checked encrypted connection unless :allow-cleartext-password, and the
;;; answer may be at most *SKSI-HTTP-MAX-RESPONSE* bytes. The rows are kept
;;; and the file is fetched again when a question comes more than
;;; *SKSI-WEB-REFRESH-SECONDS* after the last fetch.

(defparameter *sksi-web-refresh-seconds* 300
  "A file on a web server is fetched again for a question that comes more than this many seconds after it was last fetched.")

(defun sksi-web-describe (source)
  (let ((spec (sksi-source-spec source)))
    (format nil "the file ~a://~a~@[:~d~]~a~@[, signed in as ~a~]"
            (getf spec :scheme) (getf spec :host)
            (and (/= (getf spec :port) (if (string= "https" (getf spec :scheme)) 443 80))
                 (getf spec :port))
            (let ((path (getf spec :path)))
              ;; what follows a ? may hold a key: not shown
              (subseq path 0 (or (position #\? path) (length path))))
            (getf spec :user))))

(defun sksi-web-refresh (source &optional force?)
  "Fetch the file of SOURCE if it has not been fetched in the last
*SKSI-WEB-REFRESH-SECONDS* (or FORCE?), and read its rows."
  (flet ((due? ()
           (let ((fetched (sksi-source-file-date source)))
             (or force? (null fetched)
                 (> (- (get-universal-time) fetched) *sksi-web-refresh-seconds*)))))
    (when (due?)
      (bt:with-lock-held ((sksi-source-lock source))
        (when (due?)
          (let ((spec (sksi-source-spec source))
                (name (sksi-web-describe source)))
            (multiple-value-bind (status body)
                (sksi-http-request "GET" spec nil nil
                                   (if (eq :ntriples (sksi-source-driver source))
                                       "application/n-triples, text/plain;q=0.9, */*;q=0.1"
                                       "text/csv, text/plain;q=0.9, */*;q=0.1"))
              (unless (= status 200)
                (error "~a answered ~d for ~a." (getf spec :host) status name))
              (multiple-value-bind (columns rows)
                  (if (eq :ntriples (sksi-source-driver source))
                      (values (copy-list *sksi-ntriples-columns*)
                              (with-input-from-string (in body) (sksi-ntriples-rows in name)))
                      (sksi-csv-table body name))
                (setf (sksi-source-columns source) columns
                      (sksi-source-rows-cache source) rows
                      (sksi-source-file-date source) (get-universal-time))))))))
    nil))

(defun sksi-refresh-source (ks)
  "Fetch the file of the web source KS again now. Returns the number of its rows."
  (let ((source (or (sksi-find-source (sksi-ks ks))
                    (error "~s is not registered." ks))))
    (unless (and (member (sksi-source-driver source) '(:csv :ntriples))
                 (sksi-source-spec source))
      (error "~s is no file on a web server." ks))
    (sksi-web-refresh source t)
    (length (sksi-source-rows-cache source))))

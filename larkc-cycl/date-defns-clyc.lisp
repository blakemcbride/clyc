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

;;; [Clyc] The #$evaluationDefn functions for calendar dates. NEW: Cyc's own
;;; date code was not in the LarKC release. The behaviour is the OpenCyc 4.0
;;; server's, found by asking it (tools/tests/answers-test.sh evaluate).
;;;
;;; A date is a nest of function terms, coarsest innermost:
;;;   (#$SecondFn 7 (#$MinuteFn 9 (#$HourFn 23 (#$DayFn 28 (#$MonthFn #$February (#$YearFn 2001))))))
;;; and any outer part may be left off, so (#$YearFn 2001) is a date too. Here
;;; a date is a list (year month day hour minute second) cut to the fields it
;;; has; its length is its precision, 1 for a year to 6 for a second. The
;;; calendar is the Gregorian one throughout, with no time zones.

(defun date-month-constants ()
  (list #$January #$February #$March #$April #$May #$June #$July #$August
        #$September #$October #$November #$December))

(defun date-day-of-week-constants ()
  "Monday first."
  (list #$Monday #$Tuesday #$Wednesday #$Thursday #$Friday #$Saturday #$Sunday))

(defun date-duration-units ()
  "The duration unit for each precision, coarsest first."
  (list #$YearsDuration #$MonthsDuration #$DaysDuration #$HoursDuration
        #$MinutesDuration #$SecondsDuration))

(defun date-functions ()
  (list #$YearFn #$MonthFn #$DayFn #$HourFn #$MinuteFn #$SecondFn))

;; [Clyc] NEW: the indexical dates. The server gives #$Now and #$Now-Indexical
;; to the second and the three day indexicals as days, in local time, and
;; takes them wherever a date is wanted ((#$laterThan #$Now (#$YearFn 2000))).
;; It gives nothing for #$TheYear-Indexical.
(defun indexical-date-fields (term)
  "The fields of the date an indexical TERM stands for now, or NIL."
  (flet ((now (precision day-offset)
           (multiple-value-bind (second minute hour day month year) (get-decoded-time)
             (date-from-seconds (+ (date-seconds (list year month day hour minute second))
                                   (* 86400 day-offset))
                                precision))))
    (cond ((member term (list #$Now #$Now-Indexical)) (now 6 0))
          ((eq term #$Today-Indexical) (now 3 0))
          ((eq term #$Yesterday-Indexical) (now 3 -1))
          ((eq term #$Tomorrow-Indexical) (now 3 1)))))

(defvar *parse-indexical-dates?* nil
  "Whether PARSE-DATE takes an indexical for a date. The server does in
#$laterThan and not in #$timeElapsed or (#$YearOfDateFn #$Today-Indexical).")

(define-evaluation-function cyc-indexical-referent (term)
  (or (and (fort-p term) (indexical-referent-term-p term) (indexical-referent-expand term))
      (throw-unevaluatable)))

(defun parse-date (object)
  "OBJECT, a date term, as a list of its fields, or a throw to :UNEVALUATABLE."
  (let ((object (nart-expand object)))
    (let ((indexical (and *parse-indexical-dates?* (fort-p object) (indexical-date-fields object))))
      (when indexical
        (return-from parse-date indexical)))
    (labels ((fail () (throw-unevaluatable))
             (parse (term)
               (unless (and (consp term) (listp (cdr term))) (fail))
               (let ((precision (position (car term) (date-functions))))
                 (cond ((null precision) (fail))
                       ((zerop precision)
                        (unless (and (= 2 (length term)) (integerp (second term))) (fail))
                        (list (second term)))
                       (t
                        (unless (= 3 (length term)) (fail))
                        (let ((outer (parse (third term)))
                              (value (if (= precision 1)
                                         (let ((month (position (second term) (date-month-constants))))
                                           (and month (1+ month)))
                                         (second term))))
                          (unless (and (integerp value) (= precision (length outer))) (fail))
                          (append outer (list value))))))))
      (let ((date (parse object)))
        (unless (equal date (date-normalize date)) (fail))
        date))))

(defun date-term (date)
  "The date term for DATE, a list of fields."
  (let ((term (list #$YearFn (first date))))
    (loop for value in (rest date)
          for function in (rest (date-functions))
          do (setf term (list function
                              (if (eq function #$MonthFn)
                                  (nth (1- value) (date-month-constants))
                                  value)
                              term)))
    term))

(defun date-day-number (year month day)
  "Days from 1 March of year 0 to the given day; MONTH and DAY may be out of range."
  (multiple-value-bind (extra-years month-index) (floor (1- month) 12)
    (let* ((year (+ year extra-years))
           (month (1+ month-index))
           (y (if (<= month 2) (1- year) year))
           (m (if (<= month 2) (+ month 9) (- month 3))))
      (+ (* 365 y) (floor y 4) (- (floor y 100)) (floor y 400)
         (floor (+ (* 153 m) 2) 5)
         (1- day)))))

(defun date-from-day-number (day-number)
  "The year, month and day of DAY-NUMBER."
  (let* ((era (floor day-number 146097))
         (day-of-era (- day-number (* era 146097)))
         (year-of-era (floor (- day-of-era
                                (floor day-of-era 1460)
                                (- (floor day-of-era 36524))
                                (floor day-of-era 146096))
                             365))
         (day-of-year (- day-of-era (+ (* 365 year-of-era) (floor year-of-era 4)
                                       (- (floor year-of-era 100)))))
         (m (floor (+ (* 5 day-of-year) 2) 153))
         (day (1+ (- day-of-year (floor (+ (* 153 m) 2) 5))))
         (month (if (< m 10) (+ m 3) (- m 9)))
         (year (+ year-of-era (* era 400) (if (<= month 2) 1 0))))
    (values year month day)))

(defun date-seconds (date)
  "Seconds from the start of 1 March of year 0 to the start of DATE."
  (destructuring-bind (year &optional (month 1) (day 1) (hour 0) (minute 0) (second 0)) date
    (+ (* 86400 (date-day-number year month day)) (* 3600 hour) (* 60 minute) second)))

(defun date-from-seconds (seconds precision)
  (multiple-value-bind (day-number rest) (floor seconds 86400)
    (multiple-value-bind (year month day) (date-from-day-number day-number)
      (multiple-value-bind (hour rest) (floor rest 3600)
        (multiple-value-bind (minute second) (floor rest 60)
          (subseq (list year month day hour minute second) 0 precision))))))

(defun date-normalize (date)
  "DATE with fields that are out of range carried into the next: 30 February
of a year with 28 days in February is 2 March."
  (date-from-seconds (date-seconds date) (length date)))

(defun date-end-seconds (date)
  "Seconds to the start of the period that follows DATE."
  (let ((next (copy-list date)))
    (incf (car (last next)))
    (date-seconds next)))

(defun date-shift (date unit-term direction)
  "DATE moved by the duration UNIT-TERM, forward when DIRECTION is 1 and back
when it is -1. The result has the precision of DATE. A duration in the date's
own unit or a coarser one is added to that field (a whole number only); one in
a finer unit is first rounded up to a whole number of the date's own unit, so a
year and a day later is the next year."
  (multiple-value-bind (unit low high) (parse-quantity unit-term)
    (let ((unit-precision (position unit (date-duration-units)))
          (precision (length date))
          (date (copy-list date)))
      ;; [Clyc] 2027-01-02 (forms test datecnt): a duration below nothing
      ;; moves the date the other way, as on the server: three months
      ;; before March 2100 with (#$MonthsDuration -3) is June 2100, and a
      ;; day less (#$MinutesDuration -3) is the same day (the finer unit is
      ;; rounded up, to none). It had no value here.
      (unless (and unit-precision (= low high)) (throw-unevaluatable))
      (incf unit-precision)
      (cond ((<= unit-precision precision)
             (unless (integerp low) (throw-unevaluatable))
             (incf (nth (1- unit-precision) date) (* direction low)))
            (t
             (incf (nth (1- precision) date)
                   (* direction (ceiling (date-duration-in-unit low unit-precision precision))))))
      (date-normalize date))))

(defun date-duration-in-unit (amount from to)
  "AMOUNT of the unit of precision FROM in the coarser unit of precision TO.
ASSUMPTION: a month is taken as 30 days and a year as 365 days or 12 months;
the server's answers fit that but do not settle it."
  (let ((seconds-per '(nil nil 86400 3600 60 1)))
    (cond ((= from 2) (/ amount 12))
          ((= to 1) (/ (* amount (nth (1- from) seconds-per)) (* 365 86400)))
          ((= to 2) (/ (* amount (nth (1- from) seconds-per)) (* 30 86400)))
          (t (/ (* amount (nth (1- from) seconds-per)) (nth (1- to) seconds-per))))))

(defmacro define-date-function (name lambda-list &body body)
  `(defun ,name (&rest args)
     (handler-case
         (destructuring-bind ,lambda-list
             (evaluation-spread-args args ,(length lambda-list))
           ,@body)
       (error () (throw-unevaluatable)))))

(define-date-function cyc-date-after (date duration)
  (date-term (date-shift (parse-date date) duration 1)))

(define-date-function cyc-date-before (date duration)
  (date-term (date-shift (parse-date date) duration -1)))

(define-date-function cyc-later-than (a b)
  ;; A is later than B when A starts after B has ended.
  (let ((*parse-indexical-dates?* t))
    (>= (date-seconds (parse-date a)) (date-end-seconds (parse-date b)))))

(define-date-function cyc-date-subsumes (a b)
  (let ((a (parse-date a)) (b (parse-date b)))
    (and (<= (date-seconds a) (date-seconds b))
         (<= (date-end-seconds b) (date-end-seconds a)))))

(define-date-function cyc-time-elapsed (a b)
  ;; The time between the starts of the two dates, in the unit of the finer one.
  (let* ((a (parse-date a))
         (b (parse-date b))
         (precision (max (length a) (length b)))
         (amount (case precision
                   (1 (- (first b) (first a)))
                   (2 (- (+ (* 12 (first b)) (or (second b) 1))
                         (+ (* 12 (first a)) (or (second a) 1))))
                   (t (/ (- (date-seconds b) (date-seconds a))
                         (nth (- precision 3) '(86400 3600 60 1)))))))
    (list (nth (1- precision) (date-duration-units)) (abs amount))))

(define-date-function cyc-year-of-date (date)
  (first (parse-date date)))

(define-date-function cyc-month-of-date (date)
  (let ((date (parse-date date)))
    (if (>= (length date) 2)
        (nth (1- (second date)) (date-month-constants))
        (throw-unevaluatable))))

(define-date-function cyc-day-number-of-date (date)
  (let ((date (parse-date date)))
    (if (>= (length date) 3) (third date) (throw-unevaluatable))))

(define-date-function cyc-day-of-date (date)
  (let ((date (parse-date date)))
    (if (>= (length date) 3)
        (date-term (subseq date 0 3))
        (throw-unevaluatable))))

(defun date-day-of-week (date)
  "0 for Monday to 6 for Sunday. DATE has a day."
  (unless (>= (length date) 3) (throw-unevaluatable))
  ;; Day number 0, 1 March of year 0, was a Wednesday.
  (mod (+ 2 (date-day-number (first date) (second date) (third date))) 7))

(define-date-function cyc-day-of-week-of-date (date)
  (nth (date-day-of-week (parse-date date)) (date-day-of-week-constants)))

(defun date-seek-day-of-week (day-of-week date direction inclusive?)
  "The nearest day in DIRECTION from DATE that is a DAY-OF-WEEK."
  (let* ((date (parse-date date))
         (wanted (position day-of-week (date-day-of-week-constants)))
         (day (subseq date 0 (min 3 (length date)))))
    (unless wanted (throw-unevaluatable))
    (let* ((distance (mod (* direction (- wanted (date-day-of-week day))) 7))
           (distance (if (and (zerop distance) (not inclusive?)) 7 distance)))
      (incf (third day) (* direction distance))
      (date-term (date-normalize day)))))

(define-date-function cyc-day-of-week-after-date (day-of-week date)
  (date-seek-day-of-week day-of-week date 1 nil))
(define-date-function cyc-day-of-week-after-date-inclusive (day-of-week date)
  (date-seek-day-of-week day-of-week date 1 t))
(define-date-function cyc-day-of-week-prior-to-date (day-of-week date)
  (date-seek-day-of-week day-of-week date -1 nil))
(define-date-function cyc-day-of-week-prior-to-date-inclusive (day-of-week date)
  (date-seek-day-of-week day-of-week date -1 t))

(define-date-function cyc-date-initial-second (date)
  (date-term (date-from-seconds (date-seconds (parse-date date)) 6)))

(define-date-function cyc-date-final-second (date)
  (date-term (date-from-seconds (1- (date-end-seconds (parse-date date))) 6)))

(define-date-function cyc-seconds-since-1970-to-date (seconds)
  (unless (integerp seconds) (throw-unevaluatable))
  (date-term (date-from-seconds (+ seconds (date-seconds '(1970))) 6)))

(define-date-function cyc-date-from-integer (integer)
  ;; YYYYMMDD. The server gives nonsense for a shorter number; here that is
  ;; unevaluatable.
  ;; [Clyc] 2026-12-30 (evalall): the server reads any number so, and a
  ;; month of 0 is January: 3 is (#$DayFn 3 (#$MonthFn #$January (#$YearFn 0))).
  (unless (and (integerp integer) (<= 0 integer 99991231)) (throw-unevaluatable))
  (when (< integer 10000101)
    (multiple-value-bind (year rest) (floor integer 10000)
      (multiple-value-bind (month day) (floor rest 100)
        (return-from cyc-date-from-integer
          (list #$DayFn day
                (list #$MonthFn (nth (max 0 (1- (min month 12))) (date-month-constants))
                      (list #$YearFn year)))))))
  (multiple-value-bind (year rest) (floor integer 10000)
    (multiple-value-bind (month day) (floor rest 100)
      (date-term (parse-date (date-term (list year month day)))))))

(defun date-rest-args (args)
  "ARGS of a date function of any arity: they come as one list of the dates, or spread."
  (let ((only (first args)))
    (if (and (= 1 (length args)) (consp only) (not (fort-p (first only))))
        only
        args)))

;; [Clyc] 2026-12-30 (evalall): any number of dates. One is itself; of
;; several the earliest to start and the latest to end are the ends.
(defun cyc-minimal-time-interval-covering-dates (&rest args)
  (handler-case
      (let* ((dates (mapcar #'parse-date (date-rest-args args)))
             (first-date (first (sort (copy-list dates) #'< :key #'date-seconds)))
             (last-date (first (sort (copy-list dates) #'> :key #'date-end-seconds))))
        (cond ((null dates) (throw-unevaluatable))
              ((equal first-date last-date) (date-term first-date))
              (t (list #$TimeIntervalInclusiveFn (date-term first-date) (date-term last-date)))))
    (error () (throw-unevaluatable))))

(defun cyc-temporal-intersection (&rest args)
  (handler-case
      (let ((terms (date-rest-args args)))
        (cond ((null terms) (throw-unevaluatable))
              ((null (cdr terms)) (date-term (parse-date (first terms))))
              (t (reduce (lambda (so-far next)
                           (if (eq so-far #$TheEmptyTimeInterval)
                               so-far
                               (cyc-temporal-intersection-2 so-far next)))
                         terms))))
    (error () (throw-unevaluatable))))

(define-date-function cyc-temporal-intersection-2 (a b)
  ;; Two calendar dates either nest or do not meet.
  (let ((date-a (parse-date a)) (date-b (parse-date b)))
    (cond ((and (<= (date-seconds date-a) (date-seconds date-b))
                (<= (date-end-seconds date-b) (date-end-seconds date-a)))
           (date-term date-b))
          ((and (<= (date-seconds date-b) (date-seconds date-a))
                (<= (date-end-seconds date-a) (date-end-seconds date-b)))
           (date-term date-a))
          (t #$TheEmptyTimeInterval))))

(defun date-nth-named-interval (n interval type direction)
  "[Clyc] 2026-12-30 (evalall). The Nth interval of TYPE after the start of
the date INTERVAL (DIRECTION 1: the Nth to start later) or before its end
(-1: the Nth to end earlier), for a TYPE that is a calendar unit finer than
the date, a day of the week or a month of the year. From the server:
3 days after (#$YearFn 2000) is 4 January 2000 and 3 before it 28 December
2000; 7 Mondays after June 1999 is 19 July, 7 before it 17 May; 12 Marches
after 3 March 2001 is March 2013, 12 before it March 1989."
  (unless (and (integerp n) (plusp n)) (throw-unevaluatable))
  (let* ((date (parse-date (nart-expand interval)))
         (start (date-seconds date))
         (end (date-end-seconds date))
         (precision (position type (date-calendar-types)))
         (weekday (position type (date-day-of-week-constants)))
         (month (position type (date-month-constants))))
    (cond (precision
           (incf precision)
           (if (= direction 1)
               (let ((unit (date-from-seconds start precision)))
                 (incf (nth (1- precision) unit) n)
                 (date-term (date-normalize unit)))
               (let* ((unit (date-from-seconds (1- end) precision))
                      (back (if (< (date-end-seconds unit) end) (1- n) n)))
                 (decf (nth (1- precision) unit) back)
                 (date-term (date-normalize unit)))))
          (weekday
           (if (= direction 1)
               (let ((day (date-from-seconds start 3)))
                 ;; the first such day to start after START
                 (loop do (incf (third day)) (setf day (date-normalize day))
                       until (and (> (date-seconds day) start) (= weekday (date-day-of-week day))))
                 (incf (third day) (* 7 (1- n)))
                 (date-term (date-normalize day)))
               (let ((day (date-from-seconds (1- end) 3)))
                 (loop until (and (< (date-end-seconds day) end) (= weekday (date-day-of-week day)))
                       do (decf (third day)) (setf day (date-normalize day)))
                 (decf (third day) (* 7 (1- n)))
                 (date-term (date-normalize day)))))
          (month
           (if (= direction 1)
               (let ((year (first (date-from-seconds start 1))))
                 (unless (> (date-seconds (list year (1+ month))) start) (incf year))
                 (date-term (list (+ year (1- n)) (1+ month))))
               (let ((year (first (date-from-seconds (1- end) 1))))
                 (unless (< (date-end-seconds (list year (1+ month))) end) (decf year))
                 (date-term (list (- year (1- n)) (1+ month))))))
          (t (throw-unevaluatable)))))

(defun date-edge-named-subinterval (interval type last?)
  "[Clyc] 2026-12-30 (evalall). The first (or last) day of the week TYPE that lies within the date INTERVAL."
  (let* ((date (parse-date (nart-expand interval)))
         (start (date-seconds date))
         (end (date-end-seconds date))
         (weekday (position type (date-day-of-week-constants))))
    (unless (and weekday (< (length date) 3)) (throw-unevaluatable))
    (let ((day (date-from-seconds (if last? (1- end) start) 3)))
      (loop until (= weekday (date-day-of-week day))
            do (if last? (decf (third day)) (incf (third day)))
               (setf day (date-normalize day)))
      (unless (and (>= (date-seconds day) start) (<= (date-end-seconds day) end))
        (throw-unevaluatable))
      day)))

;;; Dates as strings. A template is made of the fields YYYY, MM, DD, HH, MM
;;; and SS with any punctuation between; MM is the month until an HH has been
;;; seen and the minute after it. Other letters (MMM, YY) are not supported,
;;; as on the server.

(defun date-template-fields (template)
  "TEMPLATE as a list of field indexes (0 for the year to 5 for the second) and
literal characters."
  (let ((fields nil) (hour-seen? nil) (i 0) (n (length template)))
    (flet ((token? (token)
             (and (<= (+ i (length token)) n)
                  (string= token template :start2 i :end2 (+ i (length token)))
                  (or (= (+ i (length token)) n)
                      (not (alpha-char-p (char template (+ i (length token)))))))))
      (loop while (< i n)
            do (cond ((token? "YYYY") (push 0 fields) (incf i 4))
                     ((token? "MM") (push (if hour-seen? 4 1) fields) (incf i 2))
                     ((token? "DD") (push 2 fields) (incf i 2))
                     ((token? "HH") (push 3 fields) (setf hour-seen? t) (incf i 2))
                     ((token? "SS") (push 5 fields) (incf i 2))
                     ((alpha-char-p (char template i)) (throw-unevaluatable))
                     (t (push (char template i) fields) (incf i)))))
    (nreverse fields)))

(define-date-function cyc-date-encode-string (template date)
  (let ((date (parse-date date)))
    (with-output-to-string (out)
      (dolist (field (date-template-fields (evaluation-string template)))
        (cond ((characterp field) (write-char field out))
              ((>= field (length date)) (throw-unevaluatable))
              (t (format out "~v,'0d" (if (zerop field) 4 2) (nth field date))))))))

(define-date-function cyc-date-decode-string (template string)
  (let ((values (make-list 6 :initial-element nil))
        (string (evaluation-string string))
        (i 0))
    (dolist (field (date-template-fields (evaluation-string template)))
      (if (characterp field)
          (progn (unless (and (< i (length string)) (char= field (char string i)))
                   (throw-unevaluatable))
                 (incf i))
          (let ((end (+ i (if (zerop field) 4 2))))
            (setf (nth field values) (parse-integer string :start i :end end))
            (setf i end))))
    (unless (= i (length string)) (throw-unevaluatable))
    (date-term (parse-date (date-term (date-leading-fields values))))))

(defun date-leading-fields (values)
  "The fields of VALUES up to the first missing one; none may follow it."
  (let ((count (or (position nil values) (length values))))
    (when (or (zerop count) (some #'identity (nthcdr count values)))
      (throw-unevaluatable))
    (subseq values 0 count)))

(defun date-month-named (name)
  (let ((position (position name (date-month-constants)
                            :key #'constant-name :test #'string-equal)))
    (if position (1+ position) (throw-unevaluatable))))

(define-date-function cyc-date-from-string (string)
  ;; "2001", "2001-03-05", "March 2001", "5 March 2001" and "March 5, 2001".
  (let* ((string (evaluation-string string))
         (words (loop with start = 0
                      for end = (position-if (lambda (c) (find c " ,")) string :start start)
                      for word = (subseq string start end)
                      unless (zerop (length word)) collect word
                      while end
                      do (setf start (1+ end)))))
    (flet ((number (word) (parse-integer word)))
      (date-term
       (parse-date
        (date-term
         (cond ((and (= 1 (length words)) (find #\- string))
                (destructuring-bind (year month day)
                    (loop with start = 0
                          for end = (position #\- string :start start)
                          collect (parse-integer string :start start :end end)
                          while end
                          do (setf start (1+ end)))
                  (list year month day)))
               ((= 1 (length words)) (list (number (first words))))
               ((= 2 (length words))
                (list (number (second words)) (date-month-named (first words))))
               ((and (= 3 (length words)) (digit-char-p (char (first words) 0)))
                (list (number (third words)) (date-month-named (second words)) (number (first words))))
               ((= 3 (length words))
                (list (number (third words)) (date-month-named (first words)) (number (second words))))
               (t (throw-unevaluatable)))))))))

;;; Microtheories with a time dimension, such as
;;;   (#$MtSpace #$PeopleDataMt (#$MtTimeDimFn (#$TimeIntervalInclusiveFn (#$YearFn 2003) #$Now)))
;;; [Clyc] NEW. About 14,000 assertions of the OpenCyc KB are in such
;;; microtheories. The rule below is the one the server can be seen to follow:
;;; a fact with a time is seen from every-microtheory contexts, and from a
;;; microtheory that has a time of its own lying inside the fact's; it is not
;;; seen from the plain microtheory, even when its time runs to #$Now. A fact
;;; with no time is seen from a time-qualified microtheory as from the plain one.

(defun hlmt-parts (mt)
  "Three values: the microtheory proper of MT, the time its time dimension
gives, or NIL, and the granularity of a #$MtTimeWithGranularityDimFn, or NIL."
  (if (and (consp mt) (eq (first mt) #$MtSpace) (listp (cdr (last mt))))
      (let ((monad nil) (time nil) (granularity nil))
        (dolist (part (rest mt))
          (cond ((and (consp part)
                      (member (first part) (list #$MtTimeDimFn #$MtTimeWithGranularityDimFn)))
                 (setf time (second part))
                 (setf granularity (third part)))
                ((null monad) (setf monad part))))
        (values (or monad mt) time
                (and (not (eq granularity #$Null-TimeParameter)) granularity)))
      ;; 2026-12-29: a time dimension standing alone, (#$MtTimeDimFn T), is
      ;; a microtheory too: what is asserted there is seen at that time from
      ;; any microtheory (steps test mtforms), as from #$BaseKB at that time.
      (if (and (consp mt) (proper-list-p mt)
               (member (first mt) (list #$MtTimeDimFn #$MtTimeWithGranularityDimFn))
               (<= 2 (length mt) 3))
          (values #$BaseKB (second mt)
                  (and (not (eq (third mt) #$Null-TimeParameter)) (third mt)))
          (values mt nil nil))))

(defun time-term-seconds (term)
  "Two values, the first and the last second of the time TERM stands for, or
NIL when it is not a date, an interval of dates or #$Now."
  (let ((term (nart-expand term)))
    (cond ((eq term #$Now)
           (multiple-value-bind (second minute hour day month year) (decode-universal-time (get-universal-time) 0)
             (let ((now (date-seconds (list year month day hour minute second))))
               (values now now))))
          ((and (consp term) (eq (first term) #$TimeIntervalInclusiveFn) (= 3 (length term)))
           (let ((start (time-term-seconds (second term))))
             (multiple-value-bind (end-start end-end) (time-term-seconds (third term))
               (declare (ignore end-start))
               (and start end-end (values start end-end)))))
          (t
           (let ((date (catch :unevaluatable (parse-date term))))
             (if (consp date)
                 (values (date-seconds date) (1- (date-end-seconds date)))
                 ;; 2026-12-29: a decade, century or quarter, or an interval
                 ;; open at one end, by the reckoning the time relations use.
                 ;; A forward rule at (#$DecadeFn 200) and a fact in March
                 ;; 2000 drew no conclusion (network toy2).
                 (multiple-value-bind (start end)
                     (ignore-errors (time-interval-bounds term))
                   (and (realp start) (realp end)
                        (values start (1- end))))))))))

(defun time-term-within? (inner outer)
  "Whether the time INNER lies wholly inside the time OUTER."
  (multiple-value-bind (inner-start inner-end) (mt-time-bounds inner)
    (multiple-value-bind (outer-start outer-end) (mt-time-bounds outer)
      (and inner-start inner-end outer-start outer-end
           (>= inner-start outer-start)
           (<= inner-end outer-end)))))

(defun mt-time-same? (time1 time2)
  "Whether the two time terms are the same term or stand for the same stretch
of time ((#$YearFn 2000) and an interval from 2000 to 2000)."
  (or (equal time1 time2)
      (multiple-value-bind (start1 end1) (mt-time-bounds time1)
        (multiple-value-bind (start2 end2) (mt-time-bounds time2)
          (and start1 end1 start2 end2 (= start1 start2) (= end1 end2))))))

(defun relevant-time-qualified-mt? (query-mt assertion-mt)
  "Whether what is asserted in ASSERTION-MT is seen from QUERY-MT, when at
least one of the two has dimensions."
  (multiple-value-bind (query-monad query-time query-granularity) (hlmt-parts query-mt)
    (multiple-value-bind (assertion-monad assertion-time assertion-granularity)
        (hlmt-parts assertion-mt)
      ;; 2026-12-29 (steps test timevis): what is asserted at
      ;; #$Always-TimeInterval, with a granularity or without, is seen as
      ;; what is asserted in the plain microtheory is.
      (when (eq assertion-time #$Always-TimeInterval)
        (setf assertion-time nil))
      (and (or (equal query-monad assertion-monad)
               (and (fort-p query-monad) (fort-p assertion-monad)
                    (relevant-monad-mt-is-genl-mt query-monad assertion-monad)))
           (or (null assertion-time)
               (and query-time
(cond
                      ;; 2026-12-29, from steps tests fwdtime2 and mtforms.
                      ;; A fact with no granularity holds of its whole time
                      ;; only: it is seen from the same stretch of time
                      ;; asked with no granularity. One given with
                      ;; #$TimePoint holds at every time inside its own,
                      ;; however that is asked. One given with another
                      ;; granularity (#$CalendarDay) is seen from the times
                      ;; inside when they are asked with the same
                      ;; granularity or with none.
                      ((null assertion-granularity)
                       (and (null query-granularity)
                            (mt-time-same? query-time assertion-time)))
                      ((eq assertion-granularity #$TimePoint)
                       (time-term-within? query-time assertion-time))
                      (t
                       ;; and only from a time at least as long as the
                       ;; granularity: a fact of the year 2000 given with
                       ;; #$CalendarYear is not seen from May 2000, one with
                       ;; #$CalendarMonth is, and not from a day in it
                       ;; (steps test mtforms2).
                       (and (or (null query-granularity)
                                (equal query-granularity assertion-granularity))
                            (time-term-within? query-time assertion-time)
                            (mt-time-as-long-as? query-time assertion-granularity))))))))))

;;; [Clyc] Calendar intervals by type. NEW, fitted to the server's answers
;;; (answers-test.sh evaluate4): the first or last month, day and so on of a
;;; date, and the year, month, day, decade or century N after or before the
;;; one a date lies in.

(defun date-calendar-types ()
  "The calendar type for each precision, coarsest first."
  (list #$CalendarYear #$CalendarMonth #$CalendarDay #$CalendarHour
        #$CalendarMinute #$CalendarSecond))

(defun date-edge-subinterval (interval type last?)
  "The first (or last) subinterval of TYPE in the date INTERVAL, as a date.
TYPE must be finer than the date."
  (let* ((date (parse-date interval))
         (precision (position type (date-calendar-types))))
    (unless precision
      ;; a day of the week: the first or last one in the interval
      (return-from date-edge-subinterval (date-edge-named-subinterval interval type last?)))
    (incf precision)
    (unless (> precision (length date)) (throw-unevaluatable))
    (if last?
        (date-from-seconds (1- (date-end-seconds date)) precision)
        (date-from-seconds (date-seconds date) precision))))

(define-date-function cyc-interval-started-by-first-subinterval-of-type (interval type)
  (list #$IntervalStartedByFn (date-term (date-edge-subinterval interval type nil))))
;; [Clyc] 2026-12-30 (evalall 115 and 118): where there is no such
;; subinterval to name (a month of the year in a day), the EL function gives
;; the same arguments under the function without EL, as on the server.
(defun date-edge-subinterval-or-nil (interval type last?)
  (let ((found nil))
    (catch :unevaluatable
      (setf found (date-edge-subinterval interval type last?)))
    (and (not (eq found t)) found)))

(defun date-term-is-date? (interval)
  (let ((ok nil))
    (catch :unevaluatable
      (ignore-errors (parse-date interval) (setf ok t)))
    ok))

(define-date-function cyc-el-interval-started-by-first-subinterval-of-type (interval type)
  (let ((edge (date-edge-subinterval-or-nil interval type nil)))
    (cond (edge (list #$IntervalStartedByFn (date-term edge)))
          ((and (date-term-is-date? interval) (fort-p type))
           (list #$IntervalStartedByFirstSubintervalOfTypeFn interval type))
          (t (throw-unevaluatable)))))
(define-date-function cyc-interval-ended-by-last-subinterval-of-type (interval type)
  (list #$IntervalEndedByFn (date-term (date-edge-subinterval interval type t))))
(define-date-function cyc-el-interval-ended-by-last-subinterval-of-type (interval type)
  (let ((edge (date-edge-subinterval-or-nil interval type t)))
    (cond (edge (list #$IntervalEndedByFn (date-term edge)))
          ((and (date-term-is-date? interval) (fort-p type))
           (list #$IntervalEndedByLastSubintervalOfTypeFn interval type))
          (t (throw-unevaluatable)))))

(defun date-nth-interval-of-type (n interval type direction)
  "The interval of TYPE that lies N such intervals after (DIRECTION 1) or
before (-1) the one INTERVAL is or lies in."
  (let ((interval (nart-expand interval))
        (precision (position type (date-calendar-types))))
    (unless (and (integerp n) (>= n 0)) (throw-unevaluatable))
    ;; [Clyc] 2026-12-30: a unit finer than the date, a day of the week or
    ;; a month of the year
    (when (or (position type (date-day-of-week-constants))
              (position type (date-month-constants))
              (and precision (plusp n)
                   (ignore-errors (< (length (parse-date interval)) (1+ precision)))))
      (return-from date-nth-interval-of-type
        (date-nth-named-interval n interval type direction)))
    (flet ((year-of (term)
             (first (parse-date term))))
      (cond (precision
             (let ((date (parse-date interval)))
               (incf precision)
               (unless (>= (length date) precision) (throw-unevaluatable))
               (let ((date (subseq date 0 precision)))
                 (incf (nth (1- precision) date) (* direction n))
                 (date-term (date-normalize date)))))
            ((eq type #$CalendarDecade)
             (list #$DecadeFn
                   (+ (* direction n)
                      (if (and (consp interval) (eq (first interval) #$DecadeFn)
                               (integerp (second interval)))
                          (second interval)
                          (floor (year-of interval) 10)))))
            ((eq type #$CalendarCentury)
             (list #$CenturyFn
                   (+ (* direction n)
                      (if (and (consp interval) (eq (first interval) #$CenturyFn)
                               (integerp (second interval)))
                          (second interval)
                          (1+ (floor (1- (year-of interval)) 100))))))
            (t (throw-unevaluatable))))))

(define-date-function cyc-nth-metrically-succeeding-time-interval-of-type (n interval type)
  (date-nth-interval-of-type n interval type 1))
(define-date-function cyc-el-nth-metrically-succeeding-time-interval-of-type (n interval type)
  (date-nth-interval-of-type n interval type 1))
(define-date-function cyc-nth-metrically-preceding-time-interval-of-type (n interval type)
  (date-nth-interval-of-type n interval type -1))
(define-date-function cyc-el-nth-metrically-preceding-time-interval-of-type (n interval type)
  (date-nth-interval-of-type n interval type -1))

;;; [Clyc] Time intervals as pairs of seconds, for the predicates that compare
;;; two intervals (the module is in removal-modules-clyc-core.lisp). NEW.

(defparameter *time-interval-infinity* (expt 10 30))

(defun time-interval-bounds (term)
  "The first second of the interval TERM and the first second after it, or
NIL when TERM is not an interval whose place on the calendar is known: a
date, a decade, century or quarter, an interval made from two of these, one
open at an end, or #$Always-TimeInterval."
  (let ((term (nart-expand term)))
    (flet ((year-span (first-year last-year)
             (values (date-seconds (list first-year)) (date-end-seconds (list last-year)))))
      (cond ((eq term #$Always-TimeInterval)
             (values (- *time-interval-infinity*) *time-interval-infinity*))
            ((not (and (consp term) (proper-list-p term)))
             nil)
            ((and (eq (first term) #$DecadeFn) (= 2 (length term)) (integerp (second term)))
             (year-span (* 10 (second term)) (+ 9 (* 10 (second term)))))
            ((and (eq (first term) #$CenturyFn) (= 2 (length term)) (integerp (second term)))
             (year-span (1+ (* 100 (1- (second term)))) (* 100 (second term))))
            ((and (eq (first term) #$QuarterFn) (= 3 (length term))
                  (member (second term) '(1 2 3 4)))
             (let ((year (catch :unevaluatable (parse-date (third term)))))
               (when (and (consp year) (= 1 (length year)))
                 (values (date-seconds (list (first year) (- (* 3 (second term)) 2)))
                         (date-end-seconds (list (first year) (* 3 (second term))))))))
            ((and (eq (first term) #$TimeIntervalInclusiveFn) (= 3 (length term)))
             (multiple-value-bind (start-1 end-1) (time-interval-bounds (second term))
               (declare (ignore end-1))
               (multiple-value-bind (start-2 end-2) (time-interval-bounds (third term))
                 (declare (ignore start-2))
                 (when (and start-1 end-2 (< start-1 end-2))
                   (values start-1 end-2)))))
            ((and (eq (first term) #$TimeIntervalBetweenFn) (= 3 (length term)))
             (multiple-value-bind (start-1 end-1) (time-interval-bounds (second term))
               (declare (ignore start-1))
               (multiple-value-bind (start-2 end-2) (time-interval-bounds (third term))
                 (declare (ignore end-2))
                 (when (and end-1 start-2 (< end-1 start-2))
                   (values end-1 start-2)))))
            ((and (eq (first term) #$IntervalStartedByFn) (= 2 (length term)))
             (let ((start (time-interval-bounds (second term))))
               (when start (values start *time-interval-infinity*))))
            ((and (eq (first term) #$IntervalEndedByFn) (= 2 (length term)))
             (multiple-value-bind (start end) (time-interval-bounds (second term))
               (declare (ignore start))
               (when end (values (- *time-interval-infinity*) end))))
            (t
             (let ((date (catch :unevaluatable (parse-date term))))
               (when (consp date)
                 (values (date-seconds date) (date-end-seconds date)))))))))

;;; [Clyc] NEW 2026-12-29. The least length of the calendar unit a granularity
;;; names, in seconds, for the test above.
(defun mt-granularity-seconds (granularity)
  (let ((day 86400))
    (cdr (assoc granularity
                (list (cons #$CalendarSecond 1) (cons #$CalendarMinute 60)
                      (cons #$CalendarHour 3600) (cons #$CalendarDay day)
                      (cons #$CalendarWeek (* 7 day)) (cons #$CalendarMonth (* 28 day))
                      (cons #$CalendarQuarter (* 90 day)) (cons #$CalendarYear (* 365 day))
                      (cons #$CalendarDecade (* 3652 day)) (cons #$CalendarCentury (* 36524 day)))))))

(defun mt-time-as-long-as? (time granularity)
  "Whether the time TIME is at least as long as the calendar unit GRANULARITY
names; true when either is not known."
  (let ((least (mt-granularity-seconds granularity)))
    (multiple-value-bind (start end) (mt-time-bounds time)
      (or (null least) (null start) (null end)
          (>= (- end start) least)))))

;;; [Clyc] NEW 2026-12-29. The stretch of time a term stands for in the time
;;; dimension of a microtheory, as the server reckons it there (steps test
;;; timevis: which facts a time sees, and the time terms it writes for the
;;; conclusions of forward rules). Two things differ from TIME-INTERVAL-BOUNDS:
;;; (#$IntervalEndedByFn T) ends where T starts and (#$IntervalStartedByFn T)
;;; starts where T ends (the server rewrites them as
;;; (#$IntervalEndedByFn-Inclusive <the year before>) and
;;; (#$IntervalStartedByFn-Inclusive <the year after>)), and the -Inclusive
;;; forms take T in.
(defun mt-time-bounds (term)
  "The first second of the time TERM and the first second after it, or NIL."
  (let ((term (nart-expand term)))
    (flet ((unary? (function)
             (and (consp term) (proper-list-p term) (= 2 (length term))
                  (eq (first term) function))))
      (cond ((unary? #$IntervalEndedByFn)
             (let ((start (mt-time-bounds (second term))))
               (and start (values (- *time-interval-infinity*) start))))
            ((unary? #$IntervalStartedByFn)
             (multiple-value-bind (start end) (mt-time-bounds (second term))
               (declare (ignore start))
               (and end (values end *time-interval-infinity*))))
            ((unary? #$IntervalEndedByFn-Inclusive)
             (multiple-value-bind (start end) (mt-time-bounds (second term))
               (declare (ignore start))
               (and end (values (- *time-interval-infinity*) end))))
            ((unary? #$IntervalStartedByFn-Inclusive)
             (let ((start (mt-time-bounds (second term))))
               (and start (values start *time-interval-infinity*))))
            ((and (consp term) (proper-list-p term) (= 3 (length term))
                  (eq (first term) #$TimeIntervalInclusiveFn))
             (let ((start (mt-time-bounds (second term))))
               (multiple-value-bind (end-start end) (mt-time-bounds (third term))
                 (declare (ignore end-start))
                 (and start end (< start end) (values start end)))))
            (t
             (multiple-value-bind (start last) (time-term-seconds term)
               (and start last (values start (1+ last)))))))))

(defun mt-time-neighbour (term direction)
  "The year or month after (DIRECTION 1) or before (-1) the year or month TERM."
  (let ((date (catch :unevaluatable (parse-date (nart-expand term)))))
    (when (consp date)
      (case (length date)
        (1 (date-term (list (+ (first date) direction))))
        (2 (date-term (date-normalize (list (first date) (+ (second date) direction)))))
        (t nil)))))

(defun mt-time-normal-term (time)
  "TIME as the server writes it when it has worked a shared time out: a decade
or a century as an interval of years, an interval open at one end in its
-Inclusive form; any other term as it is."
  (let ((term (nart-expand time)))
    (flet ((years (first-year last-year)
             (list #$TimeIntervalInclusiveFn (list #$YearFn first-year) (list #$YearFn last-year)))
           (unary? (function)
             (and (consp term) (proper-list-p term) (= 2 (length term))
                  (eq (first term) function))))
      (cond ((and (unary? #$DecadeFn) (integerp (second term)))
             (years (* 10 (second term)) (+ 9 (* 10 (second term)))))
            ((and (unary? #$CenturyFn) (integerp (second term)))
             (years (1+ (* 100 (1- (second term)))) (* 100 (second term))))
            ((unary? #$IntervalEndedByFn)
             (let ((before (mt-time-neighbour (second term) -1)))
               (if before (list #$IntervalEndedByFn-Inclusive before) time)))
            ((unary? #$IntervalStartedByFn)
             (let ((after (mt-time-neighbour (second term) 1)))
               (if after (list #$IntervalStartedByFn-Inclusive after) time)))
            (t time)))))

;;; [Clyc] NEW 2026-12-27. #$CurrentIteratedCyclicIntervalFn and
;;; #$NextIteratedCyclicIntervalFn, whose functions the KB names
;;; (CYC-CURRENT-ITERATED-CYCLIC-INTERVAL, CYC-NEXT-ITERATED-CYCLIC-INTERVAL)
;;; and the server has. Written from its answers for all 445 instances of
;;; #$CyclicalIntervalTypeOnCalendarScale, asked on Sunday 27 December 2026
;;; at 19:37 (417 answered):
;;; - the current one exists for #$CalendarSecond (not an instance of that
;;;   collection, but answered), #$CalendarMinute, #$CalendarHour,
;;;   #$CalendarDay, #$CalendarMonth and #$CalendarYear only (nothing for
;;;   #$Sunday or #$December on that day, nor for #$CalendarWeek);
;;; - the next one of those five is the one after the current;
;;; - the next weekday is the first such day after today, a week on when
;;;   today is one; the next #$CalendarWeek is given as the day of the next
;;;   Sunday;
;;; - the next month of a name is this year's when it is still to come,
;;;   else next year's (#$December in December: next year's);
;;; - the next #$TimeOfDay-8PM is the first such hour after the current
;;;   hour; #$TimeOfDay-AM is hour 0 and #$TimeOfDay-PM hour 12;
;;; - the next (#$DayOfYearFn M D) is the first such day after today, and
;;;   29 February in a year without one comes out as 1 March.
(defvar *clyc-cyclic-interval-now* nil
  "The date (YEAR MONTH DAY HOUR MINUTE SECOND) taken for now by the two
functions below; NIL for the clock.")

(defun clyc-cyclic-interval-now ()
  (or *clyc-cyclic-interval-now*
      (multiple-value-bind (second minute hour day month year) (get-decoded-time)
        (list year month day hour minute second))))

(defun clyc-calendar-unit-precision (type)
  (let ((place (position type (list #$CalendarYear #$CalendarMonth #$CalendarDay
                                    #$CalendarHour #$CalendarMinute #$CalendarSecond))))
    (and place (1+ place))))

(defun clyc-time-of-day-hour (type)
  "The hour, 0 to 23, at which TYPE (#$TimeOfDay-8PM and the like) starts."
  (when (constant-p type)
    (let ((name (constant-name type)))
      (when (and (> (length name) 10) (string= "TimeOfDay-" name :end2 10))
        (let ((rest (subseq name 10)))
          (cond ((string= rest "NoonHour") 12)
                ((string= rest "MidnightHour") 0)
                ((string= rest "AM") 0)
                ((string= rest "PM") 12)
                (t
                 (let* ((digits (position-if-not #'digit-char-p rest))
                        (number (and digits (plusp digits)
                                     (parse-integer rest :end digits)))
                        (half (and digits (subseq rest digits))))
                   (cond ((not (and number (<= 1 number 12))) nil)
                         ((string= half "AM") (mod number 12))
                         ((string= half "PM") (+ 12 (mod number 12)))
                         (t nil))))))))))

(define-evaluation-function cyc-current-iterated-cyclic-interval (type)
  (let ((precision (clyc-calendar-unit-precision type)))
    (unless precision (throw-unevaluatable))
    (date-term (subseq (clyc-cyclic-interval-now) 0 precision))))

(define-evaluation-function cyc-next-iterated-cyclic-interval (type)
  (let* ((now (clyc-cyclic-interval-now))
         (today (subseq now 0 3))
         (precision (clyc-calendar-unit-precision type))
         (formula (cond ((nart-p type) (nart-el-formula type))
                        ((consp type) type)))
         (hour (clyc-time-of-day-hour type)))
    (flet ((days-on (n)
             (date-from-seconds (+ (date-seconds today) (* 86400 n)) 3)))
      (date-term
       (cond ((eql precision 1) (list (1+ (first now))))
             ((eql precision 2)
              (if (= (second now) 12)
                  (list (1+ (first now)) 1)
                  (list (first now) (1+ (second now)))))
             (precision
              (date-from-seconds (+ (date-seconds (subseq now 0 precision))
                                    (ecase precision (3 86400) (4 3600) (5 60) (6 1)))
                                 precision))
             ((or (eq type #$CalendarWeek)
                  (member type (date-day-of-week-constants)))
              (let* ((wanted (if (eq type #$CalendarWeek)
                                 6
                                 (position type (date-day-of-week-constants))))
                     (ahead (mod (- wanted (date-day-of-week today)) 7)))
                (days-on (if (zerop ahead) 7 ahead))))
             ((member type (date-month-constants))
              (let ((month (1+ (position type (date-month-constants)))))
                (list (if (> month (second now)) (first now) (1+ (first now))) month)))
             (hour
              (append (if (> hour (fourth now)) today (days-on 1)) (list hour)))
             ((and formula
                   (proper-list-p formula)
                   (= 3 (length formula))
                   (eq (first formula) #$DayOfYearFn)
                   (member (second formula) (date-month-constants))
                   (integerp (third formula))
                   (<= 1 (third formula) 31))
              (let ((month (1+ (position (second formula) (date-month-constants))))
                    (day (third formula)))
                (date-normalize
                 (list (if (or (> month (second now))
                               (and (= month (second now)) (> day (third now))))
                           (first now)
                           (1+ (first now)))
                       month day))))
             (t (throw-unevaluatable)))))))

# cyclic: #$CurrentIteratedCyclicIntervalFn and #$NextIteratedCyclicIntervalFn.
# The answers depend on the day and hour the test is run, so only what does
# not is printed: the shape of each answer (numbers as :N, and the month as
# :M where it is not given by the type), and for the calendar units whether
# the next one starts where the current one ends.
T='/home/blake/Backup/Cyc/clyc/tools/tests/'
name='cyclic'
UNITS=['#$CalendarMinute','#$CalendarHour','#$CalendarDay','#$CalendarMonth','#$CalendarYear']
DAYS=['#$Monday','#$Tuesday','#$Wednesday','#$Thursday','#$Friday','#$Saturday','#$Sunday','#$CalendarWeek']
MONTHS=['#$January','#$February','#$March','#$June','#$September','#$December']
HOURS=['#$TimeOfDay-2AM','#$TimeOfDay-11AM','#$TimeOfDay-1PM','#$TimeOfDay-11PM','#$TimeOfDay-NoonHour','#$TimeOfDay-MidnightHour','#$TimeOfDay-AM','#$TimeOfDay-PM']
DOY=['(#$DayOfYearFn #$January 1)','(#$DayOfYearFn #$July 14)','(#$DayOfYearFn #$December 31)','(#$DayOfYearFn #$March 15)']
OTHER=['#$Dog','#$CalendarSeason','#$Now','5','"Monday"','#$CalendarDecade','#$CalendarCentury','#$CalendarSecond','#$CalendarQuarter']
body=[]
def Q(fn,ty): return "(ev (quote (#$evaluate ?X (%s %s))))"%(fn,ty)
for i,ty in enumerate(UNITS):
    body.append('(pr (list :u%d (shape %s t) (shape %s t) (follows %s %s)))'%(i,Q('#$CurrentIteratedCyclicIntervalFn',ty),Q('#$NextIteratedCyclicIntervalFn',ty),Q('#$CurrentIteratedCyclicIntervalFn',ty),Q('#$NextIteratedCyclicIntervalFn',ty)))
for i,ty in enumerate(DAYS+HOURS+DOY):
    body.append('(pr (list :d%02d (shape %s t) (shape %s t)))'%(i,Q('#$CurrentIteratedCyclicIntervalFn',ty),Q('#$NextIteratedCyclicIntervalFn',ty)))
for i,ty in enumerate(MONTHS):
    body.append('(pr (list :m%d (shape %s nil) (shape %s nil)))'%(i,Q('#$CurrentIteratedCyclicIntervalFn',ty),Q('#$NextIteratedCyclicIntervalFn',ty)))
for i,ty in enumerate(OTHER):
    body.append('(pr (list :o%d (shape %s t) (shape %s t)))'%(i,Q('#$CurrentIteratedCyclicIntervalFn',ty),Q('#$NextIteratedCyclicIntervalFn',ty)))
open(T+name+'-steps.txt','w').write('\n'.join(body)+'\n')
MON="(list #$January #$February #$March #$April #$May #$June #$July #$August #$September #$October #$November #$December)"
hdr=['(in-package :clyc)',';; The same steps as %s-server.subl, both made from %s-steps.txt. Compare the (:TAG ...) lines.'%(name,name),
'(setf *inference-debug?* nil *print-circle* nil *print-pretty* nil)',
"(defmacro pr (form) `(handler-case (print ,form) (error (e) (print (list :error ',(second form) (remove #\\Newline (princ-to-string e)))))))",
"(defun ev (s) (handler-case (new-cyc-query s #$EverythingPSC (quote (:max-time 10 :return (:template ?X)))) (error () :error)))",
"(defun shape (x month?) (cond ((numberp x) :n) ((and month? (member x %s)) :m) ((consp x) (cons (shape (car x) month?) (shape (cdr x) month?))) (t x)))"%MON,
"(defun follows (c n) (handler-case (let ((r (new-cyc-query (list #$contiguousAfter (first n) (first c)) #$EverythingPSC (quote (:max-time 10))))) (if r t nil)) (error () :error)))"]
open(T+name+'-clyc.lisp','w').write('\n'.join(hdr+body)+'\n')
sub=["(define ev (s) (clet ((msg nil) (v nil)) (catch-error-message (msg) (csetq v (new-cyc-query s #$EverythingPSC (quote (:max-time 10 :return (:template ?X)))))) (ret (fif msg :error v))))",
"(define shape (x month?) (pcond ((numberp x) (ret :n)) ((cand month? (member x %s)) (ret :m)) ((consp x) (ret (cons (shape (car x) month?) (shape (cdr x) month?)))) (t (ret x))))"%MON,
"(define follows (c n) (clet ((msg nil) (v nil)) (catch-error-message (msg) (csetq v (new-cyc-query (list #$contiguousAfter (first n) (first c)) #$EverythingPSC (quote (:max-time 10))))) (ret (fif msg :error (fif v t nil)))))"]
def srv(l): return l.replace('(pr ','(print ',1) if l.startswith('(pr ') else l
open(T+name+'-server.subl','w').write('\n'.join(sub+[srv(l) for l in body])+'\n(halt-cyc-image)\n')
print(name,len(body))

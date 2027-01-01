(in-package :clyc)
;;; paraphrase-clyc.lisp: GENERATE-SENTENCE on 29 terms and sentences, each
;;; with the English it gave when this file was written. Prints a line for
;;; each that differs and a count. Run with tools/run-forms.sh.
(let ((cases (mapcar #'cons
                     (list #$PlanetMars #$Dog #$UnixOS '(#$TerritoryFn #$France) '(#$isa #$PlanetMars #$Planet) '(#$genls #$Dog #$Animal) '(#$bordersOn #$France #$Germany) '(#$DayFn 3 (#$MonthFn #$March (#$YearFn 2001))) '(#$and (#$isa ?X #$Dog) (#$likesAsFriend ?X #$PlanetMars)) '(#$implies (#$isa ?X #$Dog) (#$isa ?X #$Animal)) '(#$not (#$isa #$PlanetMars #$Dog)) '(#$comment #$Dog "A dog.") '(#$relationExpansion #$isa #$genls) '(#$SecondFn 5 (#$MinuteFn 3 (#$HourFn 2 (#$DayFn 3 (#$MonthFn #$March (#$YearFn 2001)))))) 42 "str" '(#$Meter 3) '(#$thereExists ?X (#$isa ?X #$Dog)) #$isa #$BaseKB '(#$capitalCity #$France #$CityOfParisFrance) '(#$objectFoundInLocation #$Dog #$France) '(#$PlusFn 1 2 3) '(#$thereExistAtLeast 2 ?X (#$isa ?X #$Dog)) '(#$arity #$isa 2) '(#$TheSet 1 2) '(#$minimizeExtent #$spouse) '(#$forAll ?X (#$isa ?X #$Thing)) (find-nart-by-id 100))
                     '("Mars."
                       "Dog."
                       "UNIX operating system."
                       "The territory of France."
                       "Mars is a planet."
                       "Every dog is an animal."
                       "France borders on Germany."
                       "March 3, 2001."
                       "X is a dog and X likes as friend Mars."
                       "If X is a dog, then X is an animal."
                       "It is not the case that Mars is a dog."
                       "Dog has this comment: A dog."
                       "One CycL expansion for assertions which have is a in the operator position is type."
                       "02:03:05, March 3, 2001."
                       "42."
                       "Str."
                       "3 m."
                       "There is some X such that X is a dog."
                       "Is a."
                       "Cyc's knowledge of general truths."
                       "France capital city Paris, France."
                       "Dog object found in location France."
                       "The sum of 1, 2, and 3."
                       "There are at least 2 X such that X is a dog."
                       "Is a takes 2 arguments."
                       "The set of 1 and 2."
                       "What is not known to be true of `spouse' is taken to be false."
                       "For every X, X is a thing."
                       "Group of person.")))
      (same 0))
  (dolist (case cases)
    (let ((got (handler-case (generate-sentence (car case))
                 (error (e) (format nil "ERROR ~a" (remove #\Newline (princ-to-string e)))))))
      (if (equal got (cdr case))
          (incf same)
          (format t "~&DIFF ~s~%  was ~s~%  now ~s~%" (car case) (cdr case) got))))
  (format t "~&SAME ~d of ~d~%" same (length cases)))

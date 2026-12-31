;;;; site.lisp: the computer site of the manual's tutorial (lessons 3 to 6),
;;;; as a file. Start Clyc with it:
;;;;
;;;;   tools/clyc.sh --no-journal docs/manual/examples/site.lisp
;;;;
;;;; It can be loaded again after a change: what is there already stays.

(in-package :clyc)

;;; Helpers

(defun ensure-constant (name)
  "The constant NAME, made now if there is none."
  (or (find-constant name) (cyc-create-new-ephemeral name)))

(defun must-assert (sentence mt &rest properties)
  "Assert SENTENCE in MT, or stop and say why not."
  (or (cyc-assert sentence mt properties)
      (error "Refused: ~s~%~a" sentence
             (explanation-of-why-not-wff-assert sentence mt))))

;;; Names. They are made first, by name, so that they exist when the reader
;;; meets #$SiteMt and the rest further down.

(mapc #'ensure-constant
      '("SiteMt" "SiteService" "SiteTechnician" "TechnicianOnLeave"
        "CriticalServer"
        "runsOnHost" "needsService" "dependsOnService" "looksAfter"
        "monthlyCost" "onCallFor" "hitByOutageOf"
        "AlderServer" "BirchServer" "CedarServer"
        "WebShop" "OrderDatabase" "PaymentService" "LoginService"
        "MailService" "TechAnna" "TechBruno"))

;;; Vocabulary

(defun define-vocabulary (&rest sentences)
  (dolist (s sentences) (must-assert s #$UniversalVocabularyMt)))

(defun define-site-predicate (pred type1 type2 comment)
  (define-vocabulary (list #$isa pred #$BinaryPredicate)
                     (list #$arg1Isa pred type1)
                     (list #$arg2Isa pred type2)
                     (list #$comment pred comment)))

(define-vocabulary
  '(#$isa #$SiteMt #$Microtheory)
  '(#$genlMt #$SiteMt #$BaseKB)
  '(#$isa #$SiteService #$Collection)
  '(#$genls #$SiteService #$Individual)
  '(#$disjointWith #$SiteService #$SpatialThing)
  '(#$isa #$SiteTechnician #$Collection)
  '(#$genls #$SiteTechnician #$Person)
  '(#$isa #$TechnicianOnLeave #$Collection)
  '(#$genls #$TechnicianOnLeave #$SiteTechnician)
  '(#$isa #$CriticalServer #$Collection)
  '(#$genls #$CriticalServer #$ComputerServer))

(define-site-predicate #$runsOnHost #$SiteService #$ComputerServer
  "(#$runsOnHost SERVICE SERVER): SERVICE runs on the machine SERVER.")
(define-site-predicate #$needsService #$SiteService #$SiteService
  "(#$needsService SERVICE OTHER): SERVICE fails when OTHER fails.")
(define-site-predicate #$dependsOnService #$SiteService #$SiteService
  "(#$dependsOnService S OTHER): S fails, at once or in the end, when OTHER fails.")
(define-site-predicate #$looksAfter #$SiteTechnician #$ComputerServer
  "(#$looksAfter PERSON SERVER): PERSON repairs SERVER when it breaks.")
(define-site-predicate #$monthlyCost #$ComputerServer #$NonNegativeInteger
  "(#$monthlyCost SERVER EUROS): what SERVER costs, in euros a month.")
(define-site-predicate #$onCallFor #$SiteTechnician #$SiteService
  "(#$onCallFor PERSON SERVICE): call PERSON when SERVICE fails.")
(define-site-predicate #$hitByOutageOf #$SiteService #$ComputerServer
  "(#$hitByOutageOf SERVICE SERVER): SERVICE fails when SERVER is down.")

(define-vocabulary
  '(#$isa #$dependsOnService #$TransitiveBinaryPredicate)
  '(#$genlPreds #$needsService #$dependsOnService))

;;; Rules

(dolist (rule '((#$implies (#$and (#$runsOnHost ?SERVICE ?SERVER)
                                  (#$looksAfter ?PERSON ?SERVER))
                           (#$onCallFor ?PERSON ?SERVICE))
                (#$exceptWhen (#$isa ?PERSON #$TechnicianOnLeave)
                  (#$implies (#$and (#$runsOnHost ?SERVICE ?SERVER)
                                    (#$looksAfter ?PERSON ?SERVER))
                             (#$onCallFor ?PERSON ?SERVICE)))
                (#$implies (#$runsOnHost ?S ?H) (#$hitByOutageOf ?S ?H))
                (#$implies (#$and (#$dependsOnService ?S ?OTHER)
                                  (#$runsOnHost ?OTHER ?H))
                           (#$hitByOutageOf ?S ?H))))
  (must-assert rule #$SiteMt))

(must-assert '(#$implies (#$and (#$needsService #$WebShop ?S)
                                (#$runsOnHost ?S ?H))
                         (#$isa ?H #$CriticalServer))
             #$SiteMt :direction :forward)

;;; Facts

(dolist (fact '((#$isa #$AlderServer #$WebServer-Network)
                (#$isa #$BirchServer #$DatabaseServer-Network)
                (#$isa #$CedarServer #$ComputerServer)
                (#$isa #$WebShop #$SiteService)
                (#$isa #$OrderDatabase #$SiteService)
                (#$isa #$PaymentService #$SiteService)
                (#$isa #$LoginService #$SiteService)
                (#$isa #$MailService #$SiteService)
                (#$isa #$TechAnna #$SiteTechnician)
                (#$isa #$TechBruno #$SiteTechnician)
                (#$runsOnHost #$WebShop #$AlderServer)
                (#$runsOnHost #$LoginService #$AlderServer)
                (#$runsOnHost #$OrderDatabase #$BirchServer)
                (#$runsOnHost #$PaymentService #$CedarServer)
                (#$runsOnHost #$MailService #$CedarServer)
                (#$needsService #$WebShop #$LoginService)
                (#$needsService #$WebShop #$PaymentService)
                (#$needsService #$PaymentService #$OrderDatabase)
                (#$needsService #$LoginService #$OrderDatabase)
                (#$completeExtentAsserted #$needsService)
                (#$looksAfter #$TechAnna #$AlderServer)
                (#$looksAfter #$TechAnna #$BirchServer)
                (#$looksAfter #$TechBruno #$CedarServer)
                (#$monthlyCost #$AlderServer 40)
                (#$monthlyCost #$BirchServer 80)
                (#$monthlyCost #$CedarServer 60)))
  (must-assert fact #$SiteMt))

;;; Asking

(defun site-ask (template sentence &optional (depth 0))
  "The answers to SENTENCE in SiteMt, each in the shape of TEMPLATE."
  (values (new-cyc-query
           sentence #$SiteMt
           (list :return (list :template template)
                 :max-transformation-depth depth
                 :removal-backtracking-productivity-limit 1000))))

(format t "~&;;; site loaded: ~d services, ~d servers~%"
        (length (site-ask '?S '(#$isa ?S #$SiteService)))
        (length (site-ask '?H '(#$isa ?H #$ComputerServer))))

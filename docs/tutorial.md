# Clyc tutorial: a first session

This is one worked example from start to finish. You start Clyc, look at
what the OpenCyc knowledge base holds about the planets, then build a small
family of your own: terms, facts, a backward rule, a forward rule, a
negation and a function term. Type each form as you go. Everything shown
was run, and the output is copied from the run.

It takes about half an hour. Read [overview.md](overview.md) first if words
such as constant, microtheory and assertion are new to you. For reference
detail on anything used here, see the user guide,
[using-clyc.md](using-clyc.md).

Conventions: a line that begins with `* ` is the Lisp prompt followed by
what you type (do not type the `* `). The lines after it are what Clyc
prints. A long form is shown on several lines; you can type it that way or
on one line.

## 1. Start

You need SBCL, Quicklisp and the OpenCyc 4.0 release unpacked beside the
`clyc/` checkout; see "What you need" in the [guide](using-clyc.md). From
the `clyc/` directory:

```sh
CLYC_JOURNAL=/tmp/tutorial-journal.lisp CLYC_WORLD=/tmp/tutorial-world.core tools/clyc.sh
```

```
;;; KB loaded: 188,111 constants, 48,238 NARTs, 1,889,842 assertions
*
```

The first start also prints `;;; building Clyc ...` and takes longer,
because it compiles the system. After that a start takes a few seconds.

The two variables give this session a journal and a world file of its own,
so that the tutorial's changes stay out of your real journal. Section 14
comes back to them. Plain `tools/clyc.sh` is the normal way to start.

You are now at an SBCL prompt in the package `CLYC`. Everything you type is
Lisp. CycL sentences are quoted Lisp lists that you hand to functions.

## 2. Look at a term

A constant is written `#$Name`. `find-constant` looks one up by name and
returns NIL when there is none:

```
* (find-constant "PlanetMars")
#$PlanetMars
* (find-constant "PlanetMarz")
NIL
```

Check names this way when in doubt. If you type `#$PlanetMarz` at the
prompt, the reader makes a new, empty constant of that name and says
nothing, and your query then quietly has no answers.

The KB's comment on the term:

```
* (comment #$PlanetMars)
"The planet Mars -- the fourth planet from the Sun."
```

Everything the KB says that mentions the term, each sentence with the
microtheory it is stored in:

```
* (mapcar #'assertion-el-ist-formula (all-term-assertions #$PlanetMars))
((#$ist #$UniverseDataMt (#$isa #$PlanetMars #$Planet))
 (#$ist #$SimpleAstronomyDataMt (#$isa #$PlanetMars #$CelestialBody))
 (#$ist #$UniverseDataMt (#$isa #$PlanetMars #$TerrestrialPlanet))
 (#$ist #$UniversalVocabularyMt (#$isa #$PlanetMars #$Individual))
 (#$ist #$SimpleAstronomyDataVocabularyMt (#$isa #$PlanetMars #$Planet))
 (#$ist #$UniverseDataMt (#$isa #$PlanetMars #$RoundObject))
 (#$ist #$IAUStandardsAndDefinitionsMt
  (#$isa #$PlanetMars #$PlanetInTheSolarSystem))
 (#$ist #$SimpleAstronomyVocabularyMt
  (#$comment #$PlanetMars
   "The planet Mars -- the fourth planet from the Sun."))
 (#$ist
  #<(#$ContextOfPCWFn
     #<(#$OWLOntologyFn "http://www.w3.org/2006/03/wn/wn20/instances")>)>
  (#$synonymousExternalConcept #$PlanetMars
   (#$OWLOntologyFn "http://www.w3.org/2006/03/wn/wn20/instances")
   "synset-Mars-noun-1"))
 (#$ist #$SimpleAstronomyDataMt (#$broaderTerm #$PlanetMars #$OuterSpace))
 (#$ist #$IAUStandardsAndDefinitionsMt
  (#$broaderTerm #$PlanetMars #$SolarSystem))
 (#$ist #$EnglishMt (#$prettyString-Canonical #$PlanetMars "Mars")))
```

There are twelve assertions. Each is a sentence held in a microtheory:
that Mars is a planet is stored in `#$UniverseDataMt`, its English name in
`#$EnglishMt`. One of the microtheories prints as `#<(#$ContextOfPCWFn ...)>`.
It is a function term, a term built by applying a function to arguments;
section 12 makes one.

`#$isa` says that a thing is an instance of a collection. `#$genls` says
that one collection is a subcollection of another. The taxonomy can be
asked directly:

```
* (isa? #$PlanetMars #$Planet #$EverythingPSC)
T
* (genl? #$Planet #$AstronomicalBody #$EverythingPSC)
T
* (isa? #$PlanetMars #$AstronomicalBody #$EverythingPSC)
T
```

The third is not stored anywhere. It follows from the first two: Mars is a
planet, and every planet is an astronomical body.

Clyc can put a sentence into simple English:

```
* (generate-sentence '(#$isa #$PlanetMars #$Planet))
"Mars is a planet."
```

## 3. Ask a query

`new-cyc-query` takes a sentence and a microtheory. A symbol that starts
with `?` is a variable.

```
* (new-cyc-query '(#$isa ?X #$Planet) #$EverythingPSC)
(((?X . #$PlanetTauBooB)) ((?X . #$PlanetEarth)) ((?X . #$Krypton-ThePlanet))
 ((?X . #$PlanetPluto)) ((?X . #$PlanetUranus)) ((?X . #$PlanetJupiter))
 ((?X . #$PlanetNeptune)) ((?X . #$PlanetSaturn)) ((?X . #$PlanetVenus))
 ((?X . #$PlanetMercury)) ((?X . #$PlanetMars)))
:EXHAUST-TOTAL
NIL
NIL
```

Four values come back. The first is the list of answers. Each answer is a
list of bindings, here one binding of `?X`. The second says why the
inference stopped: `:EXHAUST-TOTAL` means there is nothing more to find.
The other two are NIL unless you ask for them (the guide explains them
under "Getting answers a few at a time" and `:metrics`).

`#$EverythingPSC` as the microtheory means "with every microtheory in
view".

A sentence without variables is a yes or no question. Yes is `(NIL)`: one
answer with no bindings. No answer is `NIL`:

```
* (new-cyc-query '(#$isa #$PlanetMars #$Planet) #$EverythingPSC)
(NIL)
:EXHAUST-TOTAL
NIL
NIL
* (new-cyc-query '(#$isa #$PlanetMars #$GasGiant) #$EverythingPSC)
NIL
:EXHAUST-TOTAL
NIL
NIL
```

Read the second result with care. It does not say that Mars is known not to
be a gas giant. It says that Clyc could not prove that it is one. Section
11 comes back to the difference.

A third argument gives query properties. `:return` with a template shapes
the answers, and `:max-number` stops early. The stop reason says so:

```
* (new-cyc-query '(#$isa ?X #$Planet)
                 #$EverythingPSC
                 '(:return (:template ?X) :max-number 3))
(#$PlanetTauBooB #$PlanetEarth #$Krypton-ThePlanet)
:MAX-NUMBER
NIL
NIL
```

A variable may stand in the predicate's place:

```
* (new-cyc-query '(?P #$PlanetMars ?Y) #$EverythingPSC)
(((?P . #$isa) (?Y . #$Planet)) ((?P . #$isa) (?Y . #$CelestialBody))
 ((?P . #$isa) (?Y . #$TerrestrialPlanet)) ((?P . #$isa) (?Y . #$Individual))
 ((?P . #$isa) (?Y . #$RoundObject))
 ((?P . #$isa) (?Y . #$PlanetInTheSolarSystem))
 ((?P . #$comment) (?Y . "The planet Mars -- the fourth planet from the Sun."))
 ((?P . #$broaderTerm) (?Y . #$OuterSpace))
 ((?P . #$broaderTerm) (?Y . #$SolarSystem))
 ((?P . #$prettyString-Canonical) (?Y . "Mars")))
:EXHAUST-TOTAL
NIL
NIL
```

## 4. Conjunctions

`#$and` joins literals. A variable used in two literals must have the same
value in both. The gas giants and their English names:

```
* (new-cyc-query '(#$and (#$isa ?X #$GasGiant)
                         (#$prettyString-Canonical ?X ?NAME))
                 #$EverythingPSC)
(((?X . #$PlanetJupiter) (?NAME . "Jupiter"))
 ((?X . #$PlanetSaturn) (?NAME . "Saturn"))
 ((?X . #$PlanetUranus) (?NAME . "Uranus"))
 ((?X . #$PlanetNeptune) (?NAME . "Neptune"))
 ((?X . #$PlanetTauBooB) (?NAME . "Tau Boo b")))
:EXHAUST-TOTAL
NIL
NIL
```

Add a third literal to keep only the ones in our solar system, and return
the names alone:

```
* (new-cyc-query '(#$and (#$isa ?X #$GasGiant)
                         (#$isa ?X #$PlanetInTheSolarSystem)
                         (#$prettyString-Canonical ?X ?NAME))
                 #$EverythingPSC
                 '(:return (:template ?NAME)))
("Jupiter" "Saturn" "Uranus" "Neptune")
:EXHAUST-TOTAL
NIL
NIL
```

## 5. Microtheories

Every assertion lives in a microtheory. A query asked in a microtheory sees
that microtheory and the ones above it, its `#$genlMt`s. Ask for the
planets in `#$UniverseDataMt`:

```
* (new-cyc-query '(#$isa ?X #$Planet)
                 #$UniverseDataMt
                 '(:return (:template ?X)))
(#$PlanetTauBooB #$PlanetEarth #$PlanetPluto #$PlanetUranus #$PlanetJupiter
 #$PlanetNeptune #$PlanetSaturn #$PlanetVenus #$PlanetMercury #$PlanetMars)
:EXHAUST-TOTAL
NIL
NIL
```

That is ten. In `#$EverythingPSC` there were eleven: `#$Krypton-ThePlanet`
is missing here. From `#$BaseKB`, the microtheory at the top, no planet is
visible at all:

```
* (new-cyc-query '(#$isa ?X #$Planet) #$BaseKB)
NIL
:EXHAUST-TOTAL
NIL
NIL
```

`#$UniverseDataMt` sees `#$BaseKB`, and not the other way round:

```
* (genl-mt? #$UniverseDataMt #$BaseKB)
T
* (genl-mt? #$BaseKB #$UniverseDataMt)
NIL
```

`#$ist` asks in which microtheory something holds. Where is Krypton a
planet?

```
* (new-cyc-query '(#$ist ?MT (#$isa #$Krypton-ThePlanet #$Planet))
                 #$EverythingPSC)
(((?MT . #$WorldMythologyMt)))
:EXHAUST-TOTAL
NIL
NIL
```

That is the point of microtheories: what is true in a mythology does not
leak into astronomy, and both can still share what is above them.

## 6. Make new terms

Now a KB of your own: a few people and who is whose parent. First a
microtheory to keep it in. Check that the name is free, create the
constant, and say what it is:

```
* (find-constant "TutorialMt")
NIL
* (cyc-create-new-ephemeral "TutorialMt")
#$TutorialMt
* (cyc-assert '(#$isa #$TutorialMt #$Microtheory) #$UniversalVocabularyMt)
T
* (cyc-assert '(#$genlMt #$TutorialMt #$BaseKB) #$UniversalVocabularyMt)
T
```

`cyc-create-new-ephemeral` makes a constant. `cyc-assert` takes a sentence
and the microtheory to store it in, and returns T when the sentence was
accepted. Definitions of vocabulary go in `#$UniversalVocabularyMt`. The
`#$genlMt` assertion puts `#$TutorialMt` below `#$BaseKB`, so that it sees
the core of the KB.

A collection for the people, as a subcollection of the KB's own `#$Person`:

```
* (cyc-create-new-ephemeral "TutPerson")
#$TutPerson
* (cyc-assert '(#$isa #$TutPerson #$Collection) #$UniversalVocabularyMt)
T
* (cyc-assert '(#$genls #$TutPerson #$Person) #$UniversalVocabularyMt)
T
```

A predicate with two arguments, both of which must be persons:

```
* (cyc-create-new-ephemeral "tutParentOf")
#$tutParentOf
* (cyc-assert '(#$isa #$tutParentOf #$BinaryPredicate) #$UniversalVocabularyMt)
T
* (cyc-assert '(#$arg1Isa #$tutParentOf #$Person) #$UniversalVocabularyMt)
T
* (cyc-assert '(#$arg2Isa #$tutParentOf #$Person) #$UniversalVocabularyMt)
T
```

Three people:

```
* (cyc-create-new-ephemeral "TutAnn")
#$TutAnn
* (cyc-create-new-ephemeral "TutBob")
#$TutBob
* (cyc-create-new-ephemeral "TutCid")
#$TutCid
```

## 7. Assert facts

Facts about the people go in `#$TutorialMt`:

```
* (cyc-assert '(#$isa #$TutAnn #$TutPerson) #$TutorialMt)
T
* (cyc-assert '(#$isa #$TutBob #$TutPerson) #$TutorialMt)
T
* (cyc-assert '(#$isa #$TutCid #$TutPerson) #$TutorialMt)
T
* (cyc-assert '(#$tutParentOf #$TutAnn #$TutBob) #$TutorialMt)
T
* (cyc-assert '(#$tutParentOf #$TutBob #$TutCid) #$TutorialMt)
T
```

Ask them back:

```
* (new-cyc-query '(#$tutParentOf ?X ?Y) #$TutorialMt)
(((?X . #$TutAnn) (?Y . #$TutBob)) ((?X . #$TutBob) (?Y . #$TutCid)))
:EXHAUST-TOTAL
NIL
NIL
```

Your terms are joined to the rest of the KB. Ann is a `#$TutPerson`, and
`#$TutPerson` is below `#$Person`, so:

```
* (new-cyc-query '(#$isa #$TutAnn #$Person) #$TutorialMt)
(NIL)
:EXHAUST-TOTAL
NIL
NIL
```

The facts are in `#$TutorialMt` and nowhere else. From `#$BaseKB` they are
not seen:

```
* (new-cyc-query '(#$tutParentOf ?X ?Y) #$BaseKB)
NIL
:EXHAUST-TOTAL
NIL
NIL
```

`cyc-assert` checks a sentence before it stores it. `#$Dog` is a
collection, not a person, so this is refused:

```
* (cyc-assert '(#$tutParentOf #$TutAnn #$Dog) #$TutorialMt)
NIL
* (explanation-of-why-not-wff-assert '(#$tutParentOf #$TutAnn #$Dog)
                                     #$TutorialMt)
"Term #$Dog is isa-disjoint with arg-isa #$Person
applicable to argument 2 of relation #$tutParentOf
in mt #$TutorialMt.
"
```

`(why-not-wff-assert SENTENCE MT)` gives the same reason as data. A wrong
number of arguments is refused too:

```
* (cyc-assert '(#$tutParentOf #$TutAnn) #$TutorialMt)
NIL
```

The check is lenient, as on the OpenCyc server: a sentence is refused when
an argument is provably of the wrong kind, not merely because the right
kind cannot be shown.

## 8. A backward rule

A rule is an `#$implies` sentence with variables. Make a predicate for
grandparents and define it by a rule:

```
* (cyc-create-new-ephemeral "tutGrandparentOf")
#$tutGrandparentOf
* (cyc-assert '(#$isa #$tutGrandparentOf #$BinaryPredicate)
              #$UniversalVocabularyMt)
T
* (cyc-assert '(#$implies (#$and (#$tutParentOf ?X ?Y) (#$tutParentOf ?Y ?Z))
                          (#$tutGrandparentOf ?X ?Z))
              #$TutorialMt)
T
```

A rule is stored as a backward rule unless you say otherwise. A backward
rule does nothing when it is asserted. It is used when a query needs it,
and only if the query allows rule steps. By default a query allows none:

```
* (new-cyc-query '(#$tutGrandparentOf ?X ?Z) #$TutorialMt)
NIL
:EXHAUST-TOTAL
NIL
NIL
```

`:max-transformation-depth` says how many rule steps a proof may use:

```
* (new-cyc-query '(#$tutGrandparentOf ?X ?Z)
                 #$TutorialMt
                 '(:max-transformation-depth 1))
(((?X . #$TutAnn) (?Z . #$TutCid)))
:EXHAUST-TOTAL
NIL
NIL
* (new-cyc-query '(#$tutGrandparentOf #$TutAnn #$TutCid)
                 #$TutorialMt
                 '(:max-transformation-depth 1))
(NIL)
:EXHAUST-TOTAL
NIL
NIL
```

Ann is Cid's grandparent. That fact is stored nowhere; it is worked out
each time it is asked.

## 9. A forward rule

A forward rule works the other way. It runs when it is asserted and again
whenever a new fact matches it, and its conclusions are stored as
assertions. Make a collection for people who have a child, and a forward
rule that fills it:

```
* (cyc-create-new-ephemeral "TutParent")
#$TutParent
* (cyc-assert '(#$isa #$TutParent #$Collection) #$UniversalVocabularyMt)
T
* (cyc-assert '(#$genls #$TutParent #$TutPerson) #$UniversalVocabularyMt)
T
* (assertion-count)
1889873
* (cyc-assert '(#$implies (#$tutParentOf ?X ?Y) (#$isa ?X #$TutParent))
              #$TutorialMt
              '(:direction :forward))
T
* (assertion-count)
1889876
```

The count went up by three: the rule itself and two conclusions. (The
absolute numbers also include a few assertions the engine made for its own
use; see section 14.) The conclusions are ordinary facts now, found without
any rule step:

```
* (new-cyc-query '(#$isa ?X #$TutParent) #$TutorialMt)
(((?X . #$TutAnn)) ((?X . #$TutBob)))
:EXHAUST-TOTAL
NIL
NIL
```

Add a person and a fact, and the rule fires again by itself:

```
* (cyc-create-new-ephemeral "TutDee")
#$TutDee
* (cyc-assert '(#$isa #$TutDee #$TutPerson) #$TutorialMt)
T
* (cyc-assert '(#$tutParentOf #$TutCid #$TutDee) #$TutorialMt)
T
* (new-cyc-query '(#$isa ?X #$TutParent) #$TutorialMt '(:return (:template ?X)))
(#$TutAnn #$TutBob #$TutCid)
:EXHAUST-TOTAL
NIL
NIL
```

Cid is now a parent. The backward rule sees the new fact too, the next
time it is asked:

```
* (new-cyc-query '(#$tutGrandparentOf ?X ?Z)
                 #$TutorialMt
                 '(:max-transformation-depth 1))
(((?X . #$TutAnn) (?Z . #$TutCid)) ((?X . #$TutBob) (?Z . #$TutDee)))
:EXHAUST-TOTAL
NIL
NIL
```

## 10. Unassert, and truth maintenance

Take the last fact back:

```
* (cyc-unassert '(#$tutParentOf #$TutCid #$TutDee) #$TutorialMt)
T
* (new-cyc-query '(#$isa ?X #$TutParent) #$TutorialMt '(:return (:template ?X)))
(#$TutAnn #$TutBob)
:EXHAUST-TOTAL
NIL
NIL
* (new-cyc-query '(#$tutGrandparentOf ?X ?Z)
                 #$TutorialMt
                 '(:max-transformation-depth 1))
(((?X . #$TutAnn) (?Z . #$TutCid)))
:EXHAUST-TOTAL
NIL
NIL
```

Cid is no longer in `#$TutParent`. Nobody removed that assertion by hand.
Clyc records for every deduced assertion what it rests on, and withdraws it
when its support goes. This is truth maintenance. The grandparent answer
for Bob went as well, for a simpler reason: it was never stored.

```
* (assertion-count)
1889877
```

After the forward rule the count was 1,889,876. Since then you added two
facts and the rule drew one conclusion, which made 1,889,879. The unassert
took away two: the fact and the conclusion that rested on it.

## 11. Negation and what is not known

Is Cid a parent of Ann? Nothing says so:

```
* (new-cyc-query '(#$tutParentOf #$TutCid #$TutAnn) #$TutorialMt)
NIL
:EXHAUST-TOTAL
NIL
NIL
```

Is it then true that Cid is not a parent of Ann?

```
* (new-cyc-query '(#$not (#$tutParentOf #$TutCid #$TutAnn)) #$TutorialMt)
NIL
:EXHAUST-TOTAL
NIL
NIL
```

No again. Cyc does not assume that what it cannot prove is false. The KB
is taken to be incomplete, so the honest answer to both questions is
"not known". `#$unknownSentence` asks exactly that, whether a sentence
cannot be proved:

```
* (new-cyc-query '(#$unknownSentence (#$tutParentOf #$TutCid #$TutAnn))
                 #$TutorialMt)
(NIL)
:EXHAUST-TOTAL
NIL
NIL
```

A negation can be proved when the KB has grounds for it. Ann is a person,
and the KB knows that no person is a planet:

```
* (new-cyc-query '(#$not (#$isa #$TutAnn #$Planet)) #$TutorialMt)
(NIL)
:EXHAUST-TOTAL
NIL
NIL
```

You can also state a negation as a fact. It is then known, not merely
unproved:

```
* (cyc-assert '(#$not (#$tutParentOf #$TutCid #$TutAnn)) #$TutorialMt)
T
* (new-cyc-query '(#$not (#$tutParentOf #$TutCid #$TutAnn)) #$TutorialMt)
(NIL)
:EXHAUST-TOTAL
NIL
NIL
```

`#$unknownSentence` is most useful inside a conjunction. The people who are
not known to be parents:

```
* (new-cyc-query '(#$and (#$isa ?X #$TutPerson)
                         (#$unknownSentence (#$isa ?X #$TutParent)))
                 #$TutorialMt)
(((?X . #$TutCid)) ((?X . #$TutDee)))
:EXHAUST-TOTAL
NIL
NIL
```

The same over the real KB. The planets not known to be in our solar
system:

```
* (new-cyc-query '(#$and (#$isa ?X #$Planet)
                         (#$unknownSentence (#$isa ?X #$PlanetInTheSolarSystem)))
                 #$EverythingPSC
                 '(:return (:template ?X)))
(#$PlanetTauBooB #$Krypton-ThePlanet #$PlanetPluto)
:EXHAUST-TOTAL
NIL
NIL
```

## 12. Function terms

A function term names a thing by applying a function to arguments. Some
functions compute a value:

```
* (new-cyc-query '(#$evaluate ?N (#$PlusFn 2 3)) #$TutorialMt)
(((?N . 5)))
:EXHAUST-TOTAL
NIL
NIL
```

Others name a thing in the world. The KB has thousands of these, for
example the territory of France:

```
* (new-cyc-query '(#$isa (#$TerritoryFn #$France) ?C)
                 #$EverythingPSC
                 '(:max-number 2))
(((?C . #$Place-NonAgent)) ((?C . #$GeopoliticalRegion)))
:MAX-NUMBER
NIL
NIL
```

Make one of your own: the home of a person. A `#$ReifiableFunction` is one
whose terms are stored in the KB as objects. `#$resultIsa` gives the type
of what the function returns:

```
* (cyc-create-new-ephemeral "TutHomeFn")
#$TutHomeFn
* (cyc-assert '(#$isa #$TutHomeFn #$UnaryFunction) #$UniversalVocabularyMt)
T
* (cyc-assert '(#$isa #$TutHomeFn #$ReifiableFunction) #$UniversalVocabularyMt)
T
* (cyc-assert '(#$arg1Isa #$TutHomeFn #$Person) #$UniversalVocabularyMt)
T
* (cyc-assert '(#$resultIsa #$TutHomeFn #$Place) #$UniversalVocabularyMt)
T
```

And a predicate that uses it:

```
* (cyc-create-new-ephemeral "tutLivesIn")
#$tutLivesIn
* (cyc-assert '(#$isa #$tutLivesIn #$BinaryPredicate) #$UniversalVocabularyMt)
T
* (cyc-assert '(#$arg1Isa #$tutLivesIn #$Person) #$UniversalVocabularyMt)
T
* (cyc-assert '(#$arg2Isa #$tutLivesIn #$Place) #$UniversalVocabularyMt)
T
```

No term for Ann's home exists yet. The first assertion that mentions one
makes it:

```
* (find-nart '(#$TutHomeFn #$TutAnn))
NIL
* (cyc-assert '(#$tutLivesIn #$TutBob (#$TutHomeFn #$TutAnn)) #$TutorialMt)
T
* (find-nart '(#$TutHomeFn #$TutAnn))
#<(#$TutHomeFn #$TutAnn)>
```

The stored object is called a NART. It prints as `#<(...)>`, as on Cyc, and
as the plain function expression inside answers:

```
* (new-cyc-query '(#$tutLivesIn #$TutBob ?W) #$TutorialMt)
(((?W #$TutHomeFn #$TutAnn)))
:EXHAUST-TOTAL
NIL
NIL
```

The new term got its type from the function's `#$resultIsa`:

```
* (new-cyc-query '(#$isa (#$TutHomeFn #$TutAnn) #$Place) #$TutorialMt)
(NIL)
:EXHAUST-TOTAL
NIL
NIL
```

A function term may hold a variable. Who lives in the home of one of their
parents?

```
* (new-cyc-query '(#$and (#$tutParentOf ?P ?C)
                         (#$tutLivesIn ?C (#$TutHomeFn ?P)))
                 #$TutorialMt)
(((?P . #$TutAnn) (?C . #$TutBob)))
:EXHAUST-TOTAL
NIL
NIL
```

## 13. Why an answer holds

Ask for the supports of an answer with `:return :bindings-and-supports`
(or `:supports` for the supports alone):

```
* (new-cyc-query '(#$tutGrandparentOf #$TutAnn ?Z)
                 #$TutorialMt
                 '(:max-transformation-depth 1 :return :bindings-and-supports))
((((?Z . #$TutCid))
  (#<AS:(#$implies (#$and (#$tutParentOf ?X ?Y) (#$tutParentOf ?Y ?Z))
         (#$tutGrandparentOf ?X ?Z)):#$TutorialMt>
   #<AS:(#$tutParentOf #$TutAnn #$TutBob):#$TutorialMt>
   #<AS:(#$tutParentOf #$TutBob #$TutCid):#$TutorialMt>)))
:EXHAUST-TOTAL
NIL
NIL
```

The supports are three assertions; each prints as `#<AS:SENTENCE:MT>`.
`support-sentence` turns each into its sentence:

```
* (mapcar #'support-sentence
          (first (new-cyc-query '(#$tutGrandparentOf #$TutAnn #$TutCid)
                                #$TutorialMt
                                '(:max-transformation-depth 1 :return :supports))))
((#$implies (#$and (#$tutParentOf ?var0 ?var1) (#$tutParentOf ?var1 ?var2))
  (#$tutGrandparentOf ?var0 ?var2))
 (#$tutParentOf #$TutAnn #$TutBob) (#$tutParentOf #$TutBob #$TutCid))
```

That is the whole proof: the rule and the two facts it was applied to.
(The rule's variables print as `?var0`, `?var1` and `?var2`; that is how a
stored rule holds them.)

Not every support is an assertion. An answer worked out by the taxonomy
has a support that names the module, here `:ISA`:

```
* (new-cyc-query '(#$isa #$TutAnn #$Person) #$TutorialMt '(:return :supports))
(((:ISA (#$isa #$TutAnn #$Person) #$TutorialMt :TRUE-DEF)))
:EXHAUST-TOTAL
NIL
NIL
```

`why-isa?` gives the chain of stored links behind such an answer:

```
* (why-isa? #$TutAnn #$Person #$TutorialMt)
(((#$isa #$TutAnn #$TutPerson) :TRUE) ((#$genls #$TutPerson #$Person) :TRUE))
```

For a stored fact you can ask what it rests on. The predicates
`#$assertionArguments` and `#$deductionSupports` answer that inside CycL.
Ann's membership in `#$TutParent` was concluded by the forward rule:

```
* (new-cyc-query '(#$assertionArguments (#$isa #$TutAnn #$TutParent) ?A)
                 #$EverythingPSC)
(((?A #$CycDeductionDatastructureFn 337095)))
:EXHAUST-TOTAL
NIL
NIL
* (new-cyc-query '(#$and (#$assertionArguments (#$isa #$TutAnn #$TutParent) ?A)
                         (#$deductionSupports ?A ?S))
                 #$EverythingPSC
                 '(:return (:template ?S)))
((#$implies (#$tutParentOf ?X ?Y) (#$isa ?X #$TutParent))
 (#$tutParentOf #$TutAnn #$TutBob))
:EXHAUST-TOTAL
NIL
NIL
```

It rests on a deduction (the number may differ in your session), and the
deduction rests on the forward rule and one fact. A fact you asserted
yourself rests on its being asserted:

```
* (new-cyc-query '(#$assertionArguments (#$tutParentOf #$TutAnn #$TutBob) ?A)
                 #$EverythingPSC)
(((?A #$SubLSymbolEntityFn #$HLAssertedArgumentKeywordDatastructure
   (#$SubLQuoteFn :ASSERTED-TRUE-DEF))))
:EXHAUST-TOTAL
NIL
NIL
```

The KB browser shows the same on an assertion's page; see "The browser" in
the [guide](using-clyc.md).

## 14. The journal, and cleaning up

Quit:

```
* (sb-ext:exit)
```

Clyc does not write the KB back to disk in OpenCyc's format. What makes
your changes last is the journal: every successful create, assert,
unassert and kill typed at the top level was appended to the journal file
as one form. Look at it from the shell:

```sh
head -5 /tmp/tutorial-journal.lisp
```

```
(:CREATE "TutorialMt" "4db8c5b7-78de-49c9-ac95-56d9b1277eca")
(:ASSERT (#$isa #$TutorialMt #$Microtheory) #$UniversalVocabularyMt :DEFAULT NIL)
(:ASSERT (#$genlMt #$TutorialMt #$BaseKB) #$UniversalVocabularyMt :DEFAULT NIL)
(:CREATE "TutPerson" "d50f049d-7848-4a82-8dcf-3762c7e70106")
(:ASSERT (#$isa #$TutPerson #$Collection) #$UniversalVocabularyMt :DEFAULT NIL)
```

(The long strings are the new constants' identifiers and differ on every
run.) The file has 40 lines. The refused asserts are not in it, and
neither are the forward rule's conclusions: those are drawn again when the
journal is replayed. Start Clyc again the same way and it replays the
file:

```sh
CLYC_JOURNAL=/tmp/tutorial-journal.lisp CLYC_WORLD=/tmp/tutorial-world.core tools/clyc.sh
```

```
;;; KB loaded: 188,111 constants, 48,238 NARTs, 1,889,842 assertions
;;; journal /tmp/tutorial-journal.lisp: 40 changes applied
```

Everything is back, the deduced facts included:

```
* (new-cyc-query '(#$tutGrandparentOf ?X ?Z)
                 #$TutorialMt
                 '(:max-transformation-depth 1))
(((?X . #$TutAnn) (?Z . #$TutCid)))
:EXHAUST-TOTAL
NIL
NIL
* (new-cyc-query '(#$isa ?X #$TutParent) #$TutorialMt '(:return (:template ?X)))
(#$TutAnn #$TutBob)
:EXHAUST-TOTAL
NIL
NIL
```

`cyc-kill` removes a term together with every assertion that mentions it.
Kill Bob, and the facts about him go, and with them the conclusions that
rested on those facts:

```
* (cyc-kill #$TutBob)
T
* (new-cyc-query '(#$tutParentOf ?X ?Y) #$TutorialMt)
NIL
:EXHAUST-TOTAL
NIL
NIL
* (new-cyc-query '(#$isa ?X #$TutParent) #$TutorialMt)
NIL
:EXHAUST-TOTAL
NIL
NIL
```

Remove the rest of the tutorial's terms:

```
* (mapc #'cyc-kill
        (list #$TutAnn #$TutCid #$TutDee #$TutHomeFn #$tutLivesIn
              #$tutParentOf #$tutGrandparentOf #$TutParent #$TutPerson
              #$TutorialMt))
(#$TutAnn #$TutCid #$TutDee #$TutHomeFn #$tutLivesIn #$tutParentOf
 #$tutGrandparentOf #$TutParent #$TutPerson #$TutorialMt)
* (find-constant "TutAnn")
NIL
* (assertion-count)
1889857
```

The count is 15 above the 1,889,842 the KB started with. Those are not
yours: the first time a new microtheory, collection, binary predicate and
unary function was made, the engine made a prototype term for that kind
(`#$ThePrototypicalMicrotheory` and so on), as the OpenCyc server does.
They stay.

Quit with `(sb-ext:exit)` and delete `/tmp/tutorial-journal.lisp`. In
ordinary use you start with plain `tools/clyc.sh`, and the journal is
`clyc-journal.lisp` beside the `clyc/` directory. When a journal grows
long, `(save-world)` saves the whole running system so that the next start
does not replay it all; see "The world" in the guide.

## Where to go next

- [using-clyc.md](using-clyc.md), the user guide: every query property,
  the predicates and functions that queries can use (arithmetic, dates,
  strings, sets, time), the kinds of rule (existentials, exceptions,
  disjunctions), the API servers and the browser.
- `tools/clyc.sh --browser` and then `http://localhost:3602/`: the KB as
  web pages. Every term and assertion has a page; there is a query form
  with the reasons for each answer and the inference tree, forms to assert,
  change and remove, KE Text for a batch of changes, a hierarchy browser,
  and the other tools of Cyc's own browser ("The browser" in the user
  guide lists them).
- [overview.md](overview.md): how the parts of the system fit together,
  and where each is documented.
- [api-reference.md](api-reference.md): every function the API accepts.
- `tools/tests/*-steps.txt`: the step and scenario tests are larger
  examples of the same kind as this tutorial (a family, a shop, an
  organisation, a zoo), each compared with the OpenCyc 4.0 server.
- [../notes/status.md](../notes/status.md): what works and what does not.

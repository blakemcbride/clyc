# Using Clyc with the OpenCyc 4.0 knowledge base

For learning Clyc and for everyday use read the manual,
[`manual/manual.pdf`](manual/manual.pdf). This file is the detailed record: every
behaviour, the comparison with the server, and the test scores.

This guide covers running Clyc as a working Cyc: loading a knowledge base,
asking queries, changing the KB, and checking Clyc against the OpenCyc 4.0
server. It describes the state of the `master` branch. For the design of each
subsystem, see `docs/ai-docs/README.md`.

New to Cyc or to Clyc? Read [overview.md](overview.md) and work through [tutorial.md](tutorial.md) first.

Clyc began as a literal port of the LarKC release of the Cyc inference engine.
That release had much of its code stripped. Where this guide says a function is
new, it was written for Clyc and is not a port; such code is marked `[Clyc]` in
the source.

## What you need

- SBCL (tested with 2.6.3) and Quicklisp, with the libraries alexandria,
  bordeaux-threads, flexi-streams, named-readtables and usocket-server.
- The KB comes with the repository: the OpenCyc 4.0 dump (188,111
  constants, 48,238 NARTs and 1,889,842 assertions), the 65 files of the
  release's `server/cyc/run/units/5022/` unchanged, packed in `kb/` as three
  `xz` archives. The first build unpacks them into `kb/units/5022/` (607 MB,
  a few seconds, once; `tools/kb-dir.sh`). `CLYC_KB` names another dump.
- About 2 GB of RAM.

The scripts named below live in the `tools/` directory of the `clyc/`
checkout, and the paths are relative to it. Only the tests that compare with
the OpenCyc server need the OpenCyc 4.0 release, unpacked as `opencyc-4.0/`
beside the checkout.

## Starting

```sh
tools/clyc.sh              # start; builds the image first if there is none
tools/clyc.sh --rebuild    # recompile Clyc, then start
tools/clyc.sh --browser    # start, with the KB browser at http://localhost:3602/
```

This starts the system, replays the journal (see below) and leaves you at an
SBCL prompt in package `CLYC`. Quit with `(sb-ext:exit)`. It starts from the
world when there is one (see "The world") and otherwise loads the KB dump,
which takes about a second.

Always use `--rebuild` after changing a source file. The port inlines many
functions, so a partial rebuild leaves stale code; the build script recompiles
everything, which takes a few seconds.

To do the same by hand:

```lisp
(ql:quickload "clyc")
(in-package :clyc)
(system-code-initializations)
(load-kb "/path/to/clyc/kb/units/5022/")   ; unpacked by tools/kb-dir.sh
```

`load-kb` looks the dump directory over before it reads it: a file that is
missing, empty or shorter than its index says stops the load with a
`kb-dump-error` naming the file, and `tools/clyc.sh` then prints the message
and does not start. (Before 2026-12-30 such a dump was loaded in silence and
the KB answered nothing.) Bytes changed inside a file cannot be seen that way:
the dump carries no checksums.

## Terms

`#$Name` reads a constant, as in CycL. A function term is a list,
`(#$TerritoryFn #$CityOfParisFrance)`. Variables are symbols that start with a
question mark, `?X`. A constant name that is not in the KB is read as a new,
empty constant without any warning, so check spelling:
`(find-constant "Dog")` returns the constant or NIL.

## Asking

```lisp
(new-cyc-query '(#$isa ?X #$Planet) #$EverythingPSC)
;; => (((?X . #$PlanetMercury)) ((?X . #$PlanetVenus)) ...)   ; the answers
;;    :EXHAUST-TOTAL                                           ; why it stopped
```

The first value is a list of answers, each a list of variable bindings. A
closed query that is true gives `(NIL)`, one answer with no bindings; a query
with no answer gives `NIL`. The second argument is the microtheory.
`#$EverythingPSC` asks with every microtheory in view.

A third argument gives query properties as a property list. A property
neither system knows (a misspelt `:max-numbr`) is an error, as on the server:

| Property | Meaning |
| --- | --- |
| `:max-transformation-depth` | How many rule steps a proof may use. The default is 0: no rules. |
| `:max-number` | Stop after this many answers. |
| `:max-time` | Stop after this many seconds. The halt reason is then `:max-time`. |
| `:return` | `:bindings` (the default), `:supports`, `:bindings-and-supports`, or `(:template X)`: X once for each answer with the answer's values put in for its variables, so `(:template ?Y)` gives a plain list of values. A support comes back as an assertion or support object; `(support-sentence S)` gives its sentence (a rule's variables show as `?var0`, `?var1`). |
| `:inference-mode` | `:minimal` (no rules), `:shallow` or `:extended` (rules, to a depth the mode sets) in place of setting the limits one by one. |
| `:allow-abnormality-checking?` | NIL to ignore the exceptions to rules. |
| `:max-step` | Stop after this many steps of the planner. |
| `:max-problem-count` | Stop when the search has made this many subproblems. The halt reason is then `:max-problem-count`. |
| `:productivity-limit` | The most a single lookup may cost; a literal that would cost more is not looked up. `:positive-infinity` removes the limit. |
| `:removal-backtracking-productivity-limit` | In a conjunction the cheapest order of the literals is taken, and also every other order whose first literal is expected to cost at most this (100 for each expected answer). The default is 0, as the OpenCyc 4.0 server behaves: only the cheapest order. A higher limit tries more orders. |
| `:allowed-modules` | Which answering modules may be used: `:all` (the default), a module name, a list of names, or `(:not ...)`, `(:or ...)`, `(:and ...)`, `(:module-type ...)` over those. |
| `:allowed-rules`, `:forbidden-rules` | Lists of rule assertions that may or may not be used. |
| `:forget-extra-results?` | T to return no more than `:max-number` answers even when more were found. |
| `:allow-indeterminate-results?` | NIL to leave out answers that are skolem terms. |
| `:new-terms-allowed?` | NIL to leave out answers that are function terms made for the question. |
| `:answer-language` | `:el` (the default) or `:hl`. |
| `:continuable?` | T to keep the inference so that it can be run further; see below. |
| `:metrics` | A template of metric names; the fourth value of `new-cyc-query` is the template with each name replaced by its value. `:answer-count`, `:total-steps`, `:steps-to-first-answer`, `:steps-to-last-answer`, `:steps-per-answer`, `:problem-count`, `:proof-count`, `:link-count`, `:tactic-count`, `:executed-tactic-count`, `:possible-tactic-count`, `:discarded-tactic-count`, the link counts by kind (`:content-`, `:structural-`, `:removal-`, `:transformation-link-count`), the problem counts by status, shape and provability (`:finished-`, `:possible-`, `:single-literal-`, `:join-`, `:disjunctive-`, `:good-`, `:no-good-problem-count` and the rest), the times in seconds. A question with `#$or` at the top has them too, put together from its disjuncts. As on the server, a simple question asked without `:total-steps` is answered without a problem store, and the counts of problems, proofs, links and tactics are then NIL. |
| `:rewrite-allowed?` | T to let a closed literal of one of three pairs of equivalent forms be answered from the other: `(#$subSituationTypes A B)` and `(#$relationAllExists #$subSituations A B)`, `(#$subEventTypes A B)` and `(#$relationAllExists #$subEvents A B)`, `(#$groupTypeMemberType A B)` and `(#$relationAllInstance #$groupMemberType A B)`. The supports are the stored fact and `(:code RULE #$BaseKB :TRUE-DEF)`. |
| `:abduction-allowed?` | T to let a literal that is not known be assumed. A closed literal is then true with the support `(:abduction SENTENCE MT :TRUE-DEF)`; an open one gets, for each variable, a term `(#$AbducedTermFn (#$CycProblemStoreFn ID) TYPE N)` whose TYPE is the argument's constraint. Not assumed: a literal known false, one whose argument is of a collection disjoint with the argument's constraint, one of a `#$NonAbduciblePredicate` or an evaluatable predicate, a variable in an argument with `#$notAbducibleForArg` or of a `#$NonAbducibleCollection`. A rule marked `#$nonAbducibleRule` takes no assumed literal. |
| `:cache-inference-results?` | T to store what rules conclude. When the question is one atomic sentence, each conclusion a rule gives from an antecedent proved without a rule is put in the KB, in the question's microtheory, as a deduction from the rule and the facts used. Later questions find it without rules, and it goes when one of those facts is unasserted. Nothing is stored for a conjunction, disjunction, negation or implication. |

A limit may be given as NIL or `:positive-infinity` to mean none. Some
properties the server knows are accepted and have no effect, because what
they turn on is not in this engine:
`:forward-max-time`, `:metrics` for process
times, and a few others. A value of the wrong kind (a string for a number)
is an error.

What works, each checked against the server:

- Single literals and conjunctions, including joins where one binding of the
  first literal has many answers for the second.
- Negation, `#$thereExists`, and disjunction (`#$or`, `#$implies`, `#$xor`,
  `#$equiv`).
- The taxonomy predicates `#$isa`, `#$genls`, `#$genlMt`, `#$disjointWith`,
  `#$genlPreds`, `#$genlInverse`, `#$nearestIsa`, `#$nearestGenls`,
  `#$quotedIsa`.
- Function terms: a closed one is looked up or, as on the server, given a NART.
- Rules, with `:max-transformation-depth` 1 or more, including a rule whose
  body needs further rules for more than one of its parts.
- The same sentence asserted in more than one microtheory.
- Negation of an ordinary predicate: `(#$not (P a b))` holds when a predicate
  linked to P by `#$negationPreds` or `#$negationInverse` is known of a and b.
- Negation in the hierarchies: `(#$not (#$genls A B))` holds when A and B are
  disjoint or B is a proper spec of A, `(#$not (#$genlPreds A B))` and
  `(#$not (#$genlInverse A B))` when B is below A, and none of them merely
  because no link is known. `#$genlMt` holds of microtheories only.
- Transitive and reflexive predicates such as `#$superTaxons` and
  `#$genlFuncs`: the closure from either argument, and a check of two given
  terms. A reflexive predicate with both arguments open pairs each instance
  of its smallest argument type with itself, when there are few enough of
  them: `(#$genlFunctions ?X ?Y)` gives about 4,900 pairs,
  `(#$ableToAffect ?X ?Y)` none, as on the server.
- A predicate answered from the assertions of its more specific predicates
  and inverses, with or without a bound argument.
- Inheritance along `#$transitiveViaArg` and `#$transitiveViaArgInverse`:
  `(#$requiredActorSlots #$CatalyticReaction ?X)` gives what is asserted for
  the genls of `#$CatalyticReaction` as well. An open argument takes asserted
  values only, as in the server's default mode.
- What is stated of every instance of a collection, by
  `#$relationAllInstance`, `#$relationInstanceAll`, `#$relationAllExists` and
  `#$relationExistsAll`: `(#$arityMax #$Kroon-Estonia ?X)` is 2 because every
  `#$UnitOfMeasure` has that. The last two give an unnamed term such as
  `(#$RelationAllExistsFn #$isa #$arity #$Predicate #$NonNegativeInteger)`.
- Arithmetic and comparison: `#$evaluate` with `#$PlusFn`, `#$TimesFn` and the
  like, `#$greaterThan`, `#$lessThan`, `#$integerBetween`, `#$different`,
  `#$equals`, `#$elementOf` over `#$TheSet`.
- Quantities with a unit and ranges: `(#$PlusFn (#$Meter 2) (#$Meter 3))` is
  `(#$Meter 5)`, `(#$Meter 1 3)` is the range from 1 to 3 metres, and a range
  is greater than another when all of it is. Only equal units combine (the
  server does the same; the OpenCyc KB has no conversion factors).
  `(#$Maximum SET FUNCTION)`, `#$Minimum`, `#$Average`, `#$Median`, `#$PlusAll`
  and `#$TimesAll` work over a `#$TheSet` or `#$TheList`. The trigonometric
  functions take `(#$Radian n)`.
- Dates such as `(#$DayFn 28 (#$MonthFn #$February (#$YearFn 2001)))`:
  `#$DateAfterFn` and `#$DateBeforeFn` with a duration (`#$DaysDuration` and
  the like), `#$TimeElapsedFn`, `#$laterThan`, `#$dateSubsumes`, the day of the
  week, the parts of a date, and dates to and from strings.
- Strings, lists (`#$TheList`), sets and formulas: `#$SubstringFn`,
  `#$StringReplaceSubstringFn`, `#$ReverseListFn`, `#$SetOrCollectionUnionFn`,
  `#$FormulaArgFn`, `#$SubstituteFormulaFn` and about sixty more.
- Predicates about terms, formulas and assertions: `#$constantName`,
  `#$constantGUID`, `#$myCreationTime`, `#$argN`, `#$operatorFormulas`,
  `#$formulaArity`, `#$natFunction`, `#$natArgument`, `#$memberOfList`,
  `#$subsetOf` over sets, `#$concatenateStrings`, `#$assertedSentence`,
  `#$ist-Asserted`, `#$assertedPredicateArg`, `#$assertedTermSentences`,
  `#$kbSentence`, `#$admittedSentence`, `#$consistent`, the `#$nearest...`
  family (`#$nearestCommonIsa`, `#$nearestDifferentGenls`, `#$nearestGenlMt`
  and so on), `#$extentCardinality`, `#$negationPreds` and
  `#$negationInverse`. `(#$regexStringMatch PATTERN STRING)` and
  `#$regexSubstringMatch` take regular expressions in Java's syntax, as the
  server does (counted and reluctant repeats, look-around, back-references,
  `\b`, `(?i)` and the rest; the API function is
  `find-all-matches-for-regular-expression`). `#$isa` also answers for a number or string, by the
  collection's defining function, and for an unreified function term.
- An assertion named by its sentence: `#$assertionMt`, `#$assertionDirection`,
  `#$assertionTruth`, `#$assertionArguments` (what it rests on: its being
  asserted, or a deduction given as `(#$CycDeductionDatastructureFn <id>)`),
  `#$assertionDeductions`, and `#$deductionSupports` for the sentences such a
  deduction rests on. `(#$denotes (#$Quote X) ?Y)` gives X, as do `#$means`
  and `#$expresses`. `#$assertionAssertTime` and `#$assertionAssertDate` give
  when it was asserted, `#$myCreationDate` when a constant was made,
  `#$termFormulas` the terms of a formula, `#$assertedTermSetSentences` the
  stored sentences that mention every term of a set, and
  `#$exactlyAssertedSentence` whether a sentence is stored as it stands.
- Indexicals: `(#$indexicalReferent #$Today-Indexical ?X)` gives today's date,
  `#$Now` the time to the second, `#$Yesterday-Indexical` and
  `#$Tomorrow-Indexical` the days either side, `#$QueryMt` the microtheory the
  question is asked in, `#$TheUser` the current cyclist and
  `#$TheCurrentKBNumber` the KB's number. `#$laterThan` accepts them:
  `(#$laterThan #$Now (#$YearFn 2000))`.
- A predicate that holds the value of an evaluatable function in its last
  argument, when the other arguments are given: `(#$timeElapsed (#$YearFn 2002)
  (#$YearFn 2005) ?X)` gives `(#$YearsDuration 3)`, and likewise
  `#$nthInList`, `#$lengthOfList`, `#$ratioOfTo`, `#$mathematicalDifference`,
  `#$minQuantValue`, `#$dateAtDurationAfter`, `#$dayOfWeekAfterDate`,
  `#$secondsSince1970ToDate` and the other predicates the KB pairs with a
  function by `#$functionCorrespondingPredicate-Canonical`.
- Sentence-valued predicates: `#$ist` with the microtheory given or open,
  `#$knownSentence`, `#$unknownSentence`, `#$trueSentence`,
  `#$assertedSentence`, `#$consistent`. The sentence may be atomic or built
  with `#$and`, `#$or`, `#$not`, `#$implies`, `#$thereExists` and `#$forAll`:
  `(#$knownSentence (#$not (#$isa #$PlanetMars #$Dog)))`,
  `(#$ist ?MT (#$and (#$isa ?X #$Planet) (#$isa ?X #$Individual)))`. A
  compound sentence is asked as a query of its own.
- Time. Twenty-one relations between two intervals are worked out from the
  calendar when both are given: `#$temporallySubsumes`,
  `#$temporallyIntersects`, `#$temporallyDisjoint`, `#$startsAfterEndingOf`,
  `#$startsAfterStartingOf`, `#$endsAfterEndingOf`, `#$endsAfterStartingOf`,
  `#$startsDuring`, `#$endsDuring`, `#$contiguousAfter`,
  `#$temporallyCoterminal`, `#$temporallyCooriginating`,
  `#$temporallyStartedBy`, `#$temporallyFinishedBy`, `#$cotemporal`,
  `#$overlapsStart`, `#$startingDate`, `#$endingDate` and the three
  `#$temporalBounds...` predicates. An interval may be a date of any
  precision (`(#$YearFn 2004)` down to a second), `(#$DecadeFn 200)`,
  `(#$CenturyFn 21)`, `(#$QuarterFn 1 (#$YearFn 2004))`,
  `(#$TimeIntervalInclusiveFn A B)`, `(#$TimeIntervalBetweenFn A B)`,
  `(#$IntervalStartedByFn A)`, `(#$IntervalEndedByFn A)` or
  `#$Always-TimeInterval`. The negation is worked out too:
  `(#$not (#$temporallySubsumes (#$MonthFn #$March (#$YearFn 2004))
  (#$YearFn 2004)))` is true. With an argument open there is no answer
  unless something else in the question supplies the interval.
- Sets and predicates given by a condition. `(#$elementOf ?X (#$TheSetOf ?Y
  <sentence>))` gives what meets the sentence, a closed `#$elementOf` checks
  one thing, `(#$not (#$elementOf ...))` works for both kinds of set, and
  `(#$extentCardinality (#$TheSetOf ...) ?N)` counts. A collection given
  by a condition works the same way with `#$isa`:
  `(#$isa ?X (#$TheCollectionOf ?Y <sentence>))`, and
  `(#$genls (#$TheCollectionOf ?Y <sentence>) C)` is true when whatever
  meets the sentence must be an instance of `C`.
  `((#$Kappa (?A ?B) <sentence>) x y)` is asked as the sentence with `x` and
  `y` put in, and `((#$Lambda (?A) <term>) x)` is the term with `x` put in.
  As on the server, `#$isa` does not look inside `#$CollectionUnionFn`,
  `#$CollectionIntersection2Fn`, `#$CollectionDifferenceFn` or
  `#$CollectionSubsetFn`: such a question has no answers.
- The counting quantifiers `#$thereExistExactly`, `#$thereExistAtLeast` and
  `#$thereExistAtMost` are asked as `#$thereExists`; the number is not
  checked. The server does the same (it says there are exactly 3 planets
  and at least 30). Asserted in the conclusion of a rule, or as a sentence
  of its own, a counting quantifier makes one unnamed term whose last
  argument is the number, as on the server: `(SKF-n b1 1)` for exactly 1,
  `(SKF-n b1 (#$IntervalMinFn 2))` for at least 2,
  `(SKF-n b1 (#$IntervalMaxFn 2))` for at most 2. In the antecedent of a
  rule it is refused (the server stores a rule that never fires for at-least
  and at-most, and refuses exactly).

The taxonomy can also be asked directly, which is faster than a query:
`(isa? term col mt)`, `(genl? spec genl mt)`, `(all-isa term mt)`,
`(all-genls col mt)`, `(all-specs col mt)`, `(all-instances col mt)`,
`(genl-mt? spec genl)`, `(disjoint-with? c1 c2 mt)`.

### Function terms with a variable inside

A function term may have a variable in it:

```lisp
(new-cyc-query '(#$isa (#$TerritoryFn ?Y) #$GeographicalRegion) #$EverythingPSC)   ; 1,226 answers
(new-cyc-query '(#$and (#$isa ?Y #$Planet) (#$equals ?X (#$TerritoryFn ?Y))) #$EverythingPSC)
```

As on the server, the term is taken out of the sentence and a
`(#$termOfUnit ?V <term>)` literal put in its place (`(#$evaluate ?V <term>)`
for a function that computes its value, such as `#$PlusFn`). When nothing
else in the sentence can bind the variable, the answers are the terms of that
shape the KB already has; when another part binds it, as `?Y` above, each
binding gives the term whether the KB has it or not, and no new term is
stored. `:new-terms-allowed? nil` in the query properties limits the answers
to terms the KB already has. A rule may have such a term too.
`answers-test.sh fnvar` compares 36 of these with the server: 32 the same. Two such literals that could each bind the other's variable wait for each other and give nothing, as on the server.
A `#$termOfUnit` sentence asked alone with a variable in its formula gives
the odd answer the server gives (the formula back, variable and all).

### Microtheories with a time

About 14,000 facts of the KB are in a microtheory with a time attached, for
example that Abraham Lincoln was a `#$MaleHuman` from 1809 to 1865:

```lisp
(#$MtSpace #$HistoricalPeopleDataMt
           (#$MtTimeWithGranularityDimFn
            (#$TimeIntervalInclusiveFn (#$DayFn 12 (#$MonthFn #$February (#$YearFn 1809)))
                                       (#$DayFn 14 (#$MonthFn #$April (#$YearFn 1865))))
            #$TimePoint))
```

Such a fact is found when you ask in `#$EverythingPSC` or `#$InferencePSC`,
and when you ask in a microtheory with a time of its own that lies inside
the fact's:

```lisp
(new-cyc-query '(#$isa #$AbrahamLincoln #$MaleHuman)
               '(#$MtSpace #$HistoricalPeopleDataMt (#$MtTimeDimFn (#$YearFn 1850))))  ; true
```

It is not found from the plain microtheory `#$HistoricalPeopleDataMt`, nor
with `(#$YearFn 1950)`. A fact whose time runs to `#$Now` is the same: it
needs a time in the question. This is how the server behaves
(`forms-test.sh timemt`, 28 of 28). You can assert in such a microtheory too.

A question can be asked in several microtheories at once: what any one of them
sees is found (`forms-test.sh mtunion`, 46 of 46 the same as the server).

```lisp
(new-cyc-query '(#$isa ?X #$Planet)
               '(#$MtUnionFn #$UniverseDataMt #$BaseKB))
```

### Supposing

A sentence that begins with `#$forAll` is answered by supposing, and so is an
`#$implies` asked with the query property `:conditional-sentence? t`:

```lisp
(new-cyc-query '(#$forAll ?X (#$implies (#$isa ?X #$Planet) (#$isa ?X #$Thing)))
               #$EverythingPSC)                            ; => (NIL), true
(new-cyc-query '(#$implies (worksOn Ann ProjectB) (busy Ann)) mt
               '(:conditional-sentence? t :max-transformation-depth 1))
(new-cyc-query '(#$implies (#$isa ?S Manager) (#$isa ?S Staff)) mt
               '(:conditional-sentence? t))                ; => (NIL): for any ?S
```

A new constant stands for the quantified variable, or for each variable of
the antecedent, and gets the types its place in the antecedent requires. The
antecedent is asserted in a microtheory made for the query, the consequent is
asked there as an ordinary question (under a `#$forAll` without rules, as on
the server), and then the constants and the microtheory are removed; none of it is written to the journal. Supposing what
the KB denies proves nothing by itself. With `:conditional-sentence? t` a
sentence that is not an implication is ill-formed, as on the server.

Without that property an implication is the plain truth function "not A, or
B", as on the server: `(#$implies A B)` with A closed holds when A is known to
be false or B is proved, whatever one has to do with the other. With a
variable open in B the answers are those of B (the server calls that question
ill-formed). So a "what if" question must say `:conditional-sentence? t`.

In the `forall` test set 22 of 28 are the same as the server. In five of the
others Clyc gives the logically correct or fuller answer: the server finds
nothing when the consequent is a conjunction, an existential or has a
variable open, and it does not use the symmetry of `#$spouse`. In one the
server says `(#$implies (#$isa #$Dog #$Collection) (#$isa #$PlanetMars #$Dog))`
is true, which is unexplained.

### Getting answers a few at a time

A query made with `:continuable? t` can be stopped and run further. The
inference is the third value of `new-cyc-query`:

```lisp
(multiple-value-bind (answers why inference)
    (new-cyc-query '(#$isa ?X #$Planet) #$EverythingPSC
                   '(:continuable? t :max-number 3))
  ...)                                         ; 3 answers, :MAX-NUMBER
(continue-inference inference '(:max-number 4 :continuable? t)) ; 4 more, :MAX-NUMBER
(continue-inference inference)                  ; the last 4, :EXHAUST-TOTAL
```

`:max-number` counts the answers of each run, and only new answers are
returned. As on the server, `:continuable? t` is passed again on each call
that is to be followed by another: a run continued without it is the last,
and `continue-inference` on an inference that cannot be continued (one that
ended `:exhaust-total`, or was last run without `:continuable? t`) signals an
error. A continuable question that has run out of work ends `:exhaust`, not
`:exhaust-total`, while some part of it only waits for more rule depth;
continued with a greater `:max-transformation-depth` it takes those rule
steps. `cyc-query` remembers its last continuable inference, and
`(cyc-continue-query :last '(:max-number 4))` continues it, keeps it
continuable, and gives NIL when there is nothing more. Disjunctive queries
cannot be continued.

### When an answer looks wrong

- A collection with very many instances gives no answers at all, here and
  on the server: `(#$isa ?X #$Person)` costs more than the default limit on
  a single lookup. Pass `(:productivity-limit :positive-infinity)` to get
  all 12,877.
- An error inside inference is caught and the query returns no answers. Set
  `*inference-debug?*` to T to see the error.
- A lookup module that reaches stripped code is skipped, not signalled, and
  counted in the hash table `*missing-larkc-skipped*`. Look there when a query
  returns fewer answers than you expect. `tools/tests/skipped.sh` runs all the
  test queries in one image and prints that table; at present the only entry
  is a planning heuristic that has no body and scores zero.
- A question with rules and a depth limit can, rarely, have one answer more
  or fewer when it is asked again in the same session (one cause of this
  was removed on 2026-12-27; others may remain). The planner prefers
  rules that have succeeded before and keeps counts of that, so the order
  of its work changes as the session goes on, and with a depth limit the
  order decides what is reached. `(clear-all-transformation-rule-statistics)`
  forgets the counts; `(setf *strategic-heuristic-rule-historical-utility-enabled?* nil)`
  turns the preference off, and the same question then always has the same
  answers.
- Do not print an inference, strategy or problem structure without binding
  `*print-circle*` or a small `*print-level*`. They are circular.

## Changing the KB

```lisp
(cyc-create-new-ephemeral "MyPlanet")                       ; a new constant
(cyc-assert (list #$isa #$MyPlanet #$Planet) #$UniverseDataMt)
(cyc-assert '(#$implies (#$isa ?X #$DwarfPlanet) (#$comment ?X "Small."))
            #$UniverseDataMt '(:direction :forward))        ; a forward rule
(cyc-unassert (list #$isa #$MyPlanet #$Planet) #$UniverseDataMt)
(cyc-kill #$MyPlanet)                                       ; remove a term
```

Each returns T on success and NIL when the change was refused.
`cyc-unassert` also returns T for a well-formed sentence that was not there,
as the server does. Some predicates are stored in a fixed microtheory
whatever one is named (`#$decontextualizedCollection`, in `#$BaseKB`), so
removing such a sentence removes the KB's own copy if it had one. A
`#$termOfUnit` sentence can be neither asserted nor removed: it belongs to
its function term and comes and goes with it.

- `cyc-assert` checks the sentence first. The checker runs in lenient mode, as
  the server does: a sentence is refused when an argument is provably disjoint
  with the type the predicate requires, not merely because the type cannot be
  shown. Bind `*wff-mode*` to `:strict` for the stricter test.
  `(why-not-wff-assert sentence mt)` gives the reasons for a refusal, and
  `(explanation-of-why-not-wff-assert sentence mt)` the same as a sentence
  to read.
- An assertion's direction is `:forward` for a fact and `:backward` for a rule
  unless you say otherwise. A forward rule fires at once on the facts already
  there, and again on each new fact.
- A conclusion made by a forward rule is filed in the most specific
  microtheory that can see all of its supports, and is withdrawn when one of
  them is removed.
- A new function term gets a NART, and the NART gets the result types of its
  function.
- Predicates that specialize a taxonomy predicate update the taxonomy:
  asserting `(#$coExtensional A B)` adds `#$genls` both ways.
- `(#$rewriteOf A B)` carries what is known of B over to A, as deduced
  facts, and makes the two equal for `#$equals`.
- `(#$trueRule TEMPLATE FORMULA)` makes the rules in FORMULA assertions.
- A test function given to a collection with `#$defnIff`,
  `#$defnSufficient` or `#$defnNecessary` decides at once which numbers,
  strings and lists are instances: after
  `(#$defnIff C (#$SubLQuoteFn integerp))`, `(#$isa 5 C)` is true and
  `(#$not (#$isa "a" C))` too. The function must be one Clyc has.
- `cyc-kill` removes a term, every assertion that mentions it, and every NART
  built from it. It also kills every term X for which the KB has
  `(#$termDependsOn X TERM)` or `(#$definingMt X TERM)`, as the server does,
  so killing a microtheory takes the terms defined in it.
- `(cyc-assert '(#$except (#$ist MT SENTENCE)) LOWER-MT)` switches an
  assertion of MT off in LOWER-MT and below: the fact is not found there, a
  rule does not fire, and what was concluded only from it goes too. Unassert
  the same sentence to switch it on again.
- `(#$pragmaticRequirement CONDITION (#$ist MT RULE))` makes CONDITION, which
  names RULE's variables as RULE does, a requirement for each use of RULE in a
  proof, backward or forward.
- A few sentences are acted on when asserted and not stored:
  `(#$assertionDirection S D)` changes the direction of the assertions with
  sentence S, and `(#$constantName C "name")` renames C.

### Kinds of rule

A rule need not be a plain `(#$implies <facts> <fact>)`.

- **Something exists.** A conclusion may say that a thing exists:

  ```lisp
  (cyc-assert '(#$implies (#$isa ?X #$Planet)
                 (#$thereExists ?Y (#$and (#$isa ?Y #$Star) (#$orbits ?X ?Y))))
              #$UniverseDataMt)
  ```

  Clyc makes a function for the unnamed thing, a constant called `SKF-` and
  ten digits (a skolem function), whose arguments are the rule's other
  variables, and stores the rule with `(SKF-... ?X)` in place of `?Y`. Asked
  with one rule step, `(#$orbits #$PlanetMars ?Y)` then answers
  `(SKF-... #$PlanetMars)`, and that term is a `#$Star`. A sentence with no
  other variable, `(#$thereExists ?Y (#$orbits #$PlanetMars ?Y))`, makes a
  function of no arguments and a fact about its one term. Unasserting the
  sentence removes the function, and so does killing a term the sentence
  mentions. The same sentence asserted twice makes one function; written
  with other variable names it makes a second.
- **A rule about what a thing is.** A backward rule that concludes
  `(#$isa ?X COL)` or `(#$genls ?C COL)` is not used by an ordinary
  question, at any depth, as on the OpenCyc server: membership is looked up,
  not derived. It is used when the question allows it,

  ```lisp
  (new-cyc-query '(#$isa ?X #$MyCollection) mt
                 '(:max-transformation-depth 1 :allow-hl-predicate-transformation? t))
  ```

  or when the collection is marked: `(#$collectionBackchainEncouraged COL)`
  for both predicates, `#$collectionIsaBackchainEncouraged` and
  `#$collectionGenlsBackchainEncouraged` for one. With
  `#$collectionBackchainRequired` (and its two forms) the rule is the only
  way: a stored `(#$isa D COL)` is then not found without a rule step. A
  forward rule needs none of this; its conclusions are stored. The same
  holds for a rule that concludes `(#$genlMt ?M MT)` (the query property
  is needed), and for the negations: `(#$not (#$isa A COL))` is proved by a
  rule that concludes it, or by a rule with `(#$isa ?X COL)` in its
  antecedent whose conclusion is known to be false.
- **One of several things.** `(#$implies A (#$or B C))` is used to prove B
  when C is known to be false, and C when B is.
- **A negation.** `(cyc-assert '(#$not (P a b)) mt)` stores a false fact,
  and `(#$not (P a b))` is then true when asked. Asserting `(P a b)`
  afterwards replaces it. A rule may conclude a negation,
  `(#$implies A (#$not B))`, and an ordinary rule is also read backwards:
  from `(#$implies A B)` and `(#$not B)`, `(#$not A)` follows with one rule
  step.
- **Both ways.** `(#$equiv A B)` is the two rules.
- **Exceptions.** A rule holds by default, and an exception takes cases out:

  ```lisp
  (cyc-assert '(#$exceptWhen (#$isa ?X #$DwarfPlanet) <the rule>) mt)
  (cyc-assert '(#$exceptFor #$PlanetMars <the rule>) mt)
  ```

  where `<the rule>` is the rule sentence as it was asserted, in the same
  microtheory and with the same variable names. `#$exceptFor` is for a rule
  with one variable. An answer the rule would give for an excepted case is
  dropped. Pass `:allow-abnormality-checking? nil` in the query properties
  to ignore exceptions.
- A forward rule whose conclusion says that something exists draws nothing,
  here or on the server: a term is not invented for each case.

### What the KB says about what it knows

A few predicates tell the engine how to treat a predicate or collection.

- `(#$completeExtentAsserted P)`, `(#$completeExtentEnumerable P)` and
  `(#$completeExtentDecidable P)` say that everything true of P can be
  found by looking. `(#$not (P a b))` is then true when `(P a b)` is not
  found: a closed world for that predicate. For `#$isa`, the same follows
  from `(#$completelyEnumerableCollection C)` or
  `(#$completelyDecidableCollection C)`. Only a sentence with nothing open
  is denied this way.
- `(#$backchainRequired P)` says that facts of P are to come from rules: a
  question about P gets no answer from stored facts, only from a rule step.
- `(#$backchainForbidden P)` says the opposite: no rule is used to prove P.

### Saying something about an assertion

Where a predicate takes an assertion as an argument, write the sentence in that place, with `#$ist` to name its microtheory (a bare sentence is looked up in the microtheory of the assert):

```lisp
(cyc-assert '(#$salientAssertions #$Dog (#$ist #$UniversalVocabularyMt (#$isa #$Dog #$BiologicalSpecies))) mt)
(cyc-assert '(#$comment (#$ist #$UniversalVocabularyMt (#$isa #$Dog #$BiologicalSpecies)) "Dogs are a species.") mt)
```

The fact is stored with the assertion itself as the argument and reads back with the `#$ist` form. The assert is refused when no such assertion is in the KB, and unasserting the sentence removes the facts about it. A question `(#$salientAssertions #$Dog ?A)` binds `?A` to the assertions.

### Writing a KB dump

`(dump-kb "/some/empty/directory/")` writes the running KB, changes included,
as a dump directory of the kind Clyc loads: the same CFASL files, with their
index files, that the OpenCyc dump has. It takes about 20 seconds and 300 MB
for the OpenCyc 4.0 KB, and Clyc starts from it in the same second as from
the original:

```sh
CLYC_KB=/some/empty/directory/ CLYC_JOURNAL=/some/new-journal.lisp tools/clyc.sh
```

The OpenCyc 4.0 server starts on such a dump too, and answers about what was
changed in Clyc (`tools/tests/dumpserver-test.sh`). The server reads about
twenty files that Clyc neither reads nor writes (language caches and the
like), so its `units/5022` directory has to hold those from the original
dump beside the files `dump-kb` wrote; the test shows how, with a directory
of links.

The directory must exist, its name must end in a slash, and it must not be
the directory the KB was loaded from, whose files are still being read. Start
from a dump with a new journal: the old one holds changes that the dump
already contains. Objects are renumbered in a dump (ids are dense there), so
an id noted before is not the id after; names and GUIDs stay.

### The journal

So that changes outlast the
session, `tools/clyc.sh` keeps a journal: each successful top-level change
is appended to `clyc-journal.lisp` as one form, and the file is replayed at
the next start. Every function that changes the KB is covered: the four
above, `cyc-rename`, `cyc-recreate`, `cyc-merge` (one entry for the whole
merge), `cyc-rewrite`, `cyc-remove-all-arguments`, `cyc-add-argument` and
`cyc-remove-argument` (the supports are written as sentences and found again
on replay), and the older `fi-` and `ke-` forms of assert, unassert, kill,
create and rename. The same is available from Lisp:

```lisp
(open-kb-journal "my-journal.lisp")     ; record from now on
(close-kb-journal)
(replay-kb-journal "my-journal.lisp")   ; => changes applied, changes failed
```

Only top-level calls are written. What a call causes (a NART, a forward
conclusion, the terms removed by a kill) happens again by itself on replay.
`tools/clyc.sh --no-journal` starts without it.

### Writing the KB out as text

```lisp
(export-kb-text "/path/to/kb.lisp")     ; => 1889841 written, 1 skipped
```

writes every assertion of the running KB, your changes included, as one
`ke-assert` form to a line: the sentence, the microtheory, the strength and
the direction. It takes about two minutes and makes a file of about 270 MB.
The file is a readable record of the KB and a way to carry it to another
program. Clyc does not start from it: reading 1.9 million forms back through
`ke-assert` would take hours, and the world and the journal do that job.

### The world

Replaying a long journal at every start would be slow, so the whole running
system can be saved as a world, as Cyc does: an SBCL image of about 700 MB
that holds the engine and the KB as it stands and starts in a few seconds.

```lisp
(save-world)        ; at the prompt of tools/clyc.sh: saves and exits
```

or `tools/clyc.sh --save-world` from the shell. The next start uses the world
and replays only the journal entries made after it was saved.

The world is a snapshot; the journal stays the record, and is never
shortened. Two things follow:

- A world holds the compiled code it was saved with. After a source change,
  `tools/clyc.sh --rebuild` discards it and replays the whole journal on the
  KB dump. Save a new world afterwards.
- KB content that has not been touched is still read on demand from the dump
  files, so a world needs the dump directory it was loaded from, unchanged.
- A world file that does not start (cut short by a full disk, overwritten) is
  set aside as `clyc-world.core.damaged`, with a line that says so, and Clyc
  starts from the KB dump and the whole journal: nothing is lost, because the
  journal is the record. Save a new world afterwards.

## The API servers

Every function and macro the API accepts is listed in
[`api-reference.md`](api-reference.md): 639 with typed argument lists, return
types and the original documentation, and 1,097 more by name. It is generated
from the running system with `(write-api-reference "docs/api-reference.md")`;
a name marked *not defined* there has no code in Clyc.

`tools/clyc.sh --api` starts both of Cyc's API servers, on Cyc's usual ports:
the text server on 3601 and the binary (CFASL) server on 3614. `--api=BASE`
moves them to BASE+1 and BASE+14. From Lisp, `(start-api-server)` and
`(start-cfasl-server)` do the same.

**Text.** A client sends one form and reads one line back: `200` and the
printed result, or `500` and an error message in quotes. A connection can
carry any number of requests. A function term (NART) in a result prints as
`#<(#$LiquidFn #$Water)>` and an assertion as
`#<AS:(#$isa #$PlanetMars #$Planet):#$UniverseDataMt>`, as Cyc prints them.

```
$ echo '(length (all-genls #$Dog #$EverythingPSC))' | nc 127.0.0.1 3601
200 113
```

**Binary.** This is the protocol of the OpenCyc Java client library
(`org.opencyc.api.CycAccess`), and the library from the OpenCyc 4.0 release
works against Clyc unchanged:

```java
CycAccess cyc = new CycAccess("127.0.0.1", 3600);
cyc.converseList("(new-cyc-query '(#$isa ?X #$GasGiant) #$EverythingPSC)");
cyc.isa(cyc.getKnownConstantByName("Dog"), cyc.getKnownConstantByName("Collection"));
```

`tools/tests/java-api-test.sh` runs fifteen such calls (queries, a NART, create,
assert, kill, an error, text beyond ASCII) and prints the same results against
Clyc as against the OpenCyc server for the twelve that were asked there.
Constants, NARTs, assertions and variables are sent in the form that server
sends them. Strings and characters beyond 7-bit ASCII travel as UTF-8 in both
directions, on both servers and in the browser, and the journal file is UTF-8
whatever the locale.

The client can end a request that is running: `SubLWorker.cancel()` and
`abort()` send `terminate-active-task-process`, which the OpenCyc 4.0 server
does not define. Clyc signals the engine's interrupt to the inferences of that
request, which halt at their next step (halt reason `:interrupt`), and the
client is told CANCELED or ABORTED. A request that runs no inference is not cut
short. `tools/tests/java-cancel-test.sh` cancels and aborts a sixty-second
question and makes eight more client calls that OpenCyc itself does not answer
(`JAVACANCEL 10 of 10`).

The client's own query method works too: `cyc.executeQuery("(#$isa ?X #$GasGiant)",
"UniverseDataMt", null, 30000)` and `DefaultInferenceWorkerSynch`, with
inference parameters, status and suspend reason. They ask through
`open-cyc-start-continuable-query` and get the inference's identifiers, its
answers and its status as partial results while the request runs;
`open-cyc-continue-query` runs such an inference further.
`tools/tests/java-query-test.sh` compares twelve such calls with the server's
results (12 of 12, with an inference run further twice and released). A result may hold keywords and floating-point numbers.

`tools/tests/java-access-test.sh` calls 185 `CycAccess` methods in turn, the
lookups (`getComment`, `getIsas`, `getAllGenls`, `getAllInstances`, `isa`,
`areDisjoint`, `getArg1Isas`, `getArity`, `getGeneratedPhrase`, `isQueryTrue`
and so on) and the changes (`makeCycConstant`, `createCollection`,
`createBinaryPredicate`, `createMicrotheory`, `assertIsa`, `assertGaf`,
`assertComment`, `unassertGaf`, `kill`), and compares each result with the
server's: 179 are the same. The other six are explanations that name a
different chain of links, one order of values, and a symbol value the
server refuses to give. `java-access2-test.sh` does the same for 91 more
calls (the less common lookups and the other create and assert helpers): 86
are the same; in the other five the server refuses or does nothing and Clyc
acts (`assertHLGaf`, `unassertMtContentsWithoutTranscript`).

The client library's own unit tests run against Clyc as well:
`tools/tests/java-unit-test.sh` compiles `org.opencyc.api.UnitTest` from the
OpenCyc release (32 test methods written by Cycorp for an OpenCyc server:
connections, leases, lookups, queries, asserts, the binary encoding of every
kind of object, and a long test that scripts the image in SubL with `define`,
`defmacro`, `clet`, `ccatch`, backquote and so on) and runs each method with
a time limit. The server passes 32. Clyc passed 31 until the server's rule
for `all-dependent-specs` was worked out (it is a search whose answer depends
on the order of the links, see `notes/tests.md`); the last one,
`testBinaryCycAccess3`, asks for `#$Fox` among the dependent specs of
`#$CanineAnimal`, which Clyc now gives.

`tools/tests/java-unit2-test.sh` runs five more of the library's test classes
(the object classes, the CycL parser, `NLFormat` and `CycLFormat`) with
JUnit. They connect to base port 3600 only, so the script starts Clyc there
and will not run while something else has port 3614. Clyc passes 57 of 58,
as the server does (the one failure is inside the client). These use
`cyclify-string`, `get-pretty-formatted-string`,
`opencyc-explanation-of-why-not-wff-assert` (the server's wording for
argument-type and arity violations), `generate-disambiguation-phrases` and
`find-cycl-object-by-compact-hl-external-id-string`.

`tools/tests/java-examples-test.sh` runs the library's own example program
(`APIExamples`: constants, function terms, asserting, synchronous and
asynchronous queries, inference parameters) against Clyc and compares what it
prints with the server's: all 59 lines agree. A query asked with
`:allow-indeterminate-results? nil` leaves out answers such as
`#$ThePrototypicalDog`, and `(with-precise-paraphrase-on ...)` gives a
function term the KB's own string ("apple" for `(#$FruitFn #$AppleTree)`).

Requests are read in package `CLYC`. Besides Lisp, the SubL forms `clet`,
`csetq`, `cdolist`, `pif`, `pwhen`, `cand`, `cor` and a few more are defined.
Only the functions the client library calls at connection time and those in
this guide have been tried; the library's many convenience methods each call
some Cyc function by name, and one that Clyc lacks comes back as an error.

A request is SubL, and where SubL and Lisp differ a request gets SubL's
meaning, checked against the OpenCyc server (tests `sublpos`, `sublsem`,
`utildirect`):

- Arguments by place where Lisp takes keywords: `(member X LIST #'equal)`,
  `(sort LIST #'< #'first)`, `(find X LIST #'eql #'first 0 2)`,
  `(remove-duplicates LIST #'equal)`, `(string-upcase S 2 4)`,
  `(parse-integer S 0 nil 16)`, `(make-hash-table 10 #'equal)`,
  `(make-string 3 #\a)`. Lisp's own keyword form is accepted too.
- No ratios and no single floats: `(/ 7 2)` is 3.5, `(/ 6 3)` is 2,
  `(expt 2 -1)` is 0.5, `(float 1)` is 1.0, `(sqrt 9)` is 3.
- `remove-duplicates` keeps the first of equal elements, and `union` puts
  what is new in its second list in front of the first.
- `(fboundp 'first)` is T, `putf` adds at the end, and `ccatch` gives the
  value thrown.

This holds for requests only. At the Lisp prompt, and in Clyc's own code, the
same names are Lisp's.

Two cautions:

- The servers evaluate whatever they are sent, as the Cyc API does, so anyone
  who can reach a port can run code as you. They therefore listen on
  127.0.0.1 only. `*tcp-server-bind-host*` changes that; do so only on a
  network you trust.
- Requests are evaluated one at a time, whichever client they come from. The
  Lisp prompt is outside that arrangement: do not change the KB at the prompt
  while API clients are working.

## The browser

`tools/clyc.sh --browser` (or `(start-browser-server)` at the prompt) serves
the KB as web pages at `http://localhost:3602/`; `--browser=BASE` puts it at
BASE+2. It is new code, not a port of Cyc's browser, which LarKC did not ship.

- **A term's page** (`/term?c=PlanetMars`, or `n=` and a number for a function
  term) shows its comment and its assertions grouped by the argument place the
  term fills and then by predicate, twelve to a group with a link to the rest.
  At the top is an index: each argument place with its predicates and their
  counts, each a link to its list further down.
  Every term on a page is a link, and each assertion has a "detail" link.
  A predicate or function also gets a table of its argument places: what an
  argument must be an instance of, a spec of, and the place's format, with
  the result types of a function.
- **A term's place in the hierarchy** (`/hier?c=Dog`, linked from the term's
  page): what is above it, nearest first, as a nested list with each term
  written out once, and what is directly below it. A collection is placed by
  `#$genls` (with what it is an instance of and its asserted instances), a
  predicate by `#$genlPreds`, a microtheory by `#$genlMt`.
- **Everything above or below a term** (`/all?c=Dog&what=genls`, or `specs`,
  `instances`, `isa`; linked from the hierarchy page): the whole list, worked
  out and not only what is asserted, two hundred to a page.
- **A microtheory to look from**: the box "Seen from microtheory" on a term's
  page (`/term?c=PlanetMars&mt=UniverseDataMt`) lists and counts only the
  assertions made in that microtheory or in one it sees.
- **A microtheory's page** (`/mt?c=UniverseDataMt`, linked from the term's
  page) lists the assertions made in it, a hundred to a page, with the
  microtheories it sees and is seen from. For `#$BaseKB` and
  `#$UniversalVocabularyMt`, which have no index of their own, the first page
  takes about five seconds.
- **An assertion's page** gives its microtheory, truth, strength and
  direction, says whether it was asserted or what it follows from, and lists
  what rests on it, with who asserted it and when, and the stored (HL) form
  where it differs. It links to the WFF check, to the same sentence in other
  microtheories and to the query and assert forms filled in with it. An
  asserted one has a form to change its sentence, microtheory, strength or
  direction (`cyc-edit`: the old one goes only if the new one is accepted), a
  button to reassert it and one to unassert it.
- **Find**, in the bar at the top, takes the start of a constant's name. An
  exact name goes straight to the term; otherwise you get the constants whose
  name starts with the text and those that contain it. Case does not count.
  First come the terms that have the text as an English name (`mars` finds
  `#$PlanetMars`): the strings the KB gives with `#$prettyString`,
  `#$nameString` and `#$termStrings`; the first such search takes five seconds.
- **Query** takes a sentence, a microtheory (EverythingPSC if left alone), a
  rule depth and a limit on the number of answers, and shows the answers as a
  table. With "show why" ticked each answer also lists what its proof rests
  on: assertions (linked) and facts worked out by the taxonomy or another
  module. A query is stopped after 60 seconds (`*browser-query-seconds*`).
  The answers can be saved as text (`&out=text`: tabs between the values, an
  answer a line) or as XML (`&out=xml`).
  Under "Inference parameters" are more of the settings of Cyc's query tool,
  each left to the engine's default unless chosen: time cutoff, proof depth,
  number of problems, productivity limit, engine mode, transitive closure
  mode, whether answers differ by bindings or by proof, answer language, and
  yes or no for new terms, the three kinds of predicate transformation,
  negation by failure, completeness meta-knowledge, abnormality checking and
  bindings to indeterminates.
- **Tools** (`/tools`, in the bar at the top) lists the pages below, after the
  tool list of Cyc's own browser:
  - **Alphabetical index** (`/alpha`, `/alpha?start=Dog`): every constant in
    order of name, two hundred to a page.
  - **Hierarchy browser** (`/hb?c=Dog`): what is above and below a term by any
    binary predicate (`#$genls`, `#$genlPreds` or `#$genlMt` if none is
    given), taken from the asserted facts, with either argument as the higher
    one, seen from one microtheory or from all, to a chosen height and depth
    and number of terms below, with the facts' microtheories and the terms'
    comments if wanted. The page `/hier` stays the quick view.
  - **Find assertion** (`/find`): the assertions that say exactly a sentence,
    in one microtheory or in any.
  - **WFF check** (`/wff`): whether a sentence could be asserted in a
    microtheory, and the reasons if not. Nothing is asserted.
  - **Index overlap** (`/overlap?t=Dog+Wolf`): the assertions that mention all
    of several terms.
  - **Compose KE text** (`/compose`): a batch of changes written in Cyc's KE
    Text format and carried out in order, with a table of what was done:

        Constant: Rex.
        In Mt: UniversalVocabularyMt.
        isa: Dog DomesticPet.
        comment: "Rex is a dog.".
        F: (likesAsFriend Rex Rex).

    An expression is `directive: objects` and ends with a period; names need
    no `#$`; a semicolon starts a comment. The reserved words are `Constant`,
    `In Mt`, `Default Mt`, `Truth Value` (`TV`), `Direction` (`D`), `F`,
    `Enter`, `Delete`, `Rename` and `Kill`; any other word before the colon is
    a predicate about the current constant, and each object after it makes
    one assertion. A fact is asserted forward and a rule backward; `isa`,
    `genls` and the other instances of `#$DefaultMonotonicPredicate`
    monotonic, the rest default. A name the KB does not know stops the whole
    text unless the box to make constants is ticked. From Lisp:
    `(ke-text-eval TEXT :create-constants? T :check-existing? T)`. The text is
    never given to the Lisp reader.
  - **Hypothesize** (`/hypothesize`): "what if this were true?" A constant
    `HYP-NAME-number` is made for each variable of a sentence and the sentence
    about them is asserted, a conjunction one conjunct at a time.
  - **Template-based entry** (`/toe`): a query without rules and a template;
    each answer's values go into the template, which gives a batch of
    asserts, unasserts, blasts or kills. The operations are shown first, each
    with a tick, and done only when confirmed.
  - **System** (`/system`): counts, running time, the journal file, the
    extensions that are on.
  - **Inference tree** (`/inference`, also linked from the query page's
    answers): the question is asked and what the engine made of it is listed:
    each problem (a set of literals to prove), its state, its proofs and the
    tactics tried on it with the module of each.
  - **Examine a sentence** (`/sentence`): for any sentence, its English,
    whether it is well formed, where it is asserted, and whether it is true
    (or how many answers it has) with one rule step.
  - **Display by date** (`/when?from=2010-07-21&to=2010-07-22`): the
    assertions or the constants (`kind=constants`) made between two days, by
    anyone or by one cyclist (`by=`), in order of time. For assertions it goes
    through all of them and takes about six seconds.
  - **Options** (`/options`): how many lines a page shows, how many
    assertions stand under each predicate of a term's page, and how long a
    query may take, whether each listed assertion is also shown in English,
    and the cyclist whose name changes carry, until Clyc is started again.
    With a cyclist set (a constant that is a cyclist, such as `Guest`) an
    assertion made through the browser is stamped with that name and the
    time, as `ke-assert` stamps one; the stamp is written to the journal
    (`:timestamp`) and comes back on replay. This is a name for the
    bookkeeping, not a login.
  - **History** (`/history`): the terms, assertions and sentences looked at
    since the browser started.
  The Find box completes a name while you type it (`/complete?q=`). A term's
  page also lists the assertions that mention it inside another term ("Other
  references"), says when and by whom it was created, and has an "ask" link
  beside each predicate, which puts `(pred Term ?B)` to every microtheory and
  so shows what is inferred too. Cyc's SubL interactor and its loading of
  transcript, partition and API files are left out on purpose: they would let
  a web page run Lisp or read files.
- **What a term has from what is above it** (`/inherited?c=Dog`, linked from
  the term's page; Cyc's "inferred index"): under "via" each collection above
  a collection (or predicate above a predicate, microtheory above a
  microtheory), that term's facts of the predicates that pass down the link,
  such as `#$disjointWith` and `#$requiredArg1Pred`. Which predicates do is
  read from the KB (`#$transitiveViaArgInverse`).
- **A term's assertion history** (`/chronology?c=Dog`, linked from its page):
  the assertions that mention it, the latest first, with date, time and who.
- **A microtheory's page** can show only its facts or only its rules
  (`&kind=gafs`, `&kind=rules`).
- **Reconsider**, on an assertion's page, has truth maintenance look at its
  arguments again and drop one that rests on what is no longer in the KB.
- The Change form on an assertion's page has a box for a **typo fix**: the
  new sentence may differ from the old in a string only, and the assertion
  keeps who asserted it and when.
- A rule's page has a form to **rename its variables**.
- **Assert meta**, on an assertion's page, opens the assert form with a
  sentence about the assertion, written `(#$comment (#$ist MT SENTENCE) "")`,
  to change into what is to be said. **Repropagate** runs forward inference
  from the assertion once more.
- **Blast**, on an assertion's page, removes the assertion with everything it
  rests on in its microtheory, asserted or deduced (`fi-blast`).
- **Applicable relations** (`/applicable?c=PlanetMars`, linked from a term's
  page): the relations the term could be an argument of, by argument place,
  with the collection each asks for and an "ask" link.
- **Justify** (`/justify?id=`, linked from a deduced assertion's page): the
  whole chain of what the assertion rests on, down to what was asserted.
- **Recreate** (linked from a constant's page, after a question): removes
  every assertion that mentions the constant and keeps the constant.
- The form that creates a constant can also say at once what it is an
  instance of and what it specializes.
- **Similar terms** (`/similarity?c=PlanetMars`, linked from a term's page):
  the terms that share the most of what it is asserted to be an instance or
  a spec of, with the shared collections.
- **The whole index** (`/index?c=Dog`, linked from a term's page): every way
  the term is indexed with the number of assertions at each level: as an
  argument of a fact by place, predicate and microtheory, as an argument of
  a function term, its extent as a predicate or function, the rules that
  mention it by kind, side, microtheory and direction, the rest, and the
  content when it is a microtheory. `&out=text` gives the same as lines of
  text. `tools/tests/browser-index-test.sh` compares these counts for 45
  terms with the OpenCyc 4.0 browser's (3,148 of 3,148).
  `tools/tests/browser-lq-test.sh` asks the 637 literal queries behind the
  server's "+" links for the same terms (`/lq`, 633 the same).
- **HL data** (`/describe?c=Dog`, linked from a term's page): the id, the
  GUID, the external id, the kind, the kind of index and the direct links by
  microtheory.
- **Diagnose** (`/diagnose?id=`, linked from an assertion's page): checks
  that the assertion has an argument, that what it rests on and what rests
  on it is still there, that it is well formed, and that it is found again
  from its sentence and under each term it mentions.
- An assertion's page lists what is **said about it** (the assertions that
  have it as an argument).
- **Documentation** (`/doc?c=Dog`, linked from a term's page): when and by
  whom the term was made, its Semantic Web names, its comments with the
  constants they name as links, and its English names.
- **Definition and facets** (`/facets?c=Dog`): the comment, what the term is
  an instance and a spec of with the microtheory of each, and for a
  collection its direct specs under each of its facets (`#$facets-Generic`),
  the specs under no facet, and its instances.
- **Create from a term**: a constant's page has links to create an instance
  of it (a collection), a spec of it (`#$genls`, `#$genlPreds` or `#$genlMt`
  by its kind) and a constant similar to it: a list of its asserted facts,
  those of its kind ticked, which are asserted again with the new name in
  place of the old. If the KB refuses the new term's first fact the constant
  is not kept.
- **Edit** has forms to assert and unassert a sentence, create a constant and
  kill one. They call the functions described under "Changing the KB", so the
  same checks apply and the changes go into the journal.

Write constants in forms as you do at the prompt, `#$Dog`. A name the KB does
not have is reported as an error; it is not created, as it would be at the
prompt.

The browser listens on 127.0.0.1 only, like the API servers. Two more checks
are there because any web page open in a browser on the same machine can send
requests to a local port:

- A request whose `Host` header is not `localhost`, `127.0.0.1` or `[::1]` is
  refused with 403.
- A request that changes the KB must be a POST and carry a token that is made
  when the server starts and appears only in the browser's own forms.

The text you type is read with `*read-eval*` off, so `#.` cannot run code.
Requests take the same lock as API requests, one at a time.

`tools/tests/browser-tools-ill-test.sh` sends the tool pages about twelve thousand requests that are not what they expect (none may be answered with an error inside Clyc or echo a script tag).
`tools/tests/browser-tools-test.sh` checks the tool pages and the assertion page's actions (205 checks, port 3722).
`tools/tests/browser-test.sh` starts a browser on port 3702, fetches each
kind of page, runs the edit forms against a scratch journal and prints a line
for each of its 47 checks.

The edit page (`/edit`) has forms to assert and unassert a sentence, to create,
kill and rename a constant, and to merge one constant into another. When the
KB does not accept a sentence the page lists why (what `why-not-wff` finds).
The Changes page (`/journal`) lists the entries of the open journal, newest
first (the last 300).

## English

`(generate-phrase x)` gives English for a term, a sentence or an assertion,
and `(generate-sentence x)` the same with a capital letter and a full stop:

```lisp
(generate-sentence '(#$isa #$PlanetMars #$Planet))        ; "Mars is a planet."
(generate-sentence '(#$bordersOn #$France #$Germany))     ; "France borders on Germany."
(generate-sentence '(#$implies (#$isa ?X #$Dog) (#$isa ?X #$Animal)))
                                                          ; "If X is a dog, then X is an animal."
(generate-phrase '(#$DayFn 3 (#$MonthFn #$March (#$YearFn 2001))))   ; "March 3, 2001"
```

It is new code. A term's name comes from the KB (`#$prettyString-Canonical`,
then `#$prettyString`, then the words of the constant's own name). A relation
with an English `#$genFormat` template in the KB uses it (56 predicates that
have facts); for the other 140 predicates that have facts, and for the 33
most used functions that have no string, Clyc has templates of its own in
`larkc-cycl/paraphrase-templates-clyc.lisp`:

```lisp
(generate-phrase '(#$broaderTerm #$Cylinder #$RoundObject))  ; "round thing is a broader term than cylinder"
(generate-phrase '(#$argIsa #$bordersOn 2 #$GeographicalRegion))
                       ; "argument 2 of `Borders On' must be an instance of `geographical region'"
(generate-phrase '(#$disjointWith #$Dog #$Cat))              ; "no dog is a cat"
(generate-phrase '(#$CityNamedFn "Kasulu" #$Tanzania))       ; "the city of Kasulu in Tanzania"
```

"a" or "an" goes by sound ("an hour", "a university", "an MRI") and a plural
by spelling rules; no verb is inflected, because the OpenCyc KB has no
lexicon. A relation with no template and no facts is written with its name
between its arguments ("France borders on Germany").
The browser shows this English on a term's and an assertion's page.
`tools/run-forms.sh tools/tests/paraphrase-clyc.lisp` checks 29 examples.

A constant alone is named exactly as the server names it: the KB's string
(of several, the one asserted last), and otherwise the words of its name,
in small letters for a collection (`#$UMLSignal` is "UML signal",
`#$movieDirector` "Movie Director"). `forms-test.sh genname` compares 734
of them. A sentence or a function term is not compared: the server's
English for those is poor ("#$isa holds of The Coordination Set Mars
planet"). Where the KB's string for a function has a gap, Clyc fills it:
`(#$FruitFn #$PearTree)` is "fruit of the pear tree".

### From English to CycL

`parse-english` reads a sentence of the kind `generate-phrase` writes. Every
template is tried the other way round, the words in each gap are looked up
as terms (a name, a number, a function term, a variable in capitals), and
the readings come back best first: the ones the KB already holds as a fact,
or when there is none the ones that pass the type check.

```lisp
(parse-english "Tanzania is a country.")          ; ((#$isa #$Tanzania #$Country))
(parse-english "no dog is a cat")                 ; ((#$disjointWith #$Dog #$Cat) ...)
(parse-english "if X is a dog, then X is a mammal")
                                  ; ((#$implies (#$isa ?X #$Dog) (#$isa ?X #$Mammal)) ...)
(parse-english "the city of Kasulu in Tanzania is a city")
                                  ; ((#$isa (#$CityNamedFn "Kasulu" #$Tanzania) #$City))
(parse-english "colorless green ideas sleep furiously")      ; NIL
(parse-english-term "hot dog")                    ; what a phrase may name
(ask-english "what is Mars?")     ; ("Mars is a planet" ...), and the CycL asked
(ask-english "is every dog a mammal?")            ; ("Yes")
(ask-english "which is a planet?")                ; ("Earth is a planet" ...)
```

A question word (what, who, which, something) becomes a variable, and
"is X a Y?", "what is a X?" and "is it true that ...?" are turned into the
statement. A few common wordings are read beside the ones `generate-phrase`
writes: "X is not a Y", "a dog is a mammal", "all dogs are mammals", "dogs
are mammals". This
is not a grammar of English: a sentence that follows no template is not
understood, and the OpenCyc server has no sentence parser to compare with.
Each sentence gets three seconds (`*english-seconds*`). The tables are made
from the KB at the first call (about seven seconds); after changing the KB
call `(english-forget-index)`. `tools/tests/english-test.sh` writes 430 KB
facts in English and reads them back (396 come back as the same fact) and
checks 41 sentences and questions written by hand.

From a string to terms, by the same strings:

```lisp
(denots-of-string "hot-dog")       ; (#$HotDog), and which predicates gave it
(get-pretty-string-canonical #$Dog)                 ; "dog"
(get-all-pretty-strings #$Dog)                      ; ("Dog" "Dogger" ... "dogs")
(denotation-mapper "Mars is a red planet")
;; (("Mars" . #$PlanetMars) ... ("is a" . #$isa) ("red" . #$RedColor) ... ("planet" . #$Planet))
```

`denots-of-string` ignores case, full stops and extra spaces, and takes a
hyphen before a letter as a space. `denotation-mapper` takes the longest
run of words that is a name, from each place in the string; its second
value lists the words that name nothing. These answer as the server does
(`forms-test.sh denots`, `denots2`). There is no parser: nothing turns an
English sentence into a CycL sentence.

## Beyond Cyc: the extensions

Everything above answers as the OpenCyc server does. Clyc also answers some
questions the server has no answer for. Each such addition belongs to a group
that can be switched on and off, so that the match with Cyc is never
disturbed: with every group off, Clyc is the port and nothing else.

| Group | What it adds | By default |
|---|---|---|
| `units` | conversion between units of length, mass, area, volume, speed, energy, power, force, pressure, frequency and angle; metric prefixes and `#$PerFn` worked out from the way the unit is written; temperature scales | on |
| `event-dates` | the order of events and other dated things, from their `#$startingDate`, `#$endingDate` and `#$dateOfEvent` facts | on |
| `qualitative` | relations of time that follow from other relations of time (if A is before B and B contains C, A is before C), and of place from relations of place | off: not finished |

```sh
tools/clyc.sh                              # the finished groups are on
tools/clyc.sh --no-extensions              # answer as Cyc does
tools/clyc.sh --extensions=units           # exactly these groups
tools/clyc.sh --extensions=all
```

At start-up a line says what is on: `;;; Clyc extensions: event-dates,units`.
In Lisp, `(clyc-extension-enabled? :units)` tests a group and
`(set-clyc-extensions "units,qualitative")` followed by
`(load-clyc-extension-facts)` turns groups on in a running system. A group
that has facts of its own (the unit conversions) has them in
`kb-extensions/GROUP.lisp`; they are loaded into the microtheory
`#$ClycExtensionsMt`, never written to the journal, and not loaded at all
when the group is off. A world remembers which groups' facts it holds; one
made with a group that is now off is discarded and built again.

`tools/run-forms.sh`, and so every test that compares with the server, runs
with all groups off and prints `;;; Clyc extensions: none`; set
`CLYC_EXTENSIONS=units` (or another list) to run a file of forms with groups
on.

### Units

```lisp
(new-cyc-query '(#$evaluate ?X (#$QuantityConversionFn #$Meter (#$Mile 1))) #$BaseKB)
;; => (((?X #$Meter 1609.344d0)))
(new-cyc-query '(#$evaluate ?X (#$QuantityConversionFn #$MetersPerSecond (#$KilometersPerHour 36))) #$BaseKB)
;; => (((?X #$MetersPerSecond 10.0d0)))
(new-cyc-query '(#$evaluate ?X (#$QuantityConversionFn (#$Milli #$Gram) (#$Kilogram 2))) #$BaseKB)
;; => (((?X (#$Milli #$Gram) 2000000)))
(new-cyc-query '(#$greaterThan (#$Mile 1) (#$Kilometer 1)) #$BaseKB)       ; true
(new-cyc-query '(#$evaluate ?X (#$PlusFn (#$Inch 6) (#$Foot-UnitOfMeasure 1))) #$BaseKB)
;; => (((?X #$Foot-UnitOfMeasure 1.5d0)))
(new-cyc-query '(#$evaluate ?X (#$QuantityConversionFn #$Gram (#$Meter 2))) #$BaseKB)
;; => NIL: unlike units are never converted
```

The factors are the legal definitions and are kept as exact fractions until
the result is printed. A temperature is a point on a scale and a difference
of temperature is an amount, and the two convert differently:

```lisp
(#$AbsoluteQuantityConversionFn #$DegreeFahrenheit (#$DegreeCelsius 100))  ; 212: the boiling point
(#$QuantityConversionFn #$DegreeFahrenheit (#$DegreeCelsius 100))          ; 180: a difference of 100 degrees
```

### Dates of events

`(#$dateOfEvent E D)` says that E lies within D, `(#$startingDate E D)` that
it starts in D, `(#$endingDate E D)` that it ends in D. From such facts the
time relations between two things are worked out as far as the dates force
them, and no further:

```lisp
;; Landing dated 1969, Launch dated 1981, Reunion dated 1981
(#$startsAfterEndingOf Launch Landing)          ; true
(#$not (#$temporallyIntersects Launch Landing)) ; true
(#$startsAfterEndingOf Launch Reunion)          ; no answer: both are of 1981
(#$not (#$startsAfterEndingOf Launch Reunion))  ; no answer either
```

The answer rests on the date facts, which `:return :bindings-and-supports`
shows, and changes when a date is withdrawn. Asking which events come after
another works in a conjunction that names the candidates:
`(#$and (#$isa ?X #$Event) (#$startsAfterEndingOf ?X Landing))`.

### Time relations from time relations

With the group `qualitative` on, a time relation between two things is also
found from the relations each has to other things, by narrowing a network of
Allen's thirteen interval relations: from `(#$startsAfterEndingOf B A)` and
`(#$temporallySubsumes B C)` it follows that `(#$startsAfterEndingOf C A)`,
and that `(#$not (#$temporallyIntersects C A))`. The same is done for place
with the eight relations of RCC-8: from `(#$spatiallySubsumes A B)` and
`(#$spatiallyDisjoint A C)` it follows that `(#$spatiallyDisjoint B C)`.
And for compass directions, read on a flat frame with two axes: north of
something that is east of a third is northeast of it. With the group on,
`#$southOf`, `#$westOf`, `#$southeastOf` and `#$southwestOf` are the converses
of `#$northOf`, `#$eastOf`, `#$northwestOf` and `#$northeastOf`, which OpenCyc
states in its comments but does not act on. One argument may be a variable:
`(#$startsAfterEndingOf ?X A)` gives the things the facts connect with A
that are known to start after it ends.

### Tables outside the KB (SKSI)

Group `:sksi`, off by default (`tools/clyc.sh --extensions=units,event-dates,sksi`
or `(set-clyc-extensions '(:units :event-dates :sksi))`). A table kept in a
CSV file, or in memory, answers questions as if its rows were assertions.
Cyc calls this SKSI; OpenCyc has the vocabulary for it and no code.

The short way, for a table whose rows are things with properties: one call
writes the description into the KB.

```lisp
(sksi-map-table "PeopleKS" :key "id" :content-mt #$PeopleMt
                :collection #$Person
                :columns '(("name" #$nameString) ("age" #$age #$YearsDuration)))
(sksi-register-source #$PeopleKS :driver :csv :file "/data/people.csv")
(sksi-activate-source #$PeopleKS)
(new-cyc-query '(#$age ?WHO (#$YearsDuration 44)) #$PeopleMt)
(new-cyc-query '(#$and (#$nameString ?WHO ?NAME) (#$age ?WHO (#$YearsDuration ?A))
                       (#$greaterThan ?A 40))
               #$PeopleMt)
```

(`#$PeopleMt` is a microtheory you make; the file has the columns `id`, `name`
and `age`.) Each row is the object `(#$SourceSchemaObjectFn #$PeopleKS #$PeopleKS-LS <id>)`
(or `(F <id>)` with `:object-function F`), an instance of the collection, and
each column listed gives `(PREDICATE <object> <value>)`, the value wrapped in
the function if one is named. `(sksi-source-problems #$PeopleKS)` says what is
wrong when nothing comes back (a column the table does not have, no content
microtheory); activating prints the same.

The long way is to assert the description yourself, which allows anything the
vocabulary can say: a source, a physical schema (the columns) and a logical
schema (what they mean):

```lisp
(cyc-assert '(#$isa #$PeopleKS #$StructuredKnowledgeSource) #$UniversalVocabularyMt)
(cyc-assert '(#$isa #$PeoplePS #$PhysicalSchema) #$UniversalVocabularyMt)
(cyc-assert '(#$isa #$PeopleLS #$LogicalSchema) #$UniversalVocabularyMt)
(cyc-assert '(#$physicalSchemaSourceMap #$PeoplePS #$PeopleKS) #$UniversalVocabularyMt)
(cyc-assert '(#$logicalSchemaSourceMap #$PeopleLS #$PeopleKS) #$UniversalVocabularyMt)
(cyc-assert '(#$contentMt #$PeopleKS #$PeopleMt) #$UniversalVocabularyMt)
;; the person of a row is (#$PersonNumberFn <column id>), the age is the column age
(cyc-assert '(#$fieldDecoding #$PeopleLS (#$TheLogicalFieldValueFn #$PeopleLS #$Person 1)
              #$PeoplePS (#$PersonNumberFn (#$ThePhysicalFieldValueFn #$PeoplePS "id")))
            #$UniversalVocabularyMt)
(cyc-assert '(#$fieldDecoding #$PeopleLS (#$TheLogicalFieldValueFn #$PeopleLS #$Integer 1)
              #$PeoplePS (#$ThePhysicalFieldValueFn #$PeoplePS "age"))
            #$UniversalVocabularyMt)
;; and every row says this
(cyc-assert '(#$meaningSentenceOfSchema #$PeopleLS
              (#$ageInYears (#$TheLogicalFieldValueFn #$PeopleLS #$Person 1)
                            (#$TheLogicalFieldValueFn #$PeopleLS #$Integer 1)))
            #$UniversalVocabularyMt)
```

(`#$PeopleKS`, `#$PersonNumberFn`, `#$ageInYears` and the rest are terms you make.)
One trap, Cyc's own: a decoding that wraps a column in a function whose
argument is typed, such as `(#$YearsDuration (#$ThePhysicalFieldValueFn
#$PeoplePS "age"))`, is refused as ill-formed until the KB knows the column's
term. Attach the rows first and call `(sksi-reify-physical-schema #$PeopleKS
:mt #$UniversalVocabularyMt)`, which asserts the columns, then assert such
decodings. (`sksi-map-table` does this itself.) Then
attach the rows and turn the source on:

```lisp
(sksi-register-source #$PeopleKS :driver :csv :file "/data/people.csv")
(sksi-activate-source #$PeopleKS)
(new-cyc-query '(#$ageInYears ?WHO 44) #$PeopleMt)
```

The first line of the file names the columns. A field not in quotes that is
written as a number is a number; every other field is a string; an empty
field says nothing. The file is read again when it changes.
`:driver :memory :columns '("id" "age") :rows '((1 44) (2 51))` takes the
rows from Lisp. `(#$sksiSourceQueryable #$PeopleKS)` can be asked in a query
(also `#$sksiSourceRegistered`, `#$sksiSourceActivated`,
`#$sksiSourceAccessible`). `(sksi-sources)` lists what is attached (the browser shows
the same on its page `/sources`),
`sksi-deactivate-source` and `sksi-unregister-source` take a source away.

A table of a database is a source too. Three kinds are built in:

```lisp
(sksi-register-source #$PeopleKS :driver :sqlite
  :file "/data/people.db" :table "people")
(sksi-register-source #$PeopleKS :driver :postgresql
  :host "localhost" :database "hr" :user "reader" :password "..." :table "people")
(sksi-register-source #$PeopleKS :driver :mysql      ; MySQL and MariaDB
  :host "localhost" :database "hr" :user "reader" :password "..." :table "people")
```

The connection is made when the source is registered, so a wrong name or
password shows there, and the column names are read from the table. Each
question becomes one `SELECT` with what the question fixes in its `WHERE`;
nothing else is ever sent, the session is set read only, and the SQLite file
is opened read only. `:port` defaults to 5432 and 3306; `:table` may be
`"schema.table"`. A `NULL` says nothing; a whole number is an integer however
the column stores it. More than 200,000 rows for one question
(`*sksi-max-rows*`) is an error. (Inside a query an error is not shown: the
answer is empty. Ask again with `*inference-debug?*` set to T to see it.)

The connection is not encrypted unless you ask: `:tls t` encrypts it and
checks the server's certificate against the authorities your machine trusts
(or those in `:tls-ca-file "ca.pem"`) and against the host's name;
`:tls :no-verify` encrypts without checking. It needs the OpenSSL library
(`libssl`) on the machine. Signing
in works by PostgreSQL's SCRAM-SHA-256 and MD5 and by MySQL's
`caching_sha2_password` and `mysql_native_password`, none of which sends the
password itself. A server that wants the password in the clear gets it only
on this machine or over `:tls t`, unless you pass `:allow-cleartext-password t`. The password
is kept in memory only: `save-world` closes the connections and drops the
passwords, so register a database source again after starting a world.
SQLite needs the library `libsqlite3` on the machine; it is loaded when the
first such source is registered.

Where a database is can also stand in the KB, in Cyc's own predicates
(`#$sqlProgramForSKS`, `#$serverOfSKS`, `#$userNameForSKS`,
`#$structuredKnowledgeSourceName`, `#$subKS-Direct` from a database to its
tables). `(sksi-kb-connection-spec #$PeopleKS)` shows what the KB says, and
`(sksi-register-source-from-kb #$PeopleKS :confirm-host "localhost" :password "...")`
connects with it; you repeat the host so that a fact someone else asserted
cannot send your password elsewhere. `(sksi-reify-physical-schema #$PeopleKS :mt MT)`
writes the table's columns into the KB as `#$PhysicalFieldFn` terms.

`(sksi-import-source #$PeopleKS #$PeopleSnapshotMt)` asserts what the source
says now into a microtheory: a copy that stays when the source is gone.

A column that holds dates is read with `(#$SKSIDateDecodeFn <column>
"YYYY-MM-DD")` as its decoding (or `"YYYY-MM-DD HH:MM:SS"` for a timestamp),
which gives `(#$DayFn 20 (#$MonthFn #$July (#$YearFn 1969)))`. In
`sksi-map-table` write the column as `("born" #$birthDate (#$SKSIDateDecodeFn
:value "YYYY-MM-DD"))`.

A column of codes is read through a mapping: assert `(#$usesMapping
(#$PhysicalFieldFn #$PeoplePS "sex") #$SexCodes)` and `(#$codeMapping
#$SexCodes "F" #$FemaleHuman)`, and the decoding of that column gives the
term, in answers and in questions.

A CSV or N-Triples file on a web server is a source as well:
`(sksi-register-source #$PeopleKS :driver :csv :url "https://example.org/people.csv")`.
It is fetched once, kept, and fetched again after `*sksi-web-refresh-seconds*`
(five minutes) or by `(sksi-refresh-source #$PeopleKS)`.

A SPARQL endpoint is a source of triples, with the same four columns as an
N-Triples file (`s`, `p`, `o`, `otype`), so one description serves both:

```lisp
(sksi-register-source #$TriplesKS :driver :sparql :url "https://example.org/sparql")
```

Each question becomes one `SELECT` over one triple pattern. An `https`
address is encrypted and its certificate checked; `:graph` names one graph,
`:user` and `:password` sign in by HTTP Basic.

A conjunction whose literals the tables of one database answer, with comparisons
among their values, is sent as one `SELECT`: `(#$and (#$ageInYears ?P ?A)
(#$residesIn ?P ?C) (#$greaterThan ?A 60))` is a self-join with `age > 60` in
its `WHERE`; for a SPARQL endpoint it is one query of several triple
patterns; over files and tables in memory the rows are joined in Lisp by
hashing, which keeps a join over a file of a hundred thousand rows to a
fraction of a second. This is done when the statement gives the whole answer (the KB
has no facts of those predicates and one source has them); otherwise the
literals are asked one by one.

Such a conjunction may also hold the other comparisons the KB says a source
can make: `#$different`, `#$laterThan`, `#$substring`,
`#$substring-CaseInsensitive`, `#$stringSubword`, `#$prefixSubstring`,
`#$suffixSubstring`, and the predicates the KB keeps for sources alone,
`#$sksiEquals`, `#$sksiDifferent`, `#$sksiEqualsAny` (the second argument a
`#$TheSet`), `#$sksiLaterThan` and `#$sksiLaterThanOrCooriginatingWith`.
These are not written into the statement; each row it returns is checked
here. The source-only ones mean nothing outside such a conjunction:
`(#$sksiEquals 3 3)` asked alone has no answer.

The rows can be asked for as they are, without their meaning:
`(#$fieldValue (#$ThePhysicalFieldValueFn PS "age") ?V)` gives the values of
a column, and `(#$rowInSourceClaims KS (#$and (#$fieldValue ... ?A)
(#$fieldValue ... ?B)))` the values of one row together. A logical schema
may be tied to the source directly (`#$logicalSchemaSourceMap`) or to its
physical schema (`#$logicalPhysicalSchemaMap`).
`(#$correspondingSKSIPredicate BASE SKSI-PRED LS)` lets questions on BASE be
answered by the schema's sentences of SKSI-PRED. For a database or a function
source, `(#$resultSetCardinality PS SELECT-SET WHERE-SET N)` tells the
planner how many rows a question that fixes the columns of WHERE-SET gives.

`(#$sksiModulesDoomedUnlessArgBound VALUE MEANING)`, with VALUE a logical
field value and MEANING the `#$meaningSentenceOfSchema` assertion, says that
the place of VALUE must be bound: a literal that leaves it open gets nothing
from the source, and in a conjunction it waits until another literal has
bound it.

A join asks a store for many rows and then for single ones among them; the
rows a store gave are therefore used again for narrower questions for ten
seconds (`*sksi-row-cache-seconds*`; 0 to see the store afresh each time).

For any other store a source can be a function of yours:

```lisp
(sksi-register-source #$PeopleKS :driver :function
  :columns '("id" "age")
  :fetch (lambda (constraints)          ; (("age" . 44)), or NIL for every row
           (my-database-rows            ; your code, with your database library
            (sksi-sql-select "people" '("id" "age") constraints))))
```

`sksi-sql-select` writes the statement (`SELECT "id", "age" FROM "people"
WHERE "age" = 44`), with names and strings quoted safely; with
`:parameters? t` it leaves `?` for the values and returns them apart.

A row can mean different things by what is in it. With a table of triples
(columns `s`, `p`, `o`), say that a row means `#$birthPlace` only when its
middle column says so:

```lisp
(cyc-assert '(#$conditionalMeaningSentenceOfSchema (#$TheSet #$TriplesLS)
              (#$equals (#$TheLogicalFieldValueFn #$TriplesLS #$CharacterString 1) "born")
              #$TriplesLS
              (#$birthPlace (#$TheLogicalFieldValueFn #$TriplesLS #$Person 1)
                            (#$TheLogicalFieldValueFn #$TriplesLS #$City 1)))
            #$UniversalVocabularyMt)
```

The condition may also be a sentence for the KB to answer, or an `#$and` of
several. RDF in the N-Triples form is read directly:
`(sksi-register-source #$TriplesKS :driver :ntriples :file "/data/facts.nt")`
gives the columns `s`, `p`, `o` and `otype` (`iri`, `bnode` or `literal`);
an IRI is its text, a literal its text, or a number when it is typed as one.

A source is seen only from its content microtheory and those below it. A
decoding may use an evaluatable function (`(#$PlusFn <column> 1)`). Questions
join tables with each other and with facts in the KB. Rows are attached from
Lisp only: nothing asserted in the KB, and nothing sent to the API servers
or the browser, makes Clyc open a file or a connection. `(#$sksiSentence (#$ageInYears ?WHO ?AGE))` gives
only what a source says, leaving out facts asserted in the KB;
`(#$sourceSentence #$PeopleKS ...)` asks one source, `(#$kbSentence ...)` and
`(#$sourceSentence #$TheCurrentCycKB ...)` the KB alone, and
`(#$sksiUnknownSentence (#$thereExists ?AGE (#$ageInYears #$Fred ?AGE)))` is
true when the sources could say it and do not. Say that a source knows the
whole of a predicate with `(#$schemaCompleteExtentKnown #$PeopleLS
#$ageInYears)`, and `(#$not (#$ageInYears #$Fred 44))` is answered. Not there:
web pages read by a parsing program, writing to a source,
`#$fieldEncoding`.

## Checking Clyc against the server

The OpenCyc 4.0 server is the reference. `tools/tests/` holds the tests, each
with the server's results saved beside it, so that a test runs without the
server. `tools/tests/run-all.sh` runs them all and prints a line for each. It
builds Clyc once and runs every test on that saved image; one group
(`run-all.sh quick`, `answers`, `forms`, `steps`, `scen`, `misc`) takes from a
minute to about twenty, all of them about an hour.

There are three kinds.

**Query sets** compare whole answers, in any order. `answers-test.sh NAME`
asks each sentence in `NAME-queries.txt` (in `#$EverythingPSC`, with the query
properties in `NAME-props.txt` if there is one) and prints the ones whose
answers differ from `NAME-server.txt`.

| Name | What it covers | Same as the server |
| --- | --- | --- |
| `basic` | 95 queries: literals, conjunctions, negation, disjunction, arithmetic, meta-sentences, function terms | 93 |
| `fnvar` | 36 queries with a variable inside a function term | 32 |
| `equals` | 34 questions with `#$equals` and `#$different`, most about terms a `#$rewriteOf` assertion makes equal | 33 |
| `negisa` | 30 negated `#$isa` questions about numbers, strings and lists | 29 |
| `reflexive` | 36 questions about reflexive predicates, with one, both or no arguments given | 32 |
| `timepreds` | 175 questions: 25 time relations between pairs of calendar dates | 175 |
| `timepreds2` | 33 more: negated time relations, decades, centuries, quarters, intervals made from two dates or open at one end, joins | 33 |
| `setfns` | 44 questions with sets and predicates given by a condition: `#$elementOf` with `#$TheSet` and `#$TheSetOf`, `#$Kappa`, `#$Lambda`, the collection functions, `#$extentCardinality`, `#$subsetOf` | 43 |
| `wide` | 358 questions made from facts spread evenly over the KB (every 331st assertion, up to 14 for a predicate), each asked with either argument open | 358 |
| `wide2` | 178 more of the same kind, from a second sample of the KB | 178 |
| `collfns` | 30 questions with collections given by a condition or a function: `#$TheCollectionOf` (instances, checks, negation, `#$genls`, `#$extentCardinality`) and the `#$SubcollectionOfWithRelation...Fn` family | 27 |
| `pairs` | 119 two-literal chains made from pairs of facts that share a term, and 20 of their single literals | 137 |
| `pairs2` | A second sample of 110 chains, some starting from `#$isa`, and 23 single literals and six probe joins | 133 |
| `tvap` | 63 questions with a general collection given to predicates that inherit along `#$genls` (`#$arg1Isa`, `#$resultGenl`, `#$argIsa` and others) | 63 |
| `ternary` | 58 questions from facts of 29 predicates with three or four arguments, one and two places open | 58 |
| `negs` | 146 negated questions: sampled facts with an argument taken from another fact of the same predicate, or the arguments swapped | 146 |
| `wrules` | 89 of the `wide2` questions asked with one rule step | 89 |
| `prules` | 78 questions with one rule step: two-literal chains and their single literals | 77 |
| `modinc` | 37 example questions of inference modules whose own functions were stripped (the examples in `docs/hl-module-status.md` whose terms the KB has) | 35 |
| `disjoint` | 24 questions with `#$disjointWith`: one argument open, both given, negated, in a conjunction | 24 |
| `sentarg` | 44 questions with a compound sentence under `#$ist`, `#$knownSentence`, `#$unknownSentence` and `#$consistent`, and counting quantifiers | 42 |
| `forall` | 28 universal and conditional sentences, answered by supposing | 22 |
| `ruleq` | 6 queries with rules, depth 1 | 5 |
| `typing` | 24 questions on whether a number, string, list, quantity or date is an instance of a collection | 24 |
| `evaluate` | 250 evaluations: numbers, quantities, dates, strings, lists, sets | 246 |
| `evaluate2` | 123 more: unit conversion, rounding, scientific notation, URL and HTML strings, sorting, mapping a function over a list, chains through a hierarchy, small equation solvers | 123 |
| `evaluate3` | 43 more: English suffixes (`#$EnglishSuffixationFn`), HTML tags, integer sequences, the OpenCyc URI of a term | 43 |
| `evaluate4` | 21 more: the first or last month or day of a date (`#$IntervalStartedByFirstSubintervalOfTypeFn`), the year, month, day, decade or century N after or before one (`#$NthMetricallySucceedingTimeIntervalOfTypeFn`) | 21 |
| `defns` | 52 membership questions answered by a test function: integer ranges, strings and lists of a given length, lists and sets of a given type, days of the week, quantities | 35 |
| `modules` | 160 queries on predicates about terms, formulas and assertions, transitive predicates, spec-predicate lookups | 157 |
| `lookup` | 181 queries: one asserted fact from each of 92 binary predicates, asked with each argument open | 181 |
| `rules1` | the same 181 with rules, depth 1 | 181 |
| `rules2` | the same 181 with rules, depth 2 | 180 |
| `joins` | 181 two-literal conjunctions built from the same facts | 100 (the 81 others are joins with a wide-open literal such as `(#$comment ?X ?C)`, which the server gives up and Clyc answers; with that difference switched off, 181) |
| `triples` | 130 three-literal conjunctions: 70 chains and 60 with one shared variable | 113 |
| `mtrules` | 102 `(#$ist MT ...)` questions in 62 microtheories, with one rule step | 100 |
| `negjoins` | 120 joins of a literal with `#$unknownSentence`, `#$not` or `#$different` of a second one | 117 |
| `exjoins` | 120 joins with `#$thereExists` inside or around the conjunction | 115 |
| `metapreds` | 198 questions about assertions as objects and other predicates answered by code (`#$assertionMt`, `#$assertionArguments`, `#$deductionSupports`, `#$denotes`, `#$exactlyAssertedSentence`, `#$equalSymbols` and others) | 194 |
| `evalpreds` | 46 questions for evaluatable predicates no other set asks (indexicals, `#$mtVisible`, `#$differentSymbols`, `#$stringPrecedes`, `#$quantitySubsumes` and others) | 45 |
| `istopen` | 18 questions: `(#$ist ?MT ...)` for sentences answered from the hierarchies, and `#$elementOf` a set given by a condition | 18 |
| `quoted` | 22 questions about `#$quotedIsa` and lookups by predicate alone | 22 |
| `fcp` | 49 questions about predicates that a function corresponds to (`#$functionCorrespondingPredicate`: `#$territoryOf`, `#$correspondingAIS`, `#$radius`), asked about existing function terms | 49 |
| `notadm` | 19 sentences that are not admitted (a hierarchy predicate with an argument of the wrong kind), negated and inside `#$admittedSentence` | 36 of 38 |

In the `defns` set the 17 that differ are the server's mistakes: it says 5
is not an instance of `(#$IntegerFromToFn 0 10)` and "abc" not of
`(#$StringOfLengthFn 3)`, and that a list of three is an instance of
`(#$ListOfLengthFn 2)`. Clyc follows the definitions.

Some evaluation functions give nothing on the server although the KB's
comment says plainly what they are for; Clyc's versions follow the comment,
and those cases are kept out of `evaluate2`: `#$HexStringToIntegerFn`,
`#$SortFn`, `#$ExtremeMemberFn` and the `#$MapFunctionOver...` functions with
`#$SquaredFn`, the case-insensitive prefix and suffix tests, and
`#$TimeElapsedEncodeStringFn` with a template such as "HH:MM:SS" or "MMSS".
Unit conversion (`#$QuantityConversionFn`) uses the KB's
`#$unitMultiplicationFactor` assertions, and OpenCyc has them for durations
and percent only, so lengths and weights do not convert on either system.

`forms-test.sh mts` asks 179 questions each in the microtheory of the fact it
was made from, where every other set asks across all microtheories; 176 give
the server's number of answers. `tools/tests/sweep.sh` needs no server: it
takes up to six facts of each predicate, asks each in its own microtheory
with every argument open in turn, and lists the questions whose asserted
answer does not come back. 30 of 1,102 do not, for reasons the server
shares (the cost limit; `#$disjointWith` with an open argument, which lists
only the most general disjoint collections) or because the fact itself
contains variables. It
then asks about 700 stored facts as closed questions; all but two are true.
Run it after changing anything in indexing or lookup.
`tools/tests/browser-sweep.sh` fetches the browser's pages for 1,420 terms
and assertions spread over the KB and reports any that fail; none do.

`tools/tests/roundtrip.sh` is the same idea for changes: it removes and
asserts again up to three facts of each predicate and checks every step.
194 of 221 come through unchanged; 25 more come through with a different
number of assertions afterwards, because the forward conclusions drawn
again are not always the ones the KB held; and two are facts asserted in
two microtheories. Run it after changing anything in the type checker, the
canonicalizer or truth maintenance.

`tools/tests/refind.sh` changes nothing: it takes every 97th assertion of
the KB, about 19,500, and looks each up by its own formula in its own
microtheory. All but 8 are found.

`tools/tests/joins-sweep.sh` makes about 155 two-part questions from pairs
of stored facts that share a term, `(P a c)` and `(Q c b)` giving
`(#$and (P a ?X) (Q ?X b))`, and checks that `c` is among the answers. 151
pass; the other four behave as on the server.

`tools/tests/api-sweep.sh` calls about fifty of the common accessors on 900
terms and the English generator on 560 assertions, and reports any call that
signals an error; none does.

`tools/tests/clone.sh` copies about sixty terms of many kinds: it makes a
new constant, asserts of it every fact asserted of the original, and then
kills it. All 809 facts are accepted, none fails, and every copy is
removed without trace. The 17 refused are facts that use the copy as a
collection or inside a function term before the fact that makes that well
formed has been asserted. It also checks that the facts the KB had deduced
about the original (by forward rules and hooks) come out for the copy: 81
of 89 do.

`tools/tests/rules-sweep.sh` takes every fourth rule of the KB, finds one
case in which its antecedent holds, and asks the consequent for that case
with one rule step allowed, in the rule's own microtheory. Of 188 rules, 60
prove their conclusion, 8 do not (most have the direction `:code`, which
backward inference does not use), none reaches missing code, and
for 119 no case was found (four of those have `#$termOfUnit` antecedents
that wait for each other, which the server cannot ask either).

`tools/tests/logic-sweep.sh` takes 300 stored facts and asks each inside
thirteen logical forms (negated, doubly negated, under `#$thereExists`, in
an `#$and` and an `#$or`, under `#$knownSentence`, `#$unknownSentence`,
`#$assertedSentence` and `#$ist`, and joined with `#$equals` and
`#$different`). 3,898 of the 3,900 questions give the answer they must; the
other two come from a contradiction in the KB itself.

`tools/tests/forward-sweep.sh` checks forward inference against the KB's
own records. Each conclusion the KB has drawn is stored with the rule and
facts it came from; for each of the 63 forward rules with such a record the
script removes one of the facts, asserts it again and looks for the
conclusion. 61 conclusions are drawn again, 26 never leave because something
else also supports them, and 8 do not come back, for reasons the server
shares (three of the facts are in `#$LogicalTruthMt`, which takes no
assertions).

`tools/tests/fnrules.sh` asserts two rules with a function term that has a
variable in it and asks them closed, open and chained.

Five checks compare what Clyc keeps beside the assertions with the
assertions themselves. A KB dump carries, besides the facts, tables worked
out from them, and the OpenCyc server trusts those tables when it loads a
dump, so Clyc has to keep each one true through every change. Each check
builds the table again from the facts and compares, first on the KB as
loaded (there the table is the server's own work, so agreement shows that
Clyc computes what Cyc does) and then after each of a run of asserts,
unasserts and kills:

- `tools/tests/sbhlcache-test.sh`: which terms are instances or specs of
  the cached collections and predicates (95,373 questions);
- `tools/tests/sbhlgraph-test.sh`: the taxonomy links (77,320 comparisons);
- `tools/tests/somewhere-test.sh`: for some 190 predicates, the terms that
  have a fact with the predicate (3,840 sets);
- `tools/tests/atcache-test.sh`: the argument types of every relation
  (416,427 entries);
- `tools/tests/kbcaches-test.sh`: arities, the set of rules, definitions,
  and `#$isa` facts about things that are not terms (146,169 entries).

All five report no difference. `tools/tests/dumpserver-test.sh` is the
check from the other side: it starts the OpenCyc server on a dump Clyc
wrote and compares its answers with Clyc's.

`tools/tests/module-sweep.sh` asks each of the 105 predicates that are
answered by code of their own about forty generic questions, many of them
ill-formed on purpose (a string where a sentence is wanted, a number where a
microtheory is), and reports any that fail with an error instead of simply
having no answer. All 3,842 now end normally.

`tools/tests/journal-test.sh` checks that changes outlast a session. It makes
341 changes of every kind with the journal on, replays the journal in a fresh
image and compares the two KBs assertion by assertion; then it saves a world
half-way and starts from it with the whole journal. All three KBs come out
the same. It uses its own journal and world files, not yours.

`tools/tests/logic2-sweep.sh` is a second set of 26 forms (implications,
`#$equiv`, `#$xor`, `#$forAll`, counting quantifiers, nested connectives) over
261 facts; 6,768 of 6,786 give the expected answer and none fails.

`tools/tests/ruleassert-sweep.sh` asserts about thirty shapes of rule (plain
and forward, negated on either side, with an existential, a function term, a
variable predicate, `#$ist`, `#$equiv`, `#$exceptWhen` and others) for 69
pairs of predicates, asks the conclusion with one rule step and removes the
rule: 2,208 tried, 651 accepted, none fails with an error and nothing is left
behind.

`tools/tests/eval-sweep.sh` does the same for the 249 functions that are
evaluated by code, applying each to fifteen kinds of argument (7,938 calls,
none fails with an error), and `tools/tests/assert-sweep.sh` for assertions:
about 45 generic and ill-typed sentences for each of 98 predicates are
asserted and, when accepted, removed again. A sentence may be refused; none
may fail with an error or be left behind.

**Sweeps over the whole KB** are query and form sets made by program, one
question for every predicate or function, built from its declared argument
types with a filler of each type. They show which predicates one system works
out and the other does not, and where the type checkers part.

| Names | What is asked | Same as the server |
| --- | --- | --- |
| `nofacts1` to `nofacts3`, `unary`, `tern1` to `tern3`, `quat1`, `quat2`, `valpreds` | every predicate with a typed argument, open in one place, without rules | 14,307 of 14,321 for the first three; 99.9% of about 43,000 in all |
| `binpos1`, `binpos2` | a closed, well-typed sentence for every binary predicate | 7,479 of 7,485 |
| `binneg1`, `binneg2` | the same sentences negated | 7,373 of 7,485 (the rest are negations Clyc proves from `#$negationInverse` and the server does not) |
| `wffbin1` to `wffbin3`, `wffmore1`, `wffmore2` | `el-wff?` of those sentences in two microtheories, and of sentences for the predicates of other arities | 10,433 of 10,438 |
| `binadm1`, `binadm2`, `binarg1` to `binarg3` | `#$admittedSentence` and `#$admittedArgument` for both places of every binary predicate | 22,362 of 22,425 |
| `teradm` | `#$admittedSentence` for stored sentences of predicates with three to five places, each argument replaced in turn | 580 of 580 |
| `varadm` | scenario: `#$admittedArgument` and `#$admittedSentence` on newly made relations of variable arity | 31 of 31 |
| `admcol`, `admcol2`, `admcol3`, `admcol4`, `admcol5` | `#$admittedArgument` on relations of variable arity, at places past the sixth, with `#$argsIsa` and at `#$argGenl` places | 2,086 of 2,086 |
| `rule1cnt`, `rule1cnt2`, `rule1cnt3`, `rule1cnt4` | answer counts of questions with one rule step, for random terms, collections, predicates, functions and stored facts | 605 of 605 |
| `djcnt` | the number of `(#$disjointWith C ?X)` answers for 60 random collections | 60 of 60 |
| `mtcnt` | answer counts of open questions asked in 110 random microtheories | 549 of 549 |
| `natcnt` | answer counts of questions about function terms, stored and newly reified, of 60 random functions | 598 of 598 |
| `rule2cnt` | answer counts and halt reasons of questions with two rule steps, from random stored facts | 115 of 115 |
| `reflq` | reflexive answers of 16 reflexive predicates and the quantity-bound predicates | 141 of 141 |
| `closed1` | closed questions with one rule step: altered stored facts, asked positively, negatively and as unknown | 278 of 278 |
| `istcnt` | `#$ist` questions over random facts of 80 microtheories | 477 of 477 |
| `quantcnt` | questions with `#$thereExists`, disjunctions, `#$unknownSentence`, `#$different` and negated parts over random stored facts | 486 of 486 |
| `litcnt` | questions over facts with a number or string argument | 204 of 204 |
| `nartarg` | questions over stored facts that have a function term as an argument | 366 of 366 |
| `gpcnt` | answers inherited from the predicates below the one asked (`#$genlPreds`, `#$genlInverse`) | 189 of 189 |
| `terncnt` | open questions over three-argument facts | 112 of 112 |
| `widecnt` | `#$broaderTerm` for random terms, open and closed, with and without a rule step | 301 of 301 |
| `join1cnt` | joins of two literals with one rule step, from random stored facts | 175 of 175 |
| `metacnt` | meta questions (`#$assertedSentence`, `#$ist-Asserted`, `#$assertedTermSentences` and others) over random stored facts | 598 of 598 |
| `codecnt` | thirteen questions on each stored fact of direction `:code` | 481 of 481 |
| `eqcnt` | equality questions for random terms and for pairs a `#$rewriteOf` fact joins | 720 of 720 |
| `negcnt` | negations over random stored facts, at depth 0 and 1 and by failure | 629 of 629 |
| `nbfcnt` | `:negation-by-failure?` over the hierarchy predicates | 1031 of 1031 |
| `numcnt` | comparisons and arithmetic joined to stored facts with a number or `(F n)` value | 568 of 568 |
| `setcnt` | set questions (`#$TheSetOf`, `#$elementOf`, `#$subsetOf`, cardinality) over random stored facts | 720 of 720 |
| `strcnt` | the string functions and predicates in queries | 1,443 of 1,443 |
| `lstcnt` | the list and set functions and predicates in queries | 1,705 of 1,705 |
| `datecnt` | the date functions and temporal predicates in queries | 1,806 of 1,806 |
| `mathcnt` | the numeric functions and comparisons in queries, with random numbers and quantities | 3,507 of 3,507 |
| `fncnt` | 70 more evaluatable relations in queries (formula functions, aggregates over a set, trigonometry, conversions, string forms) | 2,717 of 2,717 |
| `wffcnt` | 46 kinds of broken question (arity, types, terms in sentence places), answers and halt reason | 2,530 of 2,530 |
| `logcnt` | 41 shapes of nested connectives and quantifiers over stored facts, answers and halt reason | 1,582 of 1,582 |
| `listcnt` | answer counts of listing questions (`#$nearestIsa`, `#$nearestGenls`, `#$quotedIsa`, `#$coExtensional`, `#$typeGenls`, `#$nearestCommonSpecs` and others) for 30 random terms and 30 random collections | 540 of 540 |
| `ruled1`, `ruled1b` | the 184 predicates that rules conclude, at depth 1 | 1,103 of 1,156; with whole answer sets 37 of 44 |
| `fnisa1`, `fngenls1` | the types and genls of a term of every function with typed arguments | 4,969 of 4,986 |
| `termq1` to `termq3` | eleven taxonomy questions about 580 terms drawn at random, whole answer sets | 6,380 of 6,380 |
| `mtsweep1` to `mtsweep3` | 1,500 stored facts drawn at random, each asked in its own microtheory, in `#$BaseKB`, in another microtheory, by `#$ist-Asserted` and by `#$ist` | 1,496 of 1,500 (the four: `#$ist-Asserted` of a `#$disjointWith` fact given in the other order, which only Clyc finds) |
| `colq1` to `colq3` | eight questions about each of 420 collections drawn at random (instances, specs, the predicates and functions typed with it), whole answer sets | 3,356 of 3,360 (the four are sets cut at the limit of 3,000) |

`assertcount-test.sh NAME` asserts each sentence of `NAME-sentences.txt`,
unasserts it, and compares what each call returned and how many assertions
the KB gained and kept. That checks the type check of an assert, the
`#$afterAdding` hooks and the KB's own forward rules together. `asrtsweep1`
to `asrtsweep14` and `asrtmore1` to `asrtmore4` (a sentence for every
predicate, 10,441 in all): 10,433 the same; `hookfam2` and `hookfam3` (the predicates that hand
their facts on to `#$isa` or `#$genls`): 19 of 19 and 178 of 178; `evalasrt`
(evaluatable predicates): 45 of 45. `isasweep1` to `isasweep3` and `genlsweep1`
make a bare individual, collection or predicate an instance, or a kind, of
some 600 collections in turn: 2,450 of 2,450.

`killcount-test.sh NAME` kills each term of `NAME-terms.txt` in turn and
compares what each kill took away: the changes in the numbers of assertions,
constants, function terms and deductions. `killsweep1` (400 terms drawn at
random): 400 of 400. `killsweep2` (150 heavily used terms, which take 79,468
assertions and 2,689 function terms with them): 146 of 150; in the four the
number of deductions removed differs.

`countforms-test.sh NAME` does the same for any form, one to a line in
`NAME-cforms.txt`. `unasrt1` unasserts 500 stored facts of the hierarchy and
argument-type predicates drawn at random and `unasrt2` 500 of all other
predicates: 500 of 500 each (the same return value, and the same numbers of
assertions and deductions gone: 881 assertions and 157 deductions in all).
`unrule1` unasserts 251 forward rules (140,147 assertions and 188,327
deductions withdrawn) and `unrule2` 300 backward rules: 251 of 251 and 300 of
300. When a line differs, `iddiff.sh NAME N` replays the first N-1 forms on
both systems and shows exactly which assertions and deductions the Nth
removes on one and not on the other.
`asrtsbhl1` asserts 400 new `#$isa` and `#$genls` facts between existing
terms: 400 of 400. `asrtsbhl2` asserts 600 random new facts of the other
structural predicates (`#$genlPreds`, `#$genlMt`, `#$disjointWith`,
`#$negationPreds`, `#$genlInverse`, argument types, `#$resultIsa`,
`#$resultGenl`): 600 of 600. `editsweep1` renames 150 terms,
recreates 100 and kills 150 function terms: 400 of 400. `fwdrule1` asserts 200
random forward rules between existing predicates: 200 of 200; `fwdrule2` does
it again from 76 source predicates: 197 of 200. Eight small tests on new terms
hold what that sweep showed about forward rules (`fwdcode2` 43 of 43, `fwdcode3`
72 of 72, `fwdcode4` 45 of 45, `fwdcode6` 31 of 31, `fwdcode7` 41 of 41,
`fwdcode8` 47 of 47, `fwdcode9` 52 of 52, `fwdcode10` 44 of 44): which facts trigger a rule (not one
of direction `:code` or `:backward`), conclusions into a predicate that quotes
its arguments, and conclusions that are already true in a more general
microtheory (they are stored all the same), and what is carried over a
`#$rewriteOf` link (rules as well as facts; after the link is there, only what
is asserted, not what a forward rule concludes). `genlcyc2` (103 of 103) holds when
a `#$genls` is refused: when a spec of the first collection is disjoint with
the second, not when it merely closes a cycle. The forms test
`qtype` asks every one of the 88 quoted argument types of the KB with ten
kinds of term: 173 of 176; `defnfns` calls each of the 61 functions that decide
those types on 23 kinds of object: 60 of 61. `defnall` does the same for all 137
deciding functions the KB names that both systems have, on 48 kinds of object:
133 of 137. `apipred` does it for 101 one-argument predicates of the API: 95 of
101. `apifort` calls 104 one-argument accessors of the API (`min-isa`,
`all-genls`, `arity`, the index counts) on 16 terms: 1607 of 1664. `apipair` calls
62 two-argument ones (`genl?`, `isa?`, `disjoint-with?`, the `why-` functions,
`pred-values`) on pairs: 562 of 590; `apigt` the 15 transitive-predicate
functions (`gt-all-superiors` and the like): 171 of 180. `apiobj` calls 53
accessors of stored assertions, deductions and constants found by id: 858 of
858. `openwff` asks whether sentences with a function term that holds a
variable are well formed (50 of 50; such a term is judged by its function's
result types), `openwff2` what `why-not-wff` reports for them (18 of 26), and
`hlpred` the open questions of the predicates that only their own modules
answer, such as `(#$conceptuallyRelated ?X ?Y)` (57 of 57). `mergesweep1` merges 200 pairs of like terms: 189 of 200 (`mergesweep2`, 200 more: 190; `mergesweep3`, 127 of ordinary terms: 126),
the open ground of this kind (`notes/kb-editing.md`, last section).

**The API set**, `forms-test.sh api`, evaluates the 92 forms in
`api-forms.txt` on Clyc and compares each value with `api-server.txt`: the
plain accessors a client program calls, such as `(comment #$Dog)`,
`(min-isa #$PlanetMars)`, `(genls #$GasGiant)`, `(arg1-isa #$isa)` and
`(constant-complete "PlanetM")`. 91 are the same; `why-genl?` gives the direct
link where the server gives a chain of two.

`forms-test.sh api2` does the same for 140 calls of the less common API
functions (`api2-forms.txt`): tests over sets of collections
(`all-genls-among`, `any-genl?`, `union-all-specs`, `min-col`), predicate
hierarchies (`spec-predicates`, `genl-predicate-roots`,
`min-ceiling-predicates`), lookups in named microtheories
(`pred-values-in-mt`, `pred-u-v-holds-in-mts`, `pred-refs-in-mt`), the
hierarchy of any transitive predicate (`gt-all-superiors`, `gt-roots`,
`gt-min-ceilings`, `gt-why-superior?`), assertions, constant names
(`kb-n-constants-after`, `constant-postfix`) and the older query forms
(`query-variable`, `query-template`, `ask-template`). All 140 are the same.
These functions are in `api-functions2-clyc.lisp` and
`api-functions3-clyc.lisp`, written from their docstrings. A few calls were
left out of the set because the server's own answer is useless:
`all-spec-any?` and `isa-siblings` return NIL for everything, `instances?`
signals an error, and the `fi-` functions only queue their work when typed at
the server's prompt.

`forms-test.sh api3` has 80 more (`api-functions4-clyc.lisp`): the SubL
primitives (`add1`, `int/`, `creduce`, `cmerge`, `string-substitute`,
`set-nth`), locks and processes, dictionaries, `cycl-nart-p` and
`cycl-naut-p`, `constant-namespace`, `fort-for-string`,
`max-floor-mts-of-isa-paths` and its three relatives,
`all-spec-preds-wrt-type` and continued queries. All 80 are the same. Most of
these functions were registered by name only, so their behaviour was taken
from the server. Functions the server cannot be asked about (`seize-lock`,
`process-block`, `cyc-add-argument`, `cyc-remove-argument`,
`cyc-tms-reconsider-sentence`, `fi-justify`, `fi-lookup`) were tried by hand.

The `api4` set has 39 more calls: the backquote helpers (`bq-list` and the
like), `cdestructuring-bind`, `cwith-output-to-string`,
`disassemble-integer-to-fixnums`, `phrase-for-mt`,
`constant-via-star-completion`, `denots-of-string` (the terms a string names)
and `generate-phrase-for-java`. All 39 are the same.

The `api6` set has 53 calls of the asking and explaining functions:
`ask-template`, `query-template`, `ask-variable`, `query-variable`, `el-wff?`,
`ask-justified`, `query-justified`, `why-not-wff`, `why-not-wff-assert`,
`why-isa?`, `why-genl?`, `why-not-isa?` and `why-not-genl?`. 43 are the same.
The others are explanations that name a different but equally valid chain of
`#$genls` links or a different constraint than the server picks.

Of the 1,492 names in the API tables, 153 still have no definition. The
server was asked about 70 of them and has no definition for most either;
they are names of natural-language, formula-template, external data source
(SKSI) and Cycorp's own tools. `cyc-true-subl` and
`cyc-evaluate-subl` are left out on purpose: with them a query could run
Lisp, and the browser's query page asks for no token.

**Step tests** create terms, assert, ask and remove, and print a line for each
step. `steps-test.sh NAME` runs `NAME-clyc.lisp` and compares its lines with
`NAME-server.out`. The newer ones (`preds`, `terms`, `forward`) are made from
a single `NAME-steps.txt`, which is the place to add a step. `edit` covers
`cyc-find-or-create`, `cyc-rename` (a name that is taken gets a dash and a
number, as on the server), `cyc-merge` and `uniquify-constant-name`: 8 of 8
lines the same. `cyc-edit`, `fi-edit`, `fi-blast` and
`cyc-remove-all-arguments` are checked by Clyc alone (the `EDIT` line of
`edit-clyc.lisp`), because the server's `cyc-edit` returns NIL and changes
nothing. A rename is written to the journal as `(:rename "Old" "New")`.

| Name | What it covers | Same as the server |
| --- | --- | --- |
| `assert` | create, assert, unassert, rules, kill | all 21 lines |
| `nart` | new function terms | 10 of 10 |
| `hooks` | predicates that update the taxonomy | all 6 |
| `preds` | a new predicate given argument types, then made transitive, symmetric, given a spec-pred, an inverse, a negation predicate, inter-argument types, variable arity, `#$transitiveViaArgInverse`, `#$relationAllInstance` | all 18 |
| `terms` | new collections, microtheories, rules at depth 1 and 2, a forward rule and its withdrawal, numbers, a function, quantifiers | 17 of 17 |
| `forward` | a forward rule fired through `#$genlPreds`, and the link unasserted | all 6 |
| `forward2` | forward rules in a chain, in a more specific microtheory, fired through `#$genls`, with a conjunction or a negation as conclusion, with two antecedents; a rule removed, made backward and forward again; a term killed | all 14 |
| `chains` | a small family KB: ancestor (recursive) to depth 4, grandparent, sibling with `#$different`, older with `#$greaterThan`, joins of derived predicates, microtheories, `:max-number` and halt reasons | all 14 |
| `rulekinds` | rules that say something exists, with `#$or`, `#$equiv` or a negation in the conclusion, asserted negations, `#$exceptWhen` and `#$exceptFor`, a contradiction refused | all 16 |
| `directives` | closed-world negation, `#$backchainRequired` and `#$backchainForbidden`, a rule with `#$unknownSentence`, query properties (`:max-number`, `:max-proof-depth`, `:inference-mode`, `:return` templates) and halt reasons | all 21 |
| `badasserts` | 46 sentences that should mostly be refused: wrong argument types, a number as an instance of an ordinary collection, `#$termOfUnit` and `#$evaluate` sentences, a wrong number of arguments; each is asserted and removed and the assertion count checked | 43 |
| `mtunion` | 38 questions asked in a union of two microtheories, `(#$MtUnionFn MT1 MT2)`: lookups, a join, negation, a rule step, `#$ist`, and the accessors `isa?`, `genl?` and `all-isa`; and 8 `#$genlMt` questions about a union | all 46 |
| `modex`, `modex2` | 194 questions made from the example sentences of the inference modules that had no code: a variable for the predicate, `#$relationAll`, `#$RelationAllExistsFn` terms, `#$genlsDown`, `#$elementOf` with a collection, irreflexive and asymmetric predicates under negation, and negated questions about what is stored | 136 of 138, 54 of 56 |
| `fwdkinds` | forward rules triggered indirectly: through a symmetric predicate, a spec-pred or inverse, an asserted negation, `#$isa`, `#$genls`, `#$quotedIsa` and `#$genlMt` of something more specific, a new function term, and what is withdrawn when the fact goes | all 16 |
| `relfam` | facts asserted for module families the KB has no data for: `#$relationExistsInstance`, `#$relationInstanceExists`, commutative and partially commutative predicates, `#$reflexiveOn`, negated symmetric and asymmetric lookups, `#$natFunction`, collection-function terms | 16 of 19 |
| `commkinds` | rules with commutative and partially commutative predicates, backward and forward; forward rules triggered by a negated symmetric fact, a new function term (`#$natFunction`), a `#$genlPreds` link | 9 of 13 on every run: Clyc uses every order of the arguments, the server one order that depends on the random ids of the new constants |
| `metafam` | meta predicates asked of new terms: `#$elementOf`, `#$isa` and `#$quotedIsa` of function terms, the `#$asserted...` family, completeness declarations, symbol comparisons | all 9 |
| `negfam` | ways a negation follows: disjointness, asserted false facts, negation predicates, a genl-pred's false fact, argument types, transitive and functional predicates, compound sentences | all 10 |
| `posfam` | positive inference on new terms: transitive, reflexive, inverse and quaternary predicates, the `#$relationAll...` family, numbers and strings as arguments | all 9 |
| `nearrev` | the `#$nearest...` predicates with the first argument open | 19 of 20 |
| `mtfam` | a diamond of new microtheories: visibility, `#$ist` every way, negation and rules across microtheories, a decontextualized predicate, removing a `#$genlMt` link, killing a microtheory | all 10 |
| `fnfam` | function terms: reified, binary, unreified, collection-denoting, in rules, and their removal | 8 of 8 |
| `tmsfam` | truth maintenance: chains, two supports, circular supports, joins, withdrawn links, contradictions, `#$exceptWhen` | all 10 |
| `rulefam` | rules on new terms: recursion to depth 5, arithmetic and `#$evaluate` in antecedents, `#$unknownSentence`, `#$different`, negated conclusions, a rule building a function term, query properties, retraction | 8 of 8 |
| `typefam`, `typefam2`, `typefam3` | argument checks on new predicates and functions: `#$argIsa`, `#$argGenl`, inter-argument types, `#$SingleEntry` format, functional, irreflexive and asymmetric predicates, negation predicates, variable arity, numbers and strings, function terms inside function terms; `#$admittedArgument` and `#$admittedSentence` | all 13, 7 and 7 |
| `colfam` | collections on new terms: `#$genls` chains, `#$disjointWith`, sibling disjointness and its exceptions, completely enumerable and decidable collections, `#$coExtensional`, `#$typeGenls`, a `#$genls` cycle, removing a link and killing a collection | 9 of 10 |
| `qfam` | query forms on new terms: existentials and counting quantifiers, `#$forAll` and `#$implies`, `#$or`, `#$xor`, `#$equiv`, negation and `#$unknownSentence`, `#$different`, sets and `#$TheSetOf`, `#$ist`, query properties | all 9 |
| `apifam` | API accessors on new terms, whole values compared: the `genls`, `isa`, predicate and microtheory hierarchy functions, index counts, assertion accessors, `cyc-rename` | all 8 |
| `tvafam` | `#$transitiveViaArg` and `#$transitiveViaArgInverse` on new predicates, through `#$genls`, `#$isa` and a new transitive predicate, with spec-preds, removal and microtheories | 8 of 8 |
| `strfam` | numbers, strings, dates and quantities as arguments of new predicates: comparison, arithmetic, case-insensitive strings, calendar relations, units, rules over them | all 7 |
| `killfam` | killing an individual, a function term, a collection in the middle of a chain, a predicate, microtheories and a function, with facts, rules and function terms that depend on them | all 9 |
| `sdcfam` | a new term put into pairs of KB collections that are disjoint (by assertion or only as siblings), and used as an argument of the wrong type | all 11 |
| `quotfam` | `#$quotedIsa`, `#$argQuotedIsa`, sentences and quoted terms as arguments, `#$quotedArgument` | all 6 |
| `kernfam` | kernel API calls on new terms: `cyc-add-argument`, `cyc-remove-argument`, `cyc-remove-all-arguments`, `cyc-merge`, `cyc-recreate`, `cyc-tms-reconsider-sentence` | all 6 |
| `timefam` | facts in microtheories with a time dimension: which times and microtheories see them, `#$ist`, backward and forward rules, removal | all 8 |
| `asrtfam` | the asserted-sentence predicates asked from a microtheory above and below the one a fact is in | all 3 |
| `metamt`, `namefam` | meta predicates asked from above and below the microtheory a fact is in: `#$nearestGenls`, `#$nearestGenlPreds`, `#$negationPreds`, `#$negationInverse`, `#$assertionMt` and relatives, `#$assertedTermSetSentences`, `#$myCreationTime` | all 6 and 3 |
| `storfam` | sentences that are acted on when asserted: `(#$assertionDirection S D)` changes the direction of an assertion, `(#$constantName C "name")` renames, a conjunction of `(#$ist MT ...)` sentences, and the bookkeeping predicates in `#$BookkeepingMt` | 8 of 8 |
| `argfam` | predicates of variable arity, inter-argument types, wrong arity, `#$argGenl`, `#$disjointWith` asserted and removed, `#$genls` cycles, `#$coExtensional` | 8 of 8 |
| `setfam` | the collection functions (`#$CollectionUnionFn`, `#$CollectionIntersectionFn`, `#$CollectionDifferenceFn`, `#$CollectionSubsetFn`) and `#$TheSet`/`#$TheSetOf` on new terms | 6 of 7 |
| `eqfam` | `#$rewriteOf` and `#$equals` asserted of new terms; numbers, quantities and dates as arguments, joined with comparisons and `#$evaluate` | 7 of 7 |
| `hierfam` | hierarchy links (`#$genlPreds`, `#$genlInverse`, `#$negationPreds`, `#$negationInverse`, `#$genls`, `#$genlMt`, `#$resultIsa`) asserted, removed and asserted again | 8 of 8 |
| `hookfam` | effects of KB hooks: `#$elementOf` asserted, `#$preservesGenlsInArg`, arity limits changed, `#$quotedIsa` removed, `#$relationAllInstance` and `#$transitiveViaArg` added and removed, terms killed with the term they depend on | 9 of 9 |
| `exfam` | `(#$except ASSERTION)`: a fact, a rule and a forward conclusion switched off in a more specific microtheory | 6 of 6 |
| `ctlfam` | the predicates that steer the KB: `#$exceptMt`, `#$notAssertible...`, the convention microtheories, `#$decontextualized...`, `#$completeExtentAsserted`, `#$minimizeExtent`, `#$pragmaticRequirement`, `#$backchainForbidden` | 7 of 7 |
| `strenfam` | strength and direction: a fact made false and true again at default and monotonic strength, in two microtheories; direction of facts and rules given and changed; a rule read backwards from a negated conclusion | 6 of 6 |
| `contrafam` | rules read backwards: negated antecedent literals from negated conclusions, disjunctive conclusions, `#$equiv`, chains, at depths 0 to 2 | 7 of 7 |
| `inhfam` | inherited constraints: argument types through `#$genlPreds` and `#$genlInverse`, predicates of different arity, `#$typeGenls`, `#$genlFuncs`, `#$argGenl` | 7 of 7 |
| `symfam` | a predicate made symmetric, asymmetric, transitive, reflexive, irreflexive or antisymmetric after it has facts, and the property withdrawn | 7 of 7 |
| `fwdfam` | forward rules with `#$exceptWhen`, `#$pragmaticRequirement` and `#$except`, facts in a lower microtheory, existential and function-term conclusions | 7 of 7 |
| `famscen` | a scenario: nine people with parents and ages, a mother function and nine rules (recursive ancestors, siblings, uncles, grandparents, older, childless, an `#$equals` conclusion), 60 questions at depths 0 to 4 | 9 of 9 |
| `geoscen` | a scenario: continents, countries and cities under a transitive predicate, symmetric borders, single-valued capitals with a forward rule, populations in two microtheories, three rules | 8 of 8 |
| `defscen` | a scenario: defaults with an exception (birds fly, penguins do not), overrides in a lower microtheory, weights with units, parts through a transitive predicate and a function, a term killed midway | 8 of 8 |
| `bigscen` | a scenario at size: a 60-node graph with 110 edges, a recursive reachability rule, joins of up to four literals, query limits | 10 of 10 |
| `taxscen` | a scenario: a 63-collection tree with cross links and 80 instances, edited (a link cut, a subtree moved, a middle collection killed, a cycle), questions and accessor calls after each edit | 16 of 16 |
| `orgscen` | a scenario: an organisation (departments under a transitive predicate with inheritance by `#$transitiveViaArg`, reporting lines with a recursive rule, salaries, projects with a single lead, three forward rules), then a reorganisation, facts in a lower microtheory and two kills. The five steps that differ are all answers Clyc gives and the server does not: the recursive rule asked forwards, and joins where the closed inheritance check finds what the server, starting from the other literal, misses | 13 of 13 |
| `shopscen` | a scenario: a shop (prices, stock, weights, labels, orders with a ternary quantity predicate, rules with arithmetic, comparisons, sets, strings and `#$unknownSentence`, a completely asserted predicate), then changes, a lower microtheory and kills | 13 of 13 |
| `calscen` | a scenario: events in calendar months, years and a decade, rules that compare the intervals (`#$startsAfterEndingOf`, `#$temporallySubsumes`, `#$temporallyIntersects`, `#$contiguousAfter`), people and double bookings | 11 of 11 |
| `viewscen` | a scenario: six microtheories in a lattice, facts, negations and rules spread over them, every question asked from every microtheory, `#$ist`, `#$MtUnionFn`, contradictions between microtheories, links cut and added, a microtheory killed | 13 of 13 |
| `partscen` | a scenario with function terms: reifiable, binary, collection-denoting and unreifiable functions, facts and rules about their terms, forward rules that make terms, ill-typed asserts, terms and functions killed | 10 of 10 |
| `accscen` | a scenario: access control (who may read and write which document, through predicate hierarchies, bans, rules with exceptions, a transitive predicate, `#$unknownSentence`, a rule concluding a negation, overrides in a lower microtheory), then changes and kills. | 11 of 11 |
| `zooscen` | a scenario: a zoo (collection-level facts such as `#$relationAllInstance` and `#$relationInstanceAll`, reifiable functions, `#$TheSet`, `#$evaluate` in a rule, quantified questions, ill-typed asserts on function terms, changes, kills) | 10 of 11 (one answer more than the server) |
| `fwdscen` | a scenario: task tracking with nine forward rules that feed one another, then facts, links and rules withdrawn and replaced, direct facts beside deduced ones, kills | 11 of 11 |
| `tripscen` | a scenario: transport (predicates of three and four arguments, variable arity, commutative and partially commutative predicates, argument constraints between places, rules joining a ternary predicate with itself, ill-formed asserts, changes, kills) | 9 of 10; in the one that differs Clyc gives more true answers |
| `crsscen` | a scenario: course prerequisites (sixteen rules: a recursive pair, nested `#$unknownSentence` with `#$thereExists`, joins of up to five literals, `#$backchainForbidden` and `#$backchainRequired`, a prerequisite cycle, kills) | 9 of 10; the one that differs is one question after a change, 0 for the server's 1 |
| `synscen` | a scenario: 28 rules of unusual logical shape (existentials and bounded existentials on either side, `#$forAll`, `#$equiv`, disjunctions, implications inside implications, nested `#$unknownSentence`), questions, changes, a kill | 40 of 41; Clyc refuses a bounded existential in an antecedent, which the server stores as a rule that never fires |
| `seqscen` | a scenario: sequence variables (variable-arity predicates and a function, rules with a dotted tail on either side, questions with tails, arity violations, changes, kills) | 23 of 24 |
| `edscen` | a scenario: a library whose terms are renamed, merged, moved between microtheories, recreated and rewritten while forward and backward rules depend on them | 18 of 18 |
| `numscen` | a scenario: quantities with units (masses, lengths, money and durations in mixed units, rules that compare and compute with them, evaluations, ill-typed quantity facts) | 24 of 24 |
| `liftscen` | a scenario: `#$ist` in rules (facts that disagree between five microtheories, rules that read from and conclude into named and variable microtheories, `#$ist` questions asked four ways, relinking, a killed microtheory) | 29 of 29 |
| `excscen` | a scenario: default rules and their exceptions (`#$exceptFor` and `#$exceptWhen` on four rules, asserted negations against rules, monotonic rules beside excepted ones, exceptions in a lower microtheory, undoing them, two kills) | 14 of 14 |
| `strscen` | a scenario: strings and names in rules (a staff directory: lengths, case, concatenation, substrings, prefixes and suffixes, string order, strings to numbers and back, `#$nameString`, edits, ill-typed strings, kills) | 28 of 29 |
| `datescen` | a scenario: dates and durations in rules (elapsed time, a date plus or minus a duration, day of week, year and month of a date, `#$laterThan`, `#$dateSubsumes`, covering intervals, date strings; 34 direct evaluations down to the hour) | 28 of 28 |
| `argscen` | a scenario: `cyc-add-argument`, `cyc-remove-argument` and `cyc-remove-all-arguments` amid forward and backward rules | 18 of 18 |
| `listscen` | a scenario: lists and sets in rules (first, last, nth, length, reverse, join, position and rest of a list, `#$memberOfList`, `#$elementOf`, `#$subsetOf`, unions, a list's set; 41 direct evaluations; edits, ill-typed lists, kills) | 28 of 28 |
| `macscen` | a scenario: rule macros (`#$relationAllExists`, `#$relationAllInstance`, `#$relationInstanceAll`, `#$relationExistsAll`, `#$relationAllExistsCount`, `#$relationAll` and others) with two rules on top, then new instances, removed macros, macros on a subcollection, clashing facts, a lower microtheory, ill-typed macros and kills | 23 of 24 |
| `prunescen` | a scenario: what a search must give up on. Unconnected conjunctions with a false, a true or a rule-proved closed part, evaluated literals whose variable nothing binds, rules that have their own conclusion in the antecedent, the rule macros with open places; each question at rule depths 0, 1 and 2 with its number of answers and its halt reason, 20 seconds at most | 25 of 28 |
| `retscen` | a scenario: `:return` templates (a variable, lists, a dotted pair, constants, a variable the question lacks) over the answers of eight rules at depths 0 to 2, with `:supports`, `:max-number`, `:answer-language`, changes, a lower microtheory and kills | 48 of 48 |
| `aggscen` | a scenario: sets given by a condition and aggregates (`#$TheSetOf` with `#$elementOf`, `#$subsetOf`, `#$PlusAll`, `#$Maximum`, `#$Minimum`, `#$Average` with `#$IdentityFn` or a `#$Lambda`, `#$SetExtentFn`, `#$extentCardinality`, `#$TheCollectionOf`) in questions and nine rules, with changes, a lower microtheory and kills | all 39 |
| `colscen` | a scenario: collections built by functions (`#$SubcollectionOfWithRelationToFn`, `-FromFn`, `-ToTypeFn`, `-FromTypeFn`, `#$CollectionIntersection2Fn`, `#$CollectionIntersectionFn`, `#$CollectionUnionFn`, `#$CollectionDifferenceFn`, nested) as the collection of `#$isa` and `#$genls` questions, in four rules and in asserted facts, with changes, a lower microtheory and kills | all 31 |
| `hypscen` | a scenario: hypothetical questions (closed and open implications asked plainly and with `:conditional-sentence? t`, `#$forAll`, nested and compound consequents) over seven rules, with changes, a lower microtheory and kills | 39 of 47; Clyc answers a plain implication with a variable in its consequent, which the server calls ill-formed |
| `eqscen` | a scenario: `#$equals` and `#$different` between constants, function terms, numbers and strings, asserted, concluded by rules and asked closed, open and inside joins, with chains of equalities, contradictory ones, a lower microtheory, retractions and kills | 33 of 39; Clyc lists the asserted pairs for `(#$equals ?X ?Y)`, and says yes to an asserted `(#$equals 3 4)` at depth 0 |
| `typscen` | a scenario: types of types (`#$typeGenls`, a `#$SiblingDisjointCollectionType`, a second-order collection as argument type with `#$argGenl`), `#$isa` of numbers and strings in thirteen collections decided by tests, closed, negated and open, argument checks against them, rules over them, the declarations removed, a lower microtheory and kills | 13 of 16; the server does not hold a sibling-disjoint type declared after start-up against an assert |
| `funscen` | a scenario: predicates tied to functions (`#$functionCorrespondingPredicate-Canonical`), `#$genlFuncs`, `#$minimizeExtent`, `#$trueSentence`, `#$Kappa`, `#$Lambda`, `#$FunctionToArg`, the nearest-isa and nearest-genls predicates, five rules, changes, a lower microtheory and kills | 28 of 35; the server reifies `(F a)` when `(P a (F a))` is asked and answers from then on, Clyc does not |
| `unitscen` | a scenario: quantities with units (distances, durations, masses, money, ranges) in typed places, thirty evaluations (sums, differences, products, quotients giving `#$PerFn` units, conversion, extremes and sums over sets), 24 comparisons, eight rules that compare and compute with them, ill-typed asserts, changes, a lower microtheory and kills | all 20 |
| `timescen` | a scenario: facts in microtheories with a time (`#$MtSpace` with `#$MtTimeDimFn` of a year, a span, a decade) asked from ten microtheories, `#$holdsIn`, `#$holdsSometimeDuring`, `#$ist` with a time, `#$startingDate` and `#$endingDate` with three rules that compare them, changes, a lower microtheory and kills | 20 of 23; Clyc finds the pairs of two rules that compare dates, the server finds none |
| `negscen` | a scenario: negation (asserted negations, rules that conclude or use one, `#$negationPreds`, `#$negationInverse`, disjointness, symmetric, irreflexive and asymmetric predicates, `#$completeExtentAsserted`), 46 closed and 18 open negative questions at depths 0 and 1, fifteen contradicting asserts, the declarations removed, a lower microtheory and kills | all 22 |
| `propscen` | a scenario: twelve questions over eight rules on a small graph, each asked with 29 sets of query properties (depth and proof-depth limits, `:max-number`, `:transformation-allowed?`, `:inference-mode`, `:productivity-limit`, `:negation-by-failure?`, `:continuable?`, `:transitive-closure-mode` and others), comparing the number of answers and the halt reason | 33 of 34 |
| `abdscen` | a scenario: abduction (`:abduction-allowed? t`): 47 questions at depths 0 and 1 over four rules, closed and open literals, negations, joins, the non-abducible predicates, arguments and collections, ill-typed literals, supports | 38 of 41; the others: the server's first abductive question in an image has no assumed answer, and the order of two supports in a proof |
| `rwfam` | `:rewrite-allowed?`: the six rewritten forms closed and open, with the property on, off and absent at depths 0 and 1, and the supports | 13 of 13 |
| `fwdnegfam` | forward rules about `(#$ist MT ...)`, positive and negated, and about negations reached through `#$genlPreds`, `#$genlInverse`, `#$negationPreds`, `#$negationInverse` and `#$genls`, with unasserts | 15 of 15 |
| `fifam` | the older editing interfaces on new terms: `fi-create`, `fi-assert`, `fi-unassert`, `fi-rename`, `fi-kill` (their `-int` forms on the server) and `ke-create-now`, `ke-assert-now`, `ke-unassert-now`, `ke-kill-now`, with refused and repeated operations | 6 of 6 |
| `fiscen` | a scenario on the same interfaces with a forward and a backward rule: asserts into a term that is no microtheory, `fi-reassert-int` (strength and direction of a fact that is there), a rename to a taken name, repeated unasserts, `ke-assert-wff-now`, `ke-unassert-assertion-now`, and the template questions `ask-template`, `query-template`, `ask-variable`, `query-variable`, `cyc-query` | 12 of 12 |
| `skfn` | a rule with `#$thereExists` in its conclusion: the skolem function it makes, `skolem-function?` and kin, the rule found by its own sentence and read back with its existential | 11 of 11 |
| `elrt` | forty kinds of sentence on new terms, each asserted, found by its own text, read back with `assertion-el-formula`, found with a variable renamed, unasserted | 42 of 42 |
| `elrt2` | fifty more kinds, the same steps: nested function terms, negations, `#$trueSentence` in conditions and conclusions, `#$holdsIn`, `#$ist`, sequence and predicate variables, bounded existentials, exceptions | 74 of 74 |
| `elrt3` | facts of seventy kinds (strings, numbers, dates, lists, sets, quoted and nested function terms, `#$Kappa`, microtheory terms) and sentences about assertions (`#$salientAssertions`, a `#$comment` on a sentence) | 72 of 72 |
| `rkq` | each of 28 kinds of rule asserted alone over twenty facts, twelve questions asked at depth 1 and the numbers of answers compared | 33 of 33 |
| `rkq2` | the same for 67 more kinds of rule | 71 of 72 |
| `rkqf` | the 28 kinds asserted forward: the number of assertions each adds, the same twelve questions at depth 0, the number left after the unassert | 33 of 33 |
| `rkqf2` | the same for the 67 kinds | 71 of 72 |
| `idxcnt` | the index counts of fifteen new terms (`num-index`, thirteen `num-...-index` functions, `all-term-assertions`, `num-gaf-arg-index`) after facts, 38 rules, unasserts and kills | 80 of 80 |
| `kq` | 118 sentence kinds asked as questions over twenty facts, depths 0 and 1 (universals inside a question) | 118 of 121 |
| `kq2` | the same with six rules in force | 119 of 122 |
| `elist`, `elist2` | 109 sentence kinds asserted under `#$ist` in a lower microtheory: where they are found, read back, unasserted | 111 of 111 each |
| `aq` | 112 sentence kinds asserted and then asked: itself, negated, under `#$knownSentence`, `#$trueSentence`, `#$unknownSentence` | 109 of 114 |
| `kk` | 109 sentence kinds asserted, one of their terms killed and made again: counts after each step | 111 of 111 |
| `elrt4` | 34 rules with a universal in the condition or a negated existential in the conclusion: stored, found, read back | 34 of 34 |
| `rkqt`, `rkqt2` | the rule kinds asserted forward, then facts taken away, put back and added: the count of assertions after each step (truth maintenance) | 33 of 33, 71 of 72 |
| `elcnf` | 144 sentence kinds as stored: the clause, direction, strength, microtheory and number of arguments of each assertion | 146 of 146 |
| `tms1`-`tms6`, `tmx1`-`tmx6`, `tmd1`-`tmd6`, `tme1`-`tme8`, `tmc`, `tmc2` | truth maintenance on random networks: forward rules that support each other in circles, negative conclusions, `#$isa` and `#$genls` among the changes, then 50 to 80 random changes each; after every change the number of answers of each predicate and the count of assertions | all 1,870 lines |
| `tmb1`-`tmb12`, `tmr` | random networks of backward rules (some through `#$isa`, some with negative conclusions), every predicate asked at depths 1 and 2 after each of 30 random changes | 412 of 415 lines (three lines of `tmb1` have one answer fewer when the questions are asked in a row) |
| `tmq`, `tmy`, `tmz`, `tmm`, `tmt`, `tmk`, `tmg`, `tmp`, `tma` (70 tests) | the same random networks with one more thing each: depths 2 and 3, harder rule shapes, forward and backward rules mixed, three microtheories, compound questions, links between predicates, kinds of binary predicates, argument types and disjoint collections | 1,969 of 2,044 lines (the count moves by a few with the fixes); where they differ Clyc has more answers, never fewer |
| `tmf`, `tmv`, `tmn`, `tml`, `tmu`, `tmh`, `tmw`, `tmi` (64 tests) | the same again with function terms, rules with exceptions, numbers and evaluated literals, individuals killed and made again, questions asked with query properties (one answer for each proof and others), `#$genlMt` links that come and go, rule shapes for the canonicalizer (with skolems), and several of these at once | 1,948 of 1,978 lines; where they differ Clyc has more answers, but for one line of `tmh5` |
| `tmj`, `tmo` (16 tests) | the same with the predicates that steer the search among the changes (`#$backchainRequired`, `#$backchainForbidden`, `#$completeExtentAsserted` and the like) | 588 of 589 lines (the one is a line the server prints cut short) |
| `tacs-sweep.sh` with `tqp`, `tqs`, `tq3`, `tq4`, `tqt` | not answers but plans: for each query the tactics of every problem (module, cost, preference level, completeness) on both systems | of the problems both stores have, those with different tactics: `tqp` 10 of 377, `tqs` 32 of 139, `tqt` 27 of 520, `tqm` 5 of 282, `tqk` 1 of 47, `tql` 4 of 19, `tqw` 2 of 12; `tqr` at rule depth 1, 13 of 188 |
| `tna` (8 tests) | the same with rule macro facts among the changes (`#$relationAllInstance`, `#$relationInstanceAll`, `#$relationAllExists`, `#$relationExistsAll`) | 267 of 302 lines; 25 are one question whose answer on the server depends on the questions before it, 8 a join where the server finds five pairs at rule depth 1 and Clyc none (six on both at depth 2) |
| `tnb` (8 tests), `rwscen` | the same with `#$equals`, `#$rewriteOf` and `#$different` facts among the changes; what a `#$rewriteOf` fact carries over | 284 of 302 and 4 of 14 lines; where they differ Clyc holds more: it carries a fact over a second `#$rewriteOf` whatever the order of the assertions, the server only when the `#$rewriteOf` comes last |
| `tnd` to `tni` (32 tests) | the same with one more thing each: sentence predicates in rule conditions (`#$unknownSentence`, `#$knownSentence`, `#$assertedSentence`, `#$ist`, `#$elementOf`), a ternary predicate, repeated variables, a variable in the predicate place, a two-place function (reifiable and not), strings as arguments | 1,726 of 1,728 lines; the two are a list of over 100 elements that the server prints cut short |
| `tnj`, `tnk` (8 tests) | the same with functional predicates (two literals of a strictly functional predicate in rules and questions) and with the literal pairs the conjunction modules take (`#$genls` between two collections, `#$isa` of a collection type) | 224 of 224 lines |
| `conjmod`, `conjmod2`, `dupfn`, `openpair`, `openpair2` | what the conjunction modules answer, prune and simplify: `#$genls` between two collections, `#$isa` of a type, a literal with its own `#$unknownSentence`, a circular `#$termOfUnit`, two literals of a strictly functional predicate, and such pairs inside longer conjunctions | 20 of 20, 11 of 12, 22 of 22, 5 of 5, 19 of 20; the two differences are a join the server answers nothing for and a collection only Clyc finds between two others |
| `gap12`, `gap13` (forms) | 31 more server functions: semaphores, reader-writer locks, `sxhash-rot`, `defns`, `sentencify-string`, the CycML writer and others | 135 of 136 (the one is `#.` in `read-ignoring-errors`, which Clyc does not evaluate on purpose), 55 of 55 |
| `cyclic` | `#$CurrentIteratedCyclicIntervalFn` and `#$NextIteratedCyclicIntervalFn` for 40 interval types (the shape of the answers; the values were compared once for all 445 types) | 40 of 40 |
| `inbase`, `inbase2` (forms) | the questions of `modules`, `metapreds` and `modex` (486), and of `wide`, `negs`, `ternary` and `tvaopen` (651), asked in `#$BaseKB`; answer counts | 482 of 486, 644 of 651 |
| `inbio`, `inbase3` (forms) | the `inbase` questions asked in `#$BiologyMt` (486), and the `rules1` questions asked in `#$BaseKB` with one rule step (181); answer counts | 482 of 486, 181 of 181 |
| `negeval`, `notgenls`, `notgenlpreds`, `notexists` | negated evaluatable predicates; `(#$not (#$genls A B))` and `(#$not (#$genlPreds A B))` for 60 stored links each; negated existentials | 45 of 45, 60 of 60, 59 of 60, 23 of 24 |
| `tvaopen`, `fortdefn` | inheritance of the `#$relationAllExists` family through genl-preds and specs; defn-tested collections asked of constants | 101 of 101, 33 of 33 |
| `transkinds` | rules that prove a literal indirectly: a rule about a more specific collection or microtheory (`#$isa`, `#$genls`, `#$genlMt`), symmetric and asymmetric predicates, negation predicates, a genl-pred under negation, irreflexive predicates, and a rule with a variable as its predicate (used only with `:allow-unbound-predicate-transformation? t`) | all 14 |
| `qprops` | 65 uses of query properties (`:max-step`, `:max-problem-count`, `:allowed-modules`, `:allowed-rules`, `:forget-extra-results?`, `:answer-language`, `:new-terms-allowed?` and others): the number of answers and the halt reason | 62 |
| `skolems` | what is made and removed for a sentence with an existential: the function, its argument and result types, the counts of constants and assertions | all 16 |
| `supfam`, `rulesup`, `rulesup2`, `supd1`, `andsup`, `negsup`, `andnsup`, `and2sup` (forms) | what each answer rests on (`(:return :bindings-and-supports)`): hand-written questions, questions with one rule step, conjunctions and negated questions sampled from the answer sets | 45 of 46, 59 of 61, 119 of 120, 9 of 10, 71 of 79, 80 of 80, 77 of 79, 61 of 69 |
| `askczer` (forms) | `canonicalize-ask` on 398 questions taken from the answer sets | 396 |

`run-all.sh` also runs the 29 paraphrase examples, 29 checks of the API macros, the guardian and `cyc-rename-variables` (`macros-clyc.lisp`), and the 28 browser checks.
When you write forms for the server, use only functions it has (ask it with
`fboundp`) and SubL's own operators, `cand` and `cnot` for `and` and `not`: an
undefined name stops it in its debugger until the timeout.
`taxonomy-clyc.lisp` and `taxonomy-server.subl` are an older pair for the SBHL
calls, compared by eye; `queries*-clyc.lisp` and `rules-clyc.lisp` are the
older count-based forms of `basic` and `ruleq`.

To ask the server again, give `--server` to either script. It starts the
server through `opencyc-4.0/start.sh --isolated`, which has no network. Check
first that every constant in the queries is in the KB (`grep` the name in
`opencyc-4.0-kb.lisp`): the server stops in its debugger on an unknown one.

Where they differ:

- `basic`: `(#$and (#$isa ?X #$Planet) (#$comment ?X ?C))`, where the server
  gives nothing and Clyc 11 answers (see below); and a join where the server gives one answer
  more when it follows a `#$forAll` query in the same session, because the
  server leaves the term it supposed (`#$HYP-Planet-188117`) in its KB.
- `ruleq`: Clyc derives `(#$transitiveViaArg #$genlInverse #$genlPreds 2)` and
  the server does not.
- `evaluate`: four cases where the server's answer is nonsense, such as
  `(#$Radian NaN NaN)` for the arc sine of 2; Clyc gives no answer.
- `modules`: `(#$termStrings #$Dog ?S)` and `(#$subsetOf ?X ?Y)`, where the
  server gives nothing and Clyc what is asserted, and
  `(#$subsetOf #$GasGiant #$Planet)`, which Clyc finds true because `#$genls`
  is a spec-pred of `#$subsetOf`.
- `joins`: in all 82, joins with `#$comment`, the server gives nothing and
  Clyc the answers.
- `prules`: one `#$rewriteOf` join gives 12 answers for the server's 3.
  (Three `#$broaderTerm` questions differed until 2027-01-02: the server
  admits a term as an argument of a variable-arity relation when it may
  have the type, and concludes the type from that.) Two joins of an
  inherited literal with a rule-derived one give more answers than the
  server (1,367 for 1,114 and 240 for 120): each literal may take its own
  rule step, as the scenario tests require, and the extra answers are true.
- `triples`: the answer to a join can depend on which literal the planner
  starts from, because some literals list less when asked openly than they
  accept when asked about one term (`(#$disjointWith #$Person ?X)` lists
  only the most general disjoint collections). Clyc's planner is fitted to
  the server's choice for `#$disjointWith`; for `#$negationPreds` and
  `#$negationInverse` it is not, and four questions differ there. In three
  the server gives nothing though each part has answers, in six with
  `#$disjointWith` last it gives the answers for the first binding only or a
  few fewer, and in two Clyc finds more through an inheritance check.
- `negjoins`: the server holds both `(#$disjointWith #$Collection #$Individual)`
  and its negation, and `(#$not (#$rewriteOf X X))` of a term with a rewrite;
  and one join where it denies `#$genlPreds` for five of eight more general
  predicates and Clyc for all eight.
- `exjoins`: four joins whose answer depends on the literal the planner
  starts from (see `triples`), and one `#$definingMt` enumeration.
- `metapreds`: `#$assertedArg1BinaryPreds`, which is not done (two questions);
  the server names a deduction as an asserted-argument keyword; and it prints
  a support that is not an assertion as an object where Clyc gives its sentence.
- `evalpreds`: `#$easilyUnderstoodByHumans`, which is not done.
- `mtrules`: two `#$disjointWith` enumerations in a narrow microtheory,
  where the server lists no sibling-disjoint collections.

The server is not always right. Its empty answer for a join such as
`(#$and (#$isa ?X #$Planet) (#$comment ?X ?C))` comes from how it ranks the
two literals: it looks only at the tactics it can afford, the costly lookup of
every comment is set aside, what is left for that literal finds nothing and so
looks free, and the planner commits to starting there. Clyc counts the tactics
that were set aside as well and starts from the other literal.

## What is not done

Which inference modules have their code is listed in
[`hl-module-status.md`](hl-module-status.md), generated from the running
system with `(write-hl-module-reference "docs/hl-module-status.md")`: 592 of
the 681 registered modules name only functions that exist (139 of the 681
are modules of the extensions; of the 463 that come from Cyc or the server, 374). The others are
passed over by the planner.

- LarKC did not ship about 45 of the files that hold lookup modules. Clyc has
  written the ones listed under "Asking". A predicate whose module is missing
  is answered from assertions alone, so it can return fewer answers than the
  server.
- The KB names functions that run after an assertion is added or removed, and
  functions that evaluate terms. The ones that keep the taxonomy and NARTs
  right are written, and so are 192 of the 295 evaluation functions (numbers,
  quantities, unit conversion, scientific notation, dates, strings, lists,
  sets, sorting and mapping, formulas). Most of the rest, 137 of
  154 after-adding functions and the other evaluation functions, are not; they
  serve natural language, external data sources and caches. An undefined one is
  skipped silently.
- `#$equals` holds between a term and itself and between the two terms of
  a `#$rewriteOf` assertion (`#$CatholicismMt` and
  `(#$MtOfBeliefSystemFn #$Catholicism)`), as on the server. Other equalities
  are not derived. What is known of B is carried over to A when
  `(#$rewriteOf A B)` holds, as deduced facts that go when either support
  goes.
- Quantities in different units are not added or subtracted, and there are
  no weeks in date arithmetic; both as on the server. They are compared
  (`#$greaterThan` and the like) when the KB connects the units, which in
  OpenCyc means durations: 90 minutes is more than an hour, but 2 kilograms
  against 500 grams has no answer.
- English is produced from names and templates only (see "English"), and
  there is no parsing of English into CycL.
- The browser shows what an answer rests on, not the steps of the inference
  that found it.
- Two rules about forward conclusions were worked out from the server's
  behaviour rather than from source. They are marked ASSUMPTION in
  `larkc-cycl/inference/harness/forward.lisp` and
  `larkc-cycl/narts-high.lisp`.

## Finding your way in the source

- `(missing-larkc N)` marks code the LarKC release stripped. It signals an
  error when reached. About 1,570 calls remain.
- `[Clyc]` in a comment marks a change made to get the port working, with the
  reason. `NEW` means the code was written here; `RECONSTRUCTED` means it was
  rebuilt from what is left of the original; `ASSUMPTION` marks a guess, and
  `NOT RECONSTRUCTED` a stripped step that is passed over.
- Files that are wholly new: `stripped-predicates.lisp` at the top level; in
  `larkc-cycl/`, `arithmetic.lisp`, `evaluation-defns-clyc.lisp`,
  `date-defns-clyc.lisp`, `kb-browser.lisp`, `paraphrase.lisp`,
  `defn-functions.lisp` and
  `kb-journal.lisp` and
  `world.lisp`; and under
  `inference/modules/removal/` the files `removal-modules-clyc-core.lisp`,
  `removal-modules-clyc-meta.lisp`,
  `-evaluate`, `-integer-between`, `-equals`, `-genlmt` and `-disjointwith`.

`docs/kb-hooks.md` lists every Lisp function the KB names as a hook, a definition test or an evaluation, with whether Clyc and the OpenCyc server define it; `(write-kb-hook-reference FILE)` writes it again.

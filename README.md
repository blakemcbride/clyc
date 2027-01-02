# Clyc: a complete Cyc system in Common Lisp

This repository is an active fork of [white-flame/clyc](https://github.com/white-flame/clyc), the Common Lisp port of the open-source part of the Cyc inference engine. The original project converted every file of the engine to Lisp and stopped at code that loaded but did not yet run. This fork takes it the rest of the way.

## Goal of this fork

A complete, working Cyc system in Common Lisp: one that loads the whole OpenCyc knowledge base, answers the questions the OpenCyc server answers, takes changes to the knowledge base as that server does, and can be read, understood and changed by one person.

The measure is the OpenCyc 4.0 server itself. Its engine is closed (compiled Java whose licence forbids decompiling), so nothing is taken from it. Its behaviour is learned only by asking the running server, and Clyc is corrected until the two agree. Where the two differ and Clyc's answer is true and fuller, the difference is recorded and kept.

## Where it stands

Clyc now runs the whole OpenCyc 4.0 knowledge base.

- **Loading.** `load-kb` reads the full KB in about a second: 188,111 constants, 48,238 function terms (NARTs) and 1,889,842 assertions, the same counts as the server.
- **Queries.** `new-cyc-query` handles conjunctions, negation, disjunctions, backward rules with a depth limit, arithmetic and other evaluated predicates, function terms, unnamed things from rule macro predicates, and microtheories, including time.
- **Changing the KB.** Creating and killing terms, assert and unassert with argument-type checking, forward inference, truth maintenance, skolem terms, exceptions, `#$rewriteOf` and `#$equals`.
- **Servers.** Both OpenCyc API servers (text and binary CFASL): the OpenCyc 4.0 Java client library works against Clyc unchanged. They listen on the loopback address only.
- **KB browser** over HTTP, a journal of changes that is replayed at start, saved worlds, and a text export of the running KB.
- **KB dumps.** `dump-kb` writes the running KB, changes included, in Cyc's own dump format. Clyc starts from such a dump, and so does the OpenCyc 4.0 server, which then gives the same answers about the changes as Clyc (`tools/tests/dumpserver-test.sh`). So knowledge built in Clyc can be handed to Cyc.
- **The planner.** Large parts of the inference harness that Cycorp removed before the release (marked `missing-larkc` in the source) have been rebuilt from the server's observable behaviour. For any query the problems, tactics, costs and preference levels of both systems can be put side by side (`tools/tests/tacs-sweep.sh`), and the latest rebuilt parts, the meta-removal tactics and the cost of transitive lookups, come from that comparison.

About 1,200 comparison tests and a dozen sweeps check Clyc against the server: fixed question sets over the real KB, scenarios on newly made terms, and generated networks of rules and facts in which every answer is compared after every change. Twenty-two generators (`tools/tests/gen/mkfuzz*.py`) draw such scenarios at random, each for one area (rules, truth maintenance, taxonomy and argument types, microtheories, the predicate hierarchy, kill, merge and rename, arithmetic, the canonicalizer, the indexes, query properties, dates and time relations, sets and collection functions, the fact accessors, the editing functions and the term and assertion functions of the API, the supports of answers), and are run over thirty to forty seeds against the server; the seeds that showed a fault are kept as tests. Most give the same result line for line. Five self-checks need no server: they build again each cache and graph that a dump carries (taxonomy caches and links, argument types, arities, definitions) and compare it with what was loaded, which is the server's own computation, and then again after every change. The differences that remain are listed with their causes in [notes/tests.md](notes/tests.md) and [notes/status.md](notes/status.md).

- **Ill input.** A dozen further checks feed Clyc what it should refuse and require that it refuse and go on: every API function with arguments of the wrong kind (6,180 calls), damaged requests to the text and binary servers (about 4,300), every browser page and form with ill parameters (about 7,600 requests), questions and terms far beyond any real size or depth, a journal with unreadable entries, and a KB dump or world file that is incomplete or cut short. What they found is repaired: a deeply nested expression that ended the process, wide conjunctions that ran far past their time limit, an incomplete dump that loaded in silence and then answered nothing.

It is not finished. Known gaps include natural-language generation and parsing beyond simple templates, web pages as sources and writing to a source (the SKSI layer answers from SQLite, PostgreSQL and MySQL tables, SPARQL endpoints, CSV and N-Triples files, tables in memory and Lisp functions), many of the KB's cache-upkeep hooks, about 1,300 of the server's utility functions, and a number of join-order cases in which the server finds answers by a route Clyc does not take. A few things are left out on purpose because they would let a query or an asserted sentence run arbitrary code (`cyc-evaluate-subl`, `#$performSubL` and similar).

## Clyc compared with Cyc

How far each part of Clyc is from the OpenCyc 4.0 server. The percentages are estimates from the comparison tests and from counts of what is defined, not measurements. This table is brought up to date with the work; last revised 2 January 2027.

| Component | OpenCyc 4.0 | Clyc now | Estimate |
|---|---|---|---|
| KB load | full KB | full KB in about 1 s, same counts (188,111 constants, 48,238 NARTs, 1,889,842 assertions) | 100% |
| Taxonomy (isa, genls, genlPreds, genlMt, disjointness) | complete | matches the server on the tests; `#$disjointWith` listings agree for 60 of 60 random collections (collections a `#$rewriteOf` fact makes equal, declared exceptions and co-extensional collections as the server has them); the taxonomy caches are used and kept up on every change; the explaining functions show the server's own chain of links: `why-genl?` for 50 of 50 random pairs, `why-isa?` for 60 of 60, `why-collections-disjoint?` and `why-not-isa?` for 71 of 90 (the rest pass through a collection with over a thousand specs, whose links the server holds in another order than its dump). Open besides: `all-not-specs`, whose search Cycorp stripped | ~99% |
| Canonicalizer and well-formedness checks | complete | matches on almost all test lines (what is stored of sentences with something to simplify agrees in all 60 shapes tried); a sentence built from the argument types of each of the KB's 10,438 predicates is judged well formed or not as the server judges it in all but 5 cases | ~97% |
| Removal modules (answering single literals) | 461 registered | 704 registered (151 of them extension modules), 616 complete; several of the server's modules replaced by Clyc's own; every predicate with a typed argument, asked without rules, answers as the server does on 99.9% of about 43,000 questions | ~90% |
| Planner (join order, rule depth, tactics) | complete | rebuilt from the server's behaviour, with tactics and costs compared query by query (for single literals 5 of 282 problems still differ, for closed literals 13 of 92); the tactics of conjunction modules are rebuilt for the seven the server uses on the tests (two that answer, four that prune, and the one that merges two literals of a strictly functional predicate), with the join orders that go with them; most answers agree, a few join-order cases differ; a question asked for its answers a few at a time stops for the server's reason at each step (`:exhaust` while a part still waits for rule depth), takes the rule steps when continued at a greater depth, and is refused when it cannot be continued, as there; a query property the server does not know is refused as there; where one literal of a join is wide open (`(#$comment ?X ?C)`) the server gives up and Clyc answers, on purpose | ~90% |
| Backward rules | complete | work with depth limits, also for rules that conclude `#$isa` and `#$genls` (by query property or by a mark on the collection); rule depth is counted literal by literal through joins, and one conjunction reached in several ways is one problem; a rule whose pragmatic requirement cannot be met is left out, so open one-rule-step questions finish in seconds and match the server's answer counts on about 600 random questions, and on 115 with two rule steps (24 random families of questions, about 9,800 in all, were compared on 2 January; nineteen faults found and fixed, two of them false answers: any two individuals were related by `#$broaderTerm` after one rule step); a few order-dependent differences | ~93% |
| Assert, unassert, kill, type checking | complete | work, compared step by step with the server; the argument check agrees on 2,700 random checks, also for relations of variable arity; collections named by function terms, `#$Kappa` predicates and the mixed inter-argument constraints included, also inside rules; exceptions and pragmatic requirements in every shape of condition; sentences about several assertions at once; `#$admittedSentence` and `#$admittedArgument` agree with the server on 99.7% of 22,000 cases drawn from every binary predicate; a sentence asserted and unasserted for each of 10,441 predicates returns the same and adds the same number of assertions (hooks and forward rules included) in 10,433 cases; 550 terms killed one after the other take the same numbers of assertions, function terms and deductions with them in 546 cases, and 1,000 stored facts and 551 stored rules (140,000 conclusions withdrawn) unasserted one after the other take the same with them in every case; 200 merges of like terms change the same numbers in 189 cases (190 of a second 200; 126 of 127 merges of ordinary terms); 1,000 random new taxonomy and argument-type facts between existing terms are taken or refused alike and draw the same conclusions in every case | ~97% |
| Forward inference and truth maintenance | complete | work; random-network tests mostly agree line for line, also with pragmatic requirements, assertion strengths and negated facts; the largest count difference of the rule sample is traced to the server (it cannot type a string where the KB names a definition its image lacks); four sweeps of forward rules asserted into the real KB (200, 200, 114, 70 and 102 rules) agree with the server on the counts of assertions and deductions made, stored HL supports included, for 200, 198, 111, 66 and 101 | ~93% |
| Microtheories and time | complete | work: rules and facts at different times, granularities, open-ended intervals, the stored form of a microtheory with dimensions (random-network tests agree line for line) | ~95% |
| API servers (text and CFASL) | complete | both work; the Java client runs unchanged, and can cancel or abort a running request | ~92% |
| API functions | about 3,100 names in its tables; 494 of them are internals of its Lisp runtime and 415 are pages of its browser, which leaves about 2,200 | every function the Java client library sends is defined, with ten that the OpenCyc server itself lacks (the one that imports an OWL file is left out). Of the about 2,200, 1,969 are defined (counted by asking the server about every name Clyc defines). Every one that changes nothing was called on both systems with several kinds of argument (4,445 calls, 4,276 the same; the rest are mostly the server answering for an argument of the wrong kind), and a request with the wrong number of arguments is refused as there. about 320 of those defined do nothing on the server either (30 of them page handlers of its browser tools, which give NIL when called through the API) (a fixed answer, also one that depends only on the kind of an argument, an empty iterator of a KB store OpenCyc lacks, or an error from a piece left out of it) and are defined to answer the same, checked by 1,809 calls; no function the KB itself calls by name is among them unless it is a pure no-op. About 340 are missing: about 115 that read files, fetch from the network or start programs, left out on purpose; the lexicon and paraphrase internals, scheduled queries, proof views and the test harness. Regular expressions are matched in Java's syntax, as on the server (105 of 105 patterns). | ~89% |
| KB browser | full web browser | simpler browser: terms (also as seen from one microtheory), assertions, microtheories, hierarchy and full lists of what is above and below, a hierarchy browser for any binary predicate, what a term inherits from what is above it, search, query with the query tool's inference parameters, edit forms (assert, unassert, change an assertion's sentence, microtheory, strength or direction, reassert, create, create an instance, a spec or a similar term, kill, rename, merge; a refused assert says why), the list of changes made, a term's assertion history and the assertions of a day; of Cyc's tools KE Text (a batch of changes written as text), hypothesize, template-based batch entry, documentation and facets of a term, assertions in English, the inference tree of a query, applicable relations, justification, recreate, display by date, options, the alphabetical index, name completion, history, find assertion, WFF check and index overlap | ~90% |
| Journal, saved worlds, dumps, text export | transcripts, dumps | journal, worlds, `ke-assert` export, and a writer of KB dumps that Clyc and the OpenCyc server both load, changes included | ~92% |
| KB hooks and the other Lisp functions the KB names (`#$afterAdding`, `#$afterRemoving`, `#$defnIff` and its fellows, `#$evaluationDefn`) | 707 function names in the KB, of which the server itself defines 522 | 513 of those 522 defined. Read the figure with its parts: 427 do the work the server's do (every definition test, 205 of 227 evaluation functions, the hooks that change the KB or the type checker's tables); 73 are `#$afterAdding` and `#$afterRemoving` hooks whose whole work in Cyc is to keep an engine cache or a table of the lexicon, of English generation or of the reformulator that Clyc does not have (its own caches are cleared on every change), and they do nothing here, which is what passing over an undefined hook did; 13 are evaluation functions that give no value on the server for anything asked and give none here, six of them functions of the lexicon, which is empty in OpenCyc (`larkc-cycl/kb-hooks-nocache-clyc.lisp`). Of the 9 others, 7 are left out on purpose (they would let a query run Lisp, read a file or fetch from the network) and 2 evaluation functions are not written. The predicates concerned are asserted and unasserted in five step tests with the same answers. The list, name by name: `docs/kb-hooks.md` | ~98% |
| Beyond Cyc (extensions, switchable) | not there | units of measure, the order of events from dates, time relations from time relations, tables outside the KB (SKSI); see below | - |
| English generation and parsing | the OpenCyc release: names, 139 sentence templates (`#$genFormat`, 56 of them for predicates that have facts), strings to terms; its lexicon is empty (no `#$denotation`, no parts of speech) and it has no sentence parser (`cyclify`, `parse-a-sentence-completely` and the rest are not in it). Cyc with its lexicon and parsers does far more | **generation**: a term's name as the server's (734 of 734); a sentence from a template of the KB as the server's wherever the server's is sound (80 of 163 identical; in the others the server leaves a gap, writes "#$and holds of The Coordination Set", or names a function term word by word); Clyc's own templates for the other 140 predicates that have facts and for the 33 most used functions with no string, "a" or "an" by sound and plurals by rule: of 300 facts drawn at random 279 come out as plain sentences (the server: 38, the rest "#$broaderTerm holds of The Coordination Set ..."). **parsing** (new, the server has none): the same templates read the other way, `parse-english`: of 430 KB facts written in English 396 are read back as the same fact (92%), rules, negation and function terms included; `ask-english` answers a question in English. No lexicon: no verb is inflected, and English that follows no template is not understood | ~85% of the OpenCyc release; a small part of Cyc with its lexicon |
| External sources (SKSI) | vocabulary in the KB only; OpenCyc 4.0 has no SKSI code (every SKSI function is undefined there) | as an extension, written from the KB's own descriptions: a source described with `#$fieldDecoding` and `#$meaningSentenceOfSchema` answers questions from a CSV file, an RDF file (N-Triples), a table in memory, a Lisp function that fetches rows, or a table of a SQLite, PostgreSQL, MySQL or MariaDB database (drivers of Clyc's own, read only, encrypted with TLS on request), or the triples of a SPARQL endpoint, joined with KB facts, also where a row's meaning depends on a condition (tables of triples); a source can be asked alone or left out (`#$sourceSentence`, `#$kbSentence`, `#$sksiUnknownSentence`), can be said to know the whole of a predicate, and its place can be read from the KB's own description; a conjunction of literals of one database (one table or several) or one endpoint, with comparisons, goes to the store as one SQL or SPARQL statement, and one over files or tables in memory is joined by hashing; the KB's source comparisons (`#$sksiEquals`, `#$sksiEqualsAny`, `#$substring` and the like) are checked on the rows and `#$sksiModulesDoomedUnlessArgBound` is honoured; rows can be asked for as they are (`#$rowInSourceClaims`, `#$fieldValue`); `#$fieldEncoding` code mappings (`#$usesMapping`, `#$codeMapping`), dates (`#$SKSIDateDecodeFn`) and object-defining schemas (`#$schemaIsa`, `#$SourceSchemaObjectFn`) are used; a CSV or N-Triples file on a web server is a source; no pages read by a parsing program the KB names, no writing | ~93% of full Cyc's SKSI |

For the core that most use depends on (load, query, change the KB, serve clients) Clyc is at roughly 90% of the server's behaviour. Counting everything, including language, SKSI, hooks and the long tail of utility functions, it is nearer 70%.

## Planned enhancements

Matching Cyc comes first. After that, Clyc is to go beyond it in places where OpenCyc gives no answer today. The plan, in order:

| Phase | What | Size |
|---|---|---|
| 0 | A switch for extensions, so that they never disturb the match with Cyc (on by default; the server comparison tests turn them off) | Small |
| 1 | Units of measure: conversion facts for length, mass, area, volume, speed, energy and more; compound and prefixed units; sums of mixed units; temperature offsets | Small |
| 2 | The order of events worked out from their dates | Small |
| 3 | Qualitative reasoning about time and space by constraint networks: Allen's interval relations first, then regions (RCC-8), then compass directions | Large |
| 4 | Metric time: durations and gaps between events, as ranges where exact values are not known | Medium |
| 5 | Rising and falling quantities, reasoned about without numbers | Medium |
| 6 | Abduction: the smallest sets of assumptions that would make a question provable, offered as its own function and never mistaken for an answer | Large |
| 7 | Step-by-step explanations of answers, and a report on the quality of a KB (rules that can never fire, rules covered by others, contradictions) | Medium |
| 8 | Optional: private forks of a shared KB, importers for WordNet and OWL | - |

Phases 0 to 3 are decided; phases 4 to 8 will be looked at again after them. The rules for all of it: an extension is anything Cyc does not answer and is marked as such in the source; it uses Cyc's own vocabulary where that exists; it goes in new files, not in the ported ones; added facts live in their own microtheory; and nothing may let a query or an asserted sentence run code. Each phase comes with general rules that use it (OpenCyc has only about 800 rules for 1.9 million assertions) and with as many "must give no answer" tests as positive ones.

Built so far (28 December 2026), each with a test of its own that checks the answers by a separate reckoning:

- Phase 0, the switch: `*clyc-extensions*`, `tools/clyc.sh --no-extensions` and `--extensions=LIST`, fact files in `kb-extensions/`. Every comparison with the server runs with the extensions off.
- Phase 1, units of measure (on by default): 95 conversion facts, prefixes and `#$PerFn` worked out from the way a unit is written, temperature scales with their zero points. `tools/tests/unitext-test.sh`, 232 of 232.
- Phase 2, the order of events from their dates (on by default): an event of 1999 ends before one of 2005 starts, of two events of 1999 nothing is known, and the answer rests on the date facts. `tools/tests/evdateext-test.sh`: 690 answers forced by the dates, 690 given, none wrong.
- Phase 3, relations of time from relations of time, of place from relations of place, and compass directions (off by default until the full regression has run with it in the image): a constraint-network engine whose tables (Allen's thirteen interval relations, the eight of RCC-8, nine compass directions on two axes) are worked out from models and checked against their laws and the published tables, tied to Cyc's predicates; south, west, southeast and southwest become the converses of north, east, northwest and northeast, which OpenCyc says in words but does not do. Each checked by trying every arrangement the facts allow: time, 1,233 answers forced, 1,233 given, none wrong (the OpenCyc server finds 598 of them); place, 424 forced, none of the added answers wrong; compass, 948 forced, 948 given, none wrong. The compass part reads directions on a flat frame, an idealization described in `notes/extensions.md`.
- Outside the phases, tables outside the KB (SKSI; off by default): a CSV file or a table in memory, described in the KB with Cyc's SKSI vocabulary and attached from Lisp, answers questions as if its rows were assertions. A table of a SQLite file or of a PostgreSQL, MySQL or MariaDB server is a source too, through drivers written here (read only, connected only to what is named at the Lisp prompt; the triples of a SPARQL endpoint likewise; `tools/tests/sksidb-test.sh`, 469 of 469 against all five). A source may also be a Lisp function that is given what the question fixes and returns rows, so any store Lisp code can read becomes a source; `sksi-sql-select` writes the SQL for one. `tools/tests/sksiext-test.sh`, 209 of 209.

See `notes/extensions.md` and the section "Beyond Cyc" of `docs/using-clyc.md`.

## Activity

This is a very active repository. The fork began on 21 December 2026 and had about 1,200 commits in its first twelve days, on top of the 27 of the original project. Work goes on daily: a fault is found by comparing with the server, followed down to its cause, fixed, and the test that showed it is added to the regression set. Expect frequent changes to the engine, the tests and the notes.

## Where to start

- [docs/manual/manual.pdf](docs/manual/manual.pdf): the tutorial and user manual. Six lessons, a reference part, a quick reference, a glossary and an index. Its examples are run by `docs/manual/run-examples.sh`, which writes the output into the text.
- [docs/overview.md](docs/overview.md) and [docs/tutorial.md](docs/tutorial.md): what Cyc and Clyc are, for a newcomer, and a first session to type in.
- [docs/using-clyc.md](docs/using-clyc.md): the user guide. Starting Clyc, loading the KB, queries, changing the KB, the servers and the browser, and the test scores.
- [notes/status.md](notes/status.md): what works, what does not, and which code is new and not ported.
- [notes/](notes/): the working notes, by topic (the planner, removal modules, KB editing, how the server is probed, the recurring kinds of port bug).
- [docs/api-reference.md](docs/api-reference.md) and [docs/hl-module-status.md](docs/hl-module-status.md): every API name and every inference module, generated from the running system.
- [docs/ai-docs/README.md](docs/ai-docs/README.md): documentation of each subsystem of the engine.
- `tools/clyc.sh` starts Clyc with the KB loaded; `tools/tests/` holds the comparison tests.

The OpenCyc 4.0 knowledge base is part of this repository: [kb/](kb/) holds the 65 files of the release's KB dump unchanged, as three `xz` archives of about 31 MB (Apache 2.0, Copyright Cycorp; `kb/LEGAL.txt`). The first build unpacks them into `kb/units/5022/` (607 MB), so a clone needs nothing else to run: no OpenCyc release and no Java. The OpenCyc server is needed only by the tests that compare Clyc's answers with it.

## License

Clyc is licensed under the GNU Affero General Public License v3. Some files derive from LarKC's Apache v2 licensed files, with the modifications licensed under the AGPL v3.

The AGPL is the most forced-open major license of which we're aware. If there was a standardized "no commercial use allowed" open source software license[*], we would use it here to respect Cycorp's commercial interests. The Clyc developers have no affiliation with Cycorp, its employees, or its customers.

[*]: Creative Commons is [not recommended](https://creativecommons.org/faq/#can-i-apply-a-creative-commons-license-to-software) for software, and does not mandate making source code available.

This fork continues under the same licence.

## The original project

The sections from here to "Requirements" are the original author's, kept as written. They describe the project before this fork; its status and plan are history now.

### Project intent

The primary purpose of Clyc is to explore the internals of Cyc, a uniquely mature and scalable commercial inference engine, from its only known open source release. Cycorp donated source code portions of a [circa 2009 Java version of Cyc](https://sourceforge.net/p/larkc/code/HEAD/tree/trunk/platform/src/main/java/com/cyc/cycjava/cycl/) to the Large Knowledge Collider project ("LarKC", [larkc.eu](https://web.archive.org/web/20141217165050/http://larkc.org/) archived), released under the permissive Apache License 2.0.  Random documentation publicly found on cyc.com (live or through archive.org) is also consulted.

This native Common Lisp version will be refactored, documented, and modernized yielding a much smaller and easier to modify system. It should also run inferences faster than the layered and semi-interpreted Java version, which emulates a Lisp-like environment (SubL).

100% compatibility with Cyc is not sought, and this will not be a drop-in replacement for any of Cycorp's offerings, but rather a reimplementation of open source raw inference tools. The Cyc "common sense" knowledge base is also not open source, nor available to or through this project, beyond the minimal ["cyc-tiny"](https://sourceforge.net/p/larkc/code/HEAD/tree/trunk/platform/src/main/resources/cyc-tiny/) subset included in LarKC. However, OpenCyc's larger KB subset is also Apache licensed and will be integrated into Clyc at some point.

"Clyc" is pronounced `klaɪk`, as if "clock" rhymed with "like".

### Status before the fork

All of the files have been converted to Lisp. The project loads without errors and with many warnings, but has not been tested much.

AI has been used to create initial [comprehensive documentation](docs/ai-docs/README.md) covering all systems, their features, purpose, and uses.

Many of the macro sites remain expanded as they were in Java, and need to be reconstructed back to their macro call forms. References to dynamic variable bindings can usually roughly indicate which macro is in use, and many of the defmacros have already been reconstructed.

The original LarKC distribution has most of its Cyc source code in a flat directory, which is reflected here in `larkc-cycl` (named after the `com/cyc/cycjava/cycl/` originating directory). This will be reorganized after things are up & running.

The `cyc-testing` directory contains test harness & registration, but no actual test function bodies.


### Plan before the fork

**Change of plans:** Now that the code is fully ported back to Lisp, and has good system documentation to work from, I would rather seek to reimplement Clyc than getting the low level details of the current port debugged and working. This would eliminate weird Java/SubL concessions, get rid of obvious technical debt, eliminate programming styles catered to hardware limitations, and take better advantage of modern tools. I haven't decided either way on this yet. Community feedback is welcome.

1. Convert code as-is to loadable, hopefully runnable Common Lisp
  - leave as-is dependency ordering problems, repetitive complexity, orphaned vars/funs, etc
  - implement basic stdlib file, thread, networking, etc functions from SubL and/or Java layers
  - sparingly prune code that references missing-larkc features to untangle some problematic dependencies and references
  - hopefully get cyc-tiny .cfasl files loading and assertions & queries working at this stage, even if manual intervention is required
2. Resolve load order dependencies
  - finish & use cross-referencing tools
  - hoist necessary declarations and move some functions around
  - organize into subdirectories
  - maybe eliminate degenerately small functions to make source code more orthogonally readable
  - hopefully load & operate without any warnings at this stage
3. Refactor
  - utilize lambdas and closures instead of toplevel `-INT` DEFUNs, symbolic function names, and dynamic bindings
  - reevaluate what macros should be written and where they're needed
  - separate intended-public APIs from internal functions based on the Java declarations
  - apply deprecations, eliminate redundancies, and pare down protocols
  - create more technical documentation
4. Profile and optimize particularly egregious sections
  - major refactoring of algorithms and infrastructure is allowable
  - eliminate some source-heavy optimizations that might not be necessary on modern hardware
5. Add new code, including based on commented-out function/macro names

## Requirements

Clyc currently loads only on SBCL, as a small number of its extensions and low-level implementation details are used. In the future these dependencies could be refactored out as the codebase matures past the specifics of the initial direct port, or else portability shims for other Common Lisp implementations will be added.

Compilation warnings can be made visible by evaluating the following before quickloading:

```
(setf quicklisp-client:*quickload-verbose* t)
```

[The modern Common Lisp + Quicklisp modus operandi is to add a symlink in `~/quicklisp/local-projects/` to projects like Clyc, and run `(ql:quickload "clyc")` from the REPL to load a project.]

## General Mechanism Notes

`Disk persistence` - KB CFASL files can be read, but writing is missing-larkc. A `cyc-tiny` bootstrap KB is included in LarKC, but that will never expand on-disk. Everything ends up RAM-resident only.  
`Transcripts` - no actual output or evaluation code, just skeleton.  
`cyc-testing/` - Test harness & registration, but no actual test function bodies.  
`Hash functions` - CFASL doesn't store hash values, so we can defer to SBCL `sxhash` and still load abitrary saved KBs.  
`Worlds` - There doesn't seem to be any notion of a single-file world export, just a directory of fine-grained cfasl files.  
`SKSI` - Not included, a very minimal set of hooks remains.  
`CFASL compression` - Not included. Definitions for compression tags remain.  
`Janus` - Not included. A framework for recording & playing back inference for testing?  

## Data Structures

*These are listed by their* `.java`/`.lisp` *filenames.*

`tries` - Character-based trie used to intern and prefix-complete Constant names from strings.  
`id-index` - Key/value storage with incrementally allocated integer keys.  Backed by a vector, which can be grown, with a hashtable storing entries whose keys are out of range.  
`set` - Wrapped set-contents for some reason, maybe for its cfasl interface? Replaced with a key->key hashtable implementation.  
`cache` - A hashtable with LRU discarding to keep a fixed size. (LRU discarding might be missing-larkc)  
`queue` - A FIFO queue (cons-backed), and a priority FIFO queue (b-tree backed).  
`binary-tree` - A standard binary tree, and an AVL tree which is missing-larkc.  
`stacks` - A LIFO stack which also maintains a count of elements.  
`deck` - A push/pop interface manually dispatched to either a queue or stack.  
`fvector` - file-vector, an indexed on-disk array of arbitrary-length elements. However, writing seems to be missing-larkc.  
`kb-object-manager` - In-memory cache for a fixed percentage of a `fvector`. Forms the basis of most high-level storage.  

### Deprecated

`dictionary` - Key/value storage backed by an a-list when small, and a hashtable when large. Elided in preference to standard hashtables.  
`keyhash` - A set, stored in a manually-implemented hash table so as not to store a value. Elided in preference to standard hashtables.  
`set-contents` - A set, stored in a list when small, keyhash when large.  Converted to use only a hashtable backend, though should be deprecated in favor of `set`.  
`fraction-utilities` - Elided, since CL already natively supports rational numbers.  

### Files Exist But the Implementation is missing-larkc

`bijection` - A key/value mapping that also supports reversed value→key lookups.  A-list for small maps, pair of hashtables for large maps.  No given implementation, but can be easily recreated.  
`shelfs` - Some data container that supports "finalize", "rearrange", "bsearch", etc.  
`glob` - Some dual-indexed data container.  
`bag` - A multi-set. Possible to recreate.  
`accumulation` - A data accumulation interface that can append its values to various different concrete datastructures.  Probably reconstructable.  
`red-`* - Some form of generic on-disk data repository, maybe similar to the Windows registry?  
`file-hash-table` - On-disk key/value store. Huge function list.  
`sparse-matrix` `sparse-vector` `heap` - Self explanatory.  
`sksi` - General architecture for inferring over external data sources.

## Utilities

`structure resourcing` - Object pooling for reusing structure instances. Generally missing-larkc, but took a while to figure out what the term meant.  
`cfasl` - Serialization & deserialization tools.  
`memoization-state.lisp` - Memoizes function calls.  
`special-variable-state.lisp` - Snapshots a list of CL special variables.  
`misc-utilities.lisp` - Startup code.  

## Syntax & Semantics

### Constant syntax

The `#$` prefix is a Lisp reader macro prefixing CycL constants. In CycL source code, the prefix is not used, just the bare name. However, in documentation, `#$` is often included to be explicit about a symbol being a literal constant.

#### Conventions

Constant names are in `CamelCase`, with the first letter usually capitalized, except for predicates & relations, which start lowercase.

`Fn` suffix for functions
`Mt`|`PSC` suffix for microtheories/problem solving contexts
`The` prefix for literal collection constructors, e.g. `(TheList 1 2 3)`, `(TheEmptyList)`

### Variable syntax

Variables are symbols prefixed with `?` in CycL source code as well as in Lisp, and are by convention uppercased as the default Lisp reader would do.

`?VAR` prefixing a number is an internally generated variable name, usually generated by canonicalization to explicitly bind values together.

A `??` prefix is for a "don't-care" variable, which won't be unified with other occurrences of that same `??`-prefixed variable names, effectively ignoring that positional slot.

`:?` prefixing is used in some specialized contexts as Lisp keywords (TODO).

### Literal lists vs Function applications

All parenthetical expressions are considered function applications. Lists use the function `#$TheList`, sets use `#$TheSet`, etc.

```lisp
(MotherFn Bart)             ;; Application of MotherFn
(TheList MotherFn FatherFn) ;; List of functors
```

### Functions, NARTs, NAUTs, and TOUs

NAUTs are list-shaped Function expressions, `(functor arg1 ... argN)` indicating a derivation of a referred value, while NARTs are internal opaque singleton objects that reify occurrences of the exact same NAUT expression.

In order for a NAUT to be reified, its functor must be reifiable (`(isa functor #$ReifiableFunction)`), and the NAUT must be "closed", meaning it contains no variables. Non-reifiable functors might be `#$EvaluatableFunction`s like `#$PlusFn` which performs arithmetic on its arguments. Its referent is just a calculable number that doesn't need to reference an object in the KB; it is self-describing.

When a NART is created, `(#$termOfUnit NART NAUT)` is asserted, canonically signifying the reification in CycL. As NART objects are used, their syntactic expansion is available via this association. The SubL tracks a `*tou-mt*` which defaults to `$#BaseKB`, and asserts generated TOUs into this MT. This may be overridden to store TOUs in other MTs, but it might not be fully supported.

While many functions might evaluate to the same conceptual object (for instance, `MotherFn` for different siblings all point to the same mother), NART reification does not reflect the referred value of the function, but rather the NAUT shape itself. Each sibling's `(MotherFn sibN)` NAUT gets its own NART. The equality between different NARTs' evaluations is not tracked by the reification. `equals` assertions bind the equality of shared-referent NARTs as well as the referent itself. For example:

```lisp
(equals (MotherFn Bart) (MotherFn Lisa)) ;; Different NARTs, same referent
(equals (MotherFn Bart) Marge)           ;; Equating a NART to a referent.
```

NAUTs may nest any other FORTS (constants, NARTs) inside them, except circularly. A NART is considered "dependent on" any FORTs inside its respective NAUT at any depth. The functor is also included in this. e.g. `(BirthplaceFn (MotherFn Bart))` is dependent on 4 FORTs: the 3 symbolic terms, and the NART for `(MotherFn Bart)`. `(YearFn 2000)` is only dependent on `YearFn`, as `2000` is an integer and not a CycL named constant.

Syntactically, NART objects simply print as their NAUT. There is no visible distinction for a NART in CycL, it is effectively an internal optimization.

## Glossary

**Cyc:**  
`Term` = a constant, NAT, variable, others.  
`Constant` = atomic vocabulary word, in a flat global namespace.  Prefixed with `#$`.  
`Predicate` = relationship between constants, itself named via constant starting with a lowercase letter.  
`Sentence` = cyc s-expression, including logical connectives and predicates.  
`Assertion` = KB storage item comprising a sentence, microtheory, truth value, direction, support.  
`Logical Connective` = `#$and`, `#$or`, `#$not`, `#$implies`, etc.  
`Rule` or `Conditional` = an `#$implies` sentence.  
`Microtheory` = a partition of a KB that can be independently scoped in & out of inferential visibility.  
`Arity` = the number of terms in a predicate not including the first (the operator).  
`Sequence` = a cons list.  
`Sequence term` = a term holding the remainder of a sequence, as in a dotted list. Also `sequence variable` if the term is a variable.  
`Shell` = an empty structure for KB content, lazily filled and LRU cached from CFASLs.  
`Def` = a filled structure with KB content, referenced by a shell.  
`Cyc API` = a subset of SubL which is intended to be the public API. It is not a separate language. The actual validation of the Cyc API subset is missing-larkc, but all the API declarations are present.  

**Inference:**
`Removal` = directly answer a query literal with bindings, removing that literal from the query.  
`Transformation` = substitute a query literal with an antecedent expansion or alternative, to explore finding other query strategies.  
`Productivity` = an estimate for the number of results an inference module will produce.  

**Clyc:**  
`missing-larkc` = specific term for things in Cyc that were not provided to the LarKC project, distinguished from unimplemented or unfinished things in Clyc.  

## Acronyms & Abbreviations

`MT` = MicroTheory.  
`PSC` = Problem Solving Context, related to which microtheories are in view.  
`GAF` = Ground Atomic Formula, a sentence that contains no variables or logical connectives.  
`NAT` = Non-Atomic Term, a parameterized function representing a term. `(#$FruitFn #$AppleTree)` is the collection of fruit from apple trees, as opposed to the atomic term `#$Apples` or something.  
`NAUT` = Non-Atomic Unreified Term. A function NAT, before reification, having only the Fn and args.  
`NART` = Non-Atomic Reified Term. Internal identifier that a NAUT resolved to.  
`TOU` = Term Of Unit, predicate that maps a NART to a NAUT.  
`FORT` = First-Order Reified Term, which is a constant or a NART, both singleton identity-comparable objects.  
`WFF` = Well-Formed Formula.  Arity, argument types, connectives, MT it's in, semantics are all checked, valid, and coherent.  
`EL` = Epistemological Level, expressive human-editable form.  
`HL` = Heuristic Level, efficient low-level form.  
`TL` = Transcript Level, a serializable transform of HL for transcripts.  
`SBHL` = Subsumption Based HL, meta predicates like `#$isa`, `#$genls`, `#$genlAttributes`.  
`FOL` = First-Order Logic, the full sentence style of EL.  
`CNF` = Conjunctive Normal Form, the style of HL. `(#$and (#$or ?term+)+)`, where terms may also be negated.  
`GUID` = Globally Unique ID, external identifier.  
`SUID` = (Serial? Scoped?) Unique ID, internal identifier, incrementing counter per type.  
`TV` = Truth value. Default or monotonically true or false, unknown truth, etc.  
`CZER` = Canonicalizer.  
`AT` = the `arg-type` mechanisms.  
`GT` = General Transitivity, the transitive predicate reasoning dispatch layer.  
`GHL` = Graph Hierarchy Link, the abstract general graph search infrastructure underlying GT.  
`ASENT` = Atomic Sentence, a sentence that contains no variables or logical connectives.  
`KE` = Knowledge Editor, high-level API for KB modifications.  
`FI` = Functional Interface, older interface for KB operations, superseded by KE and Cyc API.  
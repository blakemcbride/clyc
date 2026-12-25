# Tests against the server and current scores

`tools/tests/run-all.sh` runs every test that has a saved server reference and prints one line each. The full regression (run-all plus the self-checks of `self-checks.md`) takes about 110 minutes. It is run only after a batch of fixes (about five source changes, or at the end of a session); after a single fix run the test that showed the fault and `run-all.sh quick` (a few tests of each kind) or one group: `run-all.sh answers`, `forms`, `steps`, `scen` or `misc`. Update the score here, and the row in `clyc/docs/using-clyc.md`, whenever one changes.

## Current results

- basic 93 of 95
- ruleq 5 of 6
- forall 23 of 28
- typing 24 of 24
- fnvar 32 of 36
- equals 33 of 34
- negisa 29 of 30
- sentarg 42 of 44
- reflexive 32 of 36
- disjoint 24 of 24
- wide 358 of 358
- wide2 178 of 178
- collfns 27 of 30
- pairs 138 of 139
- pairs2 122 of 139
- tvap 63 of 63
- ternary 58 of 58
- negs 146 of 146
- wrules 89 of 89
- prules 74 of 78
- modinc 35 of 37
- setfns 43 of 44
- timepreds 175 of 175
- timepreds2 33 of 33
- evaluate 246 of 250
- evaluate2 123 of 123
- evaluate3 43 of 43
- evaluate4 21 of 21
- defns 35 of 52
- modules 157 of 160
- lookup 181 of 181
- rules1 181 of 181
- rules2 180 of 181
- joins 99 of 181
- triples 111 of 130
- mtrules 98 of 102
- negjoins 117 of 120
- exjoins 115 of 120
- metapreds 194 of 198
- evalpreds 45 of 46
- istopen 18 of 18
- modex 137 of 138
- modex2 54 of 56
- tvaopen 101 of 101
- fortdefn 33 of 33
- negeval 45 of 45
- notgenls 60 of 60
- notgenlpreds 59 of 60
- notexists 22 of 24
- nearrev 19 of 20
- quoted 22 of 22
- fcp 49 of 49
- notadm 36 of 38
- api 91 of 92
- api2 140 of 140
- api3 80 of 80
- api4 39 of 39
- api5 25 of 25
- api6 43 of 53
- mts 176 of 179
- timemt 28 of 28
- mtunion 46 of 46
- qprops 60 to 62 of 65
- inbase 482 of 486
- inbase2 644 of 651
- inbio 482 of 486
- inbase3 181 of 181
- assert 21 of 21
- nart 10 of 10
- hooks 6 of 6
- preds 18 of 18
- terms 17 of 17
- forward 6 of 6
- forward2 14 of 14
- chains 14 of 14
- edit 8 of 8
- rulekinds 16 of 16
- skolems 16 of 16
- directives 21 of 21
- badasserts 43 of 46
- transkinds 14 of 14
- fwdkinds 16 of 16
- relfam 16 of 19
- commkinds 10 to 13 of 13
- metafam 9 of 9
- negfam 10 of 10
- posfam 9 of 9
- mtfam 10 of 10
- fnfam 7 of 8
- tmsfam 10 of 10
- rulefam 7 of 8
- typefam 13 of 13
- typefam2 7 of 7
- typefam3 7 of 7
- colfam 9 of 10
- qfam 9 of 9
- apifam 8 of 8
- tvafam 7 of 8
- strfam 7 of 7
- killfam 9 of 9
- sdcfam 11 of 11
- quotfam 6 of 6
- kernfam 6 of 6
- timefam 8 of 8
- asrtfam 3 of 3
- metamt 6 of 6
- namefam 3 of 3
- storfam 8 of 8
- argfam 8 of 8
- setfam 6 of 7
- eqfam 7 of 7
- hierfam 8 of 8
- hookfam 9 of 9
- exfam 6 of 6
- ctlfam 7 of 7
- strenfam 6 of 6
- contrafam 7 of 7
- inhfam 7 of 7
- symfam 7 of 7
- fwdfam 7 of 7
- famscen 9 of 9
- geoscen 7 of 8
- defscen 8 of 8
- bigscen 10 of 10
- taxscen 16 of 16
- orgscen 11 of 13
- shopscen 13 of 13
- calscen 11 of 11
- viewscen 13 of 13
- partscen 10 of 10
- accscen 10 of 11
- zooscen 9 of 11
- fwdscen 11 of 11
- tripscen 8 of 10
- crsscen 9 of 10
- synscen 40 of 41
- seqscen 23 of 24
- edscen 18 of 18
- numscen 24 of 24
- liftscen 29 of 29
- excscen 14 of 14
- strscen 28 of 29
- datescen 28 of 28
- argscen 18 of 18
- listscen 28 of 28
- macscen 23 of 24
- retscen 48 of 48
- aggscen 39 of 39
- colscen 31 of 31
- hypscen 39 of 47
- eqscen 33 of 39
- typscen 13 of 16
- funscen 28 of 35
- unitscen 20 of 20
- timescen 20 of 23
- negscen 22 of 22
- propscen 27 of 34
- abdscen 32 of 41
- rwfam 13 of 13
- fwdnegfam 15 of 15
- fifam 6 of 6
- orgscen 11 of 13
- paraphrase 29 of 29
- macros 29 of 29
- browser 28 of 28

## How the test scripts work

`answers-test.sh NAME` compares whole answers for the sentences in `NAME-queries.txt` with `NAME-server.txt`; `forms-test.sh NAME` compares the values of the forms in `NAME-forms.txt` with `NAME-server.txt` (the `api` set: 92 calls of plain API accessors; 44 of them, `comment`, `isa`, `min-isa`, `genls`, `specs`, `instances`, `arg1-isa`, `constant-apropos`, `cyc-query` and others, had no body in the port and are new in `api-functions-clyc.lisp`; the `api2` set: 140 calls of the 280 or so further functions in `api-functions2-clyc.lisp` and `api-functions3-clyc.lisp`, the set and predicate hierarchy tests, lookups by microtheory, the `gt-` family, constant names, `fi-` and the editing functions; then the `api3` set: 80 calls of `api-functions4-clyc.lisp`, SubL primitives, locks, processes, dictionaries, function-term tests, the most general microtheories of a link and continued queries; then the `api4` set: 39 calls of names the server has that were still undefined here (`bq-list` and relatives, `cdestructuring-bind`, `disassemble-integer-to-fixnums`, `phrase-for-mt`, `constant-via-star-completion`, `denots-of-string`), all the same; 149 of the 1,492 names in the API tables are still undefined, and of 70 of them the server was asked about it lacks most too (`boolean` cannot be defined: it is a Common Lisp type name); `cyc-true-subl` and `cyc-evaluate-subl` are left undefined on purpose, since a query could then run Lisp and the browser's query page takes no token; a form that signals an error on the server is saved as `:ERROR`); `steps-test.sh NAME` compares the lines `NAME-clyc.lisp` prints with `NAME-server.out`; either takes `--server` to ask the server again. `basic` and `ruleq` hold the queries of the older count-based files (`queries*-clyc.lisp`, `rules-clyc.lisp`), which remain. `tools/run-forms.sh FILE` rebuilds everything, loads the KB and evaluates one file (about 10 s); `tools/try-load.sh` does the same but stops at the first error with a longer backtrace. A constant name that is not in the KB drops the server into its debugger and the run hangs until the timeout; Clyc instead makes an empty constant silently, so check names against `opencyc-4.0-kb.lisp` first. Work on Clyc by fixing the first error and repeating. `tools/undefined-functions.txt` lists the 352 functions the port called but never defined (as of 2026-12-21; some are since fixed). About 200 of them were struct accessors whose `:conc-name` strings were lowercase; that is fixed.

## Scenario generators

To read a step test's differences item by item: `./steps-test.sh NAME > out.txt; ./cells-diff.py out.txt` prints, for each step that differs, the place of each differing item (from 0, in the order the generator made the step's forms) with the server's and Clyc's value, or what each side has alone when the values are lists of answers. Count the place off against the generator's list of questions.

`tools/tests/gen/` holds the Python generators of the scenario tests (moved there from a session scratch directory on 2026-12-24): `mk<name>.py` writes `<name>-steps.txt`, `-clyc.lisp` and `-server.subl` into `tools/tests/`. Each is `mkfamscen-head.py` (with its `name=` and `terms=` lines replaced and the `people=` line removed), then `<name>-body.py`, then `mkfamscen-tail.py`. `all.sh` there runs `run-all.sh` and every self-check, the full regression (about 105 minutes); `all40.out` is its last clean result, to compare the next one with:
`f(){ cut -c1-120 $1 | grep -v '^[SC] \|^LOST\|=>\|^MISS\|journal /tmp'; }; diff <(f all40.out) <(f new.out)`.

## Where the work stood on 2026-12-24 (evening)

- Last clean regression: `tools/tests/gen/all51.out` (copy: `all-last-clean.out`), image built at commit `ac73eef`, about 50 minutes. Against `all50.out`: the same, plus `javaquery` 12 of 12 and `javaaccess` 178 of 185 (the second Java batch, the client's unit tests and `fifam` were not yet in the lists), the two sweep errors from stripped call 5414 gone, `commkinds` 12 of 13 (it varies).
- Scenario areas tried so far are listed in `planner.md` and `modules.md`; pick a new one for the next scenario.
- Open, recorded and not chased: the recursive-rule depth table (`planner.md`), the unsteady join through collection-level facts (`zooscen`), a bounded existential in an antecedent (`synscen`), `(route . ?ARGS)` after a kill (`seqscen`).
- Frozen image (2026-12-25). Every test used to recompile Clyc before it ran (`run-forms.sh` calls `build-core.sh`), which was most of the time of a group run. `run-all.sh` and `gen/all.sh` now source `tools/tests/freeze.sh`: it builds the image once into `/tmp/clyc.frozen.*.core`, sets `CLYC_FROZEN_CORE`, and `run-forms.sh`, `try-load.sh`, `clyc.sh` and `convert-kb.sh` then use that image and build nothing. The quick group went from about 3 minutes to 58 seconds. A run on a frozen image is also not touched by edits to the source made while it goes on, so work can continue during a full regression; its first line names the commit the image was built at. A single `steps-test.sh` or `answers-test.sh` run by hand still rebuilds (set `CLYC_FROZEN_CORE` to an image by hand to avoid that). `run-forms.sh` now writes its loader to a file of its own (`mktemp`), so two runs no longer overwrite each other's `/tmp/clyc-dbg.lisp`.
- `tools/tests/java-query-test.sh` (12 of 12 since continuing and releasing an inference were added; 8 of 8 at first, in the `misc` group as `javaquery`; 2026-12-25): the OpenCyc Java client's query worker against Clyc's binary API (`CycAccess.executeQuery`, `DefaultInferenceWorkerSynch`, `isQueryTrue`), compared with lines saved from the real server (`java-query-server.txt`; make them again with the server started by `opencyc-4.0/start.sh` and `java-query-test.sh 3600`). With no argument it starts Clyc itself on base port 3640 and stops it by the pid on the port. What it took: `open-cyc-start-continuable-query` and `open-cyc-continue-query` (the server has them, LarKC does not), partial results (`post-task-info-processor-partial-results`, declared without a body), `(cyc-opencyc-feature)` T (with NIL the client asks for parameter descriptions and refuses every query property), and the CFASL output of keywords, common symbols and floats, all three stripped (30988, 30983, 30985): until then no API result with a keyword or a float in it could be sent at all.
- `tools/tests/java-access-test.sh` (178 of 185, `javaaccess` in the `misc` group; 146 at the first run, 2026-12-25): 185 `CycAccess` methods of the OpenCyc Java client found by name through reflection (`JavaAccessTest.java`), each printed on a line and compared with the server's (`java-access-server.txt`). What it found: every change the client makes is wrapped in `(with-bookkeeping-info INFO (clet (...) FORM))`, and the four macros of `cyc-bookkeeping.lisp` had been ported with their argument list in one pair of parentheses too many, so no create, assert or kill through the client worked; `new-constant-name-spec-p` was a stub that said yes to everything (the server: `:unnamed`, or two or more ASCII letters, digits, `-`, `_`, `:`); `generate-text-w/sentential-force`, `with-precise-paraphrase-on`, `omitting-hyperlinks-in-pph-html-mode`, `get-language-for-code`, `denots-mt-for-language`, `*pph-domain-mt*`, `*lexicon-lookup-mt*` and `equals-el?` were missing. Left: `getWhyGenl`, `getWhyIsa` and `getWhyCollectionsIntersect` name other links; `getArg2` gives another of several values; `(with-all-mts (all-dependent-specs #$Planet))` has two more on the server (the collection itself and `#$GasGiant`); `(canonicalize-term ''(F a))` reaches stripped code; `getSymbolValue` is refused by the server and answered by Clyc.
- `java-access-test.sh` is at 179 of 185 and `java-access2-test.sh` (a second batch of 91 calls, `JavaAccessTest2.java`, `javaaccess2` in `misc`) at 86 of 91, both 2026-12-25. The second batch found: `canonicalize-term` reached stripped code for any term with a function term in it (31100 in `reify-relation-functions`, reconstructed with `reify-functions-in`), which stopped `askWithVariables` and `getHLCycTerm`; `cyc-unassert` given an assertion in place of a sentence was a type error (it now removes that assertion; the server takes it and removes nothing). The scripts' `grep` is line-buffered: a run killed by a timeout used to lose every line. The server's API port answers before the server is ready (its network namespace forwards it), so wait about 40 seconds after `start.sh` before the reference run, and let one server end before starting another (port 3600 in use).
- `tools/tests/java-unit-test.sh [BASE|clyc [SECONDS [TEST ...]]]` (31 of 32, `javaunit` in `misc`; 2026-12-25): Cycorp's own client unit tests, `opencyc-4.0/api/java/openCycMaven/src/test/java/org/opencyc/api/UnitTest.java`, run one method at a time by `JavaUnitRunner.java` (a JUnit jar is taken from the Groovy installation). The server passes all 32. On Clyc the first run passed 5 and hung on the sixth; what each failure was:
  - `collection-leaves` took over a minute on `#$Animal` (12,000 specs compared pair by pair); now 0.4 s.
  - a predicate asked for a phrase on its own gets its `#$prettyString-Canonical` ("doer" for `#$doneBy`).
  - `query-results-to-xml-string` was missing; `put-api-user-variable` returns NIL.
  - backquote: the client sends `(read-from-string "...")` for a command with a backquote and wants a plain list back; Lisp's reader gives backquote objects that cannot be encoded, so such a text is read by `clyc-api-read-from-string`, which builds `append`/`list`/`quote` forms (`eval-in-api.lisp`). A request that still has the symbols `` ` `` and `,` in it is expanded the same way.
  - CFASL: vectors (bytes as opcode 26, others as 14) could be neither sent nor read; a symbol outside the Clyc package needed its package sent, which is stripped, so a client's own `defmacro` name could not be returned.
  - SubL operators for scripts: `define` (with `ret` anywhere in the body), `ccatch`, `cunwind-protect`, `cdo`, `csetf`, `pcase`, `cprogv`, `fwhen`, `funless`; `ignore` called as a function; `cpop` gives the rest of the list and `cand`/`cor` give T or NIL, as on the server.
  - Left: `testBinaryCycAccess3`, `all-dependent-specs`. Data from the server (`with-all-mts`): for `#$CanineAnimal` it has `#$Fox` (parents `#$CanineAnimal`, `#$Scavenger`), `#$Jackal` and `#$Coyote-Animal` (parents `#$CanisGenus`, `#$Scavenger`), `#$Caninae`, `#$AfricanWildDog` and the collection itself, and not `#$CanisGenus` (parents `#$CanineAnimal` and, redundantly, `#$Organism-Whole`), `#$Wolf` or `#$Dog`; for `#$Planet` it has `#$GasGiant`, `#$PlanetInTheSolarSystem`, `(#$SmallFn #$Planet)` and `#$Planet`, and not `#$TerrestrialPlanet` (a parent `#$RockyPlanetaryBody`) or `(#$LargeFn #$Planet)` (a parent `#$SpatialThing`). No rule tried fits all of these.

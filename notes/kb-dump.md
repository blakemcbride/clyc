# The KB dump: what the loader expects (for a dump writer)

Read from the loader (`larkc-cycl/dumper.lisp` and what it calls) and from the bytes of the OpenCyc 4.0 dump on 2026-12-28, for writing the dump writer that LarKC stripped (every `dump-*` function in `dumper.lisp:1432-1545` is a comment with no body). The writer is `larkc-cycl/kb-dump-writer.lisp` (`dump-kb`); see "State" at the end.

## General

- The dump uses internal ids as handles (no externalization, opcode 51 never appears). Keep `*within-cfasl-externalization*` and `*within-complete-cfasl-objects*` NIL when writing.
- Common symbols: `special.cfasl` holds a list of symbols (49 in OpenCyc 4.0; no NIL), and every other file is written with that list bound as the common symbols (opcode 50 + position). The live list is `(get-hl-store-caches-shared-symbols)`.
- Copyright: most files begin with one CFASL string; `load-copyright` accepts any string. Not in `kb-hl-support-indexing`, `rule-utility-experience`, `standard-kb-sbhl-caching-policies`.
- Never write into the directory the KB was loaded from: the running image reads it lazily. File names are made by plain concatenation, so a directory string needs its trailing slash.
- Shell ids are dense. Narts, assertions and kb-hl-supports get shells for 0..count-1 and deductions for 0..(index length)-1, all marked valid, so a killed object's id would come back as a bogus object: the writer must renumber. After a load the next id is count+1, so id `count` is a hole as soon as anything is added. Constants and unrepresented terms carry explicit ids but need complete index vectors.
- Iterate over the handle tables, not raw ids: looking up a killed id below the file-vector length reads its old record again.
- `cfasl-output` works for integers, floats, symbols, lists, vectors, strings, GUIDs, constants, narts, assertions, deductions, kb-hl-supports, clause-strucs, variables. Missing on 2026-12-28: hash tables (and so sets, dictionaries, keyhashes, indexes: all plain hash tables here; opcodes 18, 60, 61, 68 all read into one, a set as key -> T), SBHL links (90, 91: stubs), file-vector references (69), fort-id-index (99), tva-cache (96).
- Eager loading of an assertion that holds a clause-struc fails (`missing-larkc 11345`), so `assertion-index.cfasl` must be written and assertions loaded lazily.

## File vectors (a data file and its `-index` file)

- Index file: no header; entry n is 4 bytes, unsigned, big-endian, the byte offset of record n in the data file (`read-32bit-be`, `subl-support.lisp:488`; CFASL integers are little-endian). So at most 4 GiB of data.
- Data file: copyright, then records to the end. A KB-object record starts with its own id, which is checked on swap-in (`kb-object-manager.lisp:193`). Every id 0..N-1 needs an entry.
- Lazy files: assertion, deduction, kb-hl-support, indices (constants), nat-indices, nart-hl-formula, unrepresented-term-indices, sbhl-module-graphs.

## Read order and layouts

`load-kb` -> `kb-load-from-directory` -> `load-essential-kb`, `load-computable-kb`, `load-computable-remaining-hl`; then `load-kb-initializations`. `{...}` repeats to the end of the file; (c) is the copyright.

1. `special.cfasl`: (c), one list of symbols, read with no common symbols.
2. `constant-count.text`, `nart-count.text`, `assertion-count.text`, `deduction-count.text`, `kb-hl-support-count.text`, `clause-struc-count.text`, `unrepresented-term-count.text`: one decimal integer each.
3. `constant-shell.cfasl`: (c), count, {id, name, guid}. Eager.
4. Shells for narts, assertions, kb-hl-supports from the counts.
5. `clause-struc.cfasl`: (c), {id, cnf, list of assertions}. Eager.
6. `deduction.cfasl` + index: (c), {id, tv, supported object, supports}. The number of index entries is the number of deduction shells.
7. `assertion.cfasl` + index: (c), {id, formula-data, mt, flags, arguments, plist}. formula-data is a GAF formula, a CNF, or a clause-struc handle; flags: bit 0 gaf, bits 1-2 direction, bits 3-5 truth; arguments: asserted tokens and deduction handles; plist: `:assert-info`, `:dependents`, `:variable-names`. (`assertions-low.lisp:130`)
8. `kb-hl-support.cfasl` + index: (c), {id, argument, dependents}.
9. `bookkeeping-assertions.cfasl`: (c), number of predicates, each: pred, n, n x {arg1, arg2}; then three ignored objects. Eager.
10. `rule-utility-experience.cfasl`: no (c); count, {rule, considered, success}.
11. `unrepresented-terms.cfasl`: (c), {id, term}. Eager.
12. `indices.cfasl` + index (constants), `nat-indices.cfasl` + index, `unrepresented-term-indices.cfasl` + index: (c), {id, index}. An index is NIL, a list of assertions (simple), or `(count . table)` nested down to sets of assertions (complex; top test EQ). An unrepresented term whose index is NIL is deregistered by the loader.
13. `assertion-indices.cfasl`: (c), {id, index}, only assertions that have meta-assertions. Eager. (Not `assertion-index.cfasl`.)
14. `auxiliary-indices.cfasl`: (c), the unbound-rule index, one ignored object.
15. `bookkeeping-indices.cfasl`: (c), an alist ((pred . table arg2 -> set of arg1) ...).
16. `kb-hl-support-indexing.cfasl`: no (c); one table module -> mt -> tv -> term -> support(s).
17. `rule-set.cfasl`: (c), one set of rules.
18. `nart-hl-formula.cfasl` + index: (c), {id, formula}.
19. `misc.cfasl`: (c), ignored, `*skolem-axiom-table*`, ignored, the KB number.
20. `sbhl-modules.cfasl`: (c), graph count, per graph: the predicate (must be a constant, opcode 30) and a table node -> file-vector reference (opcode 69 + a positive index); then keyword/table pairs `:ISA-ARG2-NAUT-TABLE`, `:NON-FORT-ISA-TABLE`, `:NON-FORT-INSTANCE-TABLE`, then `:END`. The dump has 14 graphs; the port has 10 modules, and the four time graphs are read and thrown away, so they cannot be written back from memory.
21. `sbhl-module-graphs.cfasl` + index: (c), per graph an empty-table header, then key and link per node. Index entries: keys at even places, links at odd ones, numbered across all graphs; references point at the odd ones. A directed link is opcode 90, predicate links, inverse links; an undirected one opcode 91, links; each part NIL or a table mt -> tv -> nodes (a set in the dump, a list after reading; lists are accepted).
22. `sbhl-cache.cfasl`: (c), eight objects: `*isa-cache*`, `*all-mts-isa-cache*`, `*genls-cache*`, `*all-mts-genls-cache*`, `*genl-predicate-cache*`, `*genl-inverse-cache*`, `*all-mts-genl-predicate-cache*`, `*all-mts-genl-inverse-cache*`.
23. `cardinality-estimates.cfasl`: (c), eight tables (local-instance, local-quoted-instance, local-spec, total-instance, total-quoted-instance, total-spec, total-genl, generality-estimate).
24. `arg-type-cache.cfasl`: (c), `*arg-type-cache*`, NIL x3.
25. `defns-cache.cfasl`: (c), twelve tables (`*has-suf-defn-cache*`, `*iff-defns*`, `*suf-defns*`, `*nec-defns*`, the four quoted ones, `*suf-defn-cache*`, `*suf-quoted-defn-cache*`, `*suf-function-cache*`, `*suf-quoted-function-cache*`), NIL x3.
26. `somewhere-cache.cfasl`: (c), `*some-pred-assertion-somewhere-cache*`, NIL x3.
27. `arity-cache.cfasl`: (c), `*kb-arity-table*`, `*kb-arity-min-table*`, `*kb-arity-max-table*`, NIL.
28. `tva-cache.cfasl`: (c), `*tva-cache-registry*` (empty in OpenCyc 4.0).
29. `standard-kb-sbhl-caching-policies.cfasl`: no (c), no common symbols; a list of plists, from `*active-sbhl-caching-policies*`.

Never read by Clyc (19 of the 65 files): the natural-language caches (`nl-trie-*`, `lexicon-cache`, `pph-*`, `gen-template-store`, `rtp-rules-cache`, `english-units-of-measure`), `reformulator-rules`, `sbhl-time`, `constant-shell.text`, `done.text`, `manifest`, `non-wff-store.text`.

## What cannot be rebuilt after loading, and so must be written

Nart formulas, the non-fort isa/instance tables, the tva cache, the defns cache, the somewhere cache, the arity cache, the SBHL caches: their rebuild code is stripped (`possibly-initialize-dumpable-kb-state-hashes` reaches `missing-larkc`). Computed after loading and not written: KB features, SubL id mappings, name/GUID/completion maps, the after-adding and inter-arg caches, the next-id counters.

## Open points

- SBHL graph values in memory may be references, changed references or direct links; read them through `get-sbhl-graph-link`.
- Whether every in-place change to an index or a content is marked, so that nothing changed is swapped out and lost before a dump.
- The four time graphs and the 19 files Clyc does not read would have to be copied from the source dump for the OpenCyc server to accept the result.

## State (2026-12-28)

- `(dump-kb DIRECTORY)` writes 46 files (everything `load-kb` reads) in about 18 s, 301 MB against 293 MB for the same files of the OpenCyc dump; Clyc loads the result in the same 1.3 s. The `quick` group run on a KB loaded from a written dump gives the scores of the original, line for line.
- Test `tools/tests/dumpkb-test.sh` (7 of 7, about 3 minutes): changes the KB (new terms, a forward rule with conclusions, a new string, kills and an unassert), dumps, loads the dump; the state report is the same line and the text export of all 1,889,878 assertions is the same file; then truth maintenance over a deduction that came from the dump, a second dump from the loaded KB, and that one loaded too.
- How it is done: the missing CFASL writers (hash table as opcode 18, the two SBHL links, file-vector reference, fort-id-index) and a hook in the handle writers of `cfasl-kb-methods.lisp`, `*cfasl-dump-id-tables*`, that turns an id into a dense dump id while a dump is written. Everything else is read out of the image through the ordinary accessors, which fetch from the old dump files what was never touched.
- Invalid handles: the OpenCyc dump itself holds 694 handles that name no object (685 assertions, 5 NARTs, 4 constants: they are read as the invalid sample object). They are written as handle -1 and counted in the result (`:invalid-handles`).
- Every table is written as a hash table (opcode 18), also where the original has a set (60), a dictionary (61) or a keyhash (68), and SBHL link nodes as lists. Clyc reads all alike; the OpenCyc server may not.
- Not written: the 19 files Clyc does not read, the four SBHL time graphs, rule-utility experience (count 0). The caching policies are read again from the source dump and written with the new handles.
- Start from a dump with a new journal (the old one's changes are in the dump).
- Next, if wanted: give a written dump to the OpenCyc server (copy the unread files beside it, write sets as sets, see what it says).

## Giving a dump to the OpenCyc server (begun 2026-12-28, evening)

- How to try one: a scratch server tree made of links (`bin`, `httpd`, `init`, `lib`, `preferences` and `jre8` of the real tree, an empty `transcripts`, a copy of `start.sh`), whose `units/5022` holds a link for each of the 65 file names, to Clyc's file where it wrote one and to the original otherwise. `./start.sh --isolated` in that tree then starts the server on the dump. `tools/tests/dumpserver-test.sh` does all of it.
- **Not a test:** `(load-kb "/dir/")` at the prompt of a server that already holds a KB. After it the server refuses every new microtheory (`(why-not-wff-assert ...)` gives `(:INVALID-MT ...)`), with its own original dump as well. A day went into this "fault of the dump" (2026-12-28).
- The first try stopped at the rule set: the server wants each table in the kind it wrote (set 60, dictionary 61, keyhash 68, hash table 18), and Clyc cannot see the kind in a table. So the writer of each file now names it (`*cfasl-table-schema*` in `kb-dump-writer.lisp`).
- With that, opcode for opcode the written files equal the original's except for a few entries keyed by handles that name no object (they fall together in Clyc), and the server loads the dump with no error.
- Dump of the unchanged KB: ten stored server tests rerun on a server started on it are line for line the stored answers (bigscen, famscen, tmg7, assert, forward, edit, tmsfam, excscen, relfam, metafam). `qualtime` and `symfam` differ, but they differ from run to run on the original dump too (27 to 42 lines of 158, and 0 or 2 of 7), so they say nothing.
- Dump of a changed KB: the server at first did not know a microtheory made in Clyc (`isa?` NIL, its facts invisible, though `all-isa` and the index were right). Cause: the server trusts the SBHL caches in `sbhl-cache.cfasl` (which forts are instances of the cached collections, and the like), and Clyc had never kept them up: `check-sbhl-caches?` was ported without its NOT, so the caches were neither consulted nor maintained on an assert. Fixed (`sbhl-paranoia.lisp`; the stripped branch of `retract-from-sbhl-cache` reconstructed). Clyc itself now uses those caches too.
- Follow-up: the cache upkeep below a changed `genls` or `genlPreds` link was stripped code (`missing-larkc` 1752 to 1757) and is reconstructed; `sbhlcache-test.sh` checks the caches against search (0 differences in 41,724).
- SBHL caches, second look: the cached nodes are taken from the keys of the loaded caches (the 4.0 server caches 15 collections and 4 predicates more than the LarKC lists), and the two tables after the eight caches in `sbhl-cache.cfasl` are the pair for `#$quotedIsa` (by microtheory, and over all microtheories; `quoted-isa?` holds for every key and member), now `*quoted-isa-cache*` and `*all-mts-quoted-isa-cache*`, kept up like the others. A recomputation equals the dump's data for a sample of 5,085 constants in all five caches.
- Somewhere cache: Clyc kept up only the 135 predicates of the LarKC table; the dump caches 57 more (`#$arg1Genl` and its family, the `Format` and `QuotedIsa` constraints, `#$decontextualizedPredicate`, `#$relationAllInstance`, `#$backchainRequired` and others). Added to the table, so a dump after a change carries true sets (`somewhere-test.sh`).
- Argument-type cache: checked by `atcache-test.sh` (a rebuilt entry lost constraints from microtheories out of view; fixed).
- SBHL graphs: checked against the index by `sbhlgraph-test.sh`, no fault.
- Arity tables, rule set, defns tables: checked by `kbcaches-test.sh`, no fault, but for the sufficient-function caches, which did not follow a `#$genls` link coming or going (stripped; reconstructed). Not checked: the cardinality estimates (estimates only) and the TVA cache (empty in the 4.0 dump, written empty). In the loaded defns cache the `#$defnIff` table holds one assertion for a collection even where the KB has two.
- The server asserts three facts about `#$EnglishLanguage` each time it starts, on its own dump as well (ids after a hole of one), so its assertion count is three above the count file.
- `dumpserver-test.sh`: 30 of 30 (28 of 28 before a quoted instance and `#$arg1Genl` were added) since the scenario of `dumpkb-a.lisp` was widened the same evening (a function and its term, a collection as argument type, a backward rule, a spec predicate, a symmetric and a transitive predicate, disjoint collections: the server answers them, refuses the assert that breaks the argument type or the disjointness, and makes a new function term), first 18 of 18 (state after Clyc's changes, then an unassert whose conclusion must go, a new fact whose conclusion must come, a new microtheory under Clyc's and a new term in it, all on the server and on Clyc from the same dump). `dumpkb-test.sh` 7 of 7 after the cache fix.


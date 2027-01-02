# Recurring kinds of port bug and Lisp pitfalls

Kinds of defect the port has shown again and again, likely to come up again. Fixes are committed on `master` in `clyc/` and marked `[Clyc]` in comments. Paths are relative to `clyc/` unless absolute; newest findings are at the end.

- `let` where Java bound variables in sequence, so `let*` is needed (`tools/letfix.py` found and fixed 290).
- Misspelled names: `foo-p` for `foo?` or the reverse, in both functions and variables.
- Predicate names used as types, as in `(declare (type assertion-p x))`; `subl-support.lisp` now defines these with `deftype`.
- SubL locks are re-entrant, so the port must use recursive locks.
- SubL runtime functions and variables with no definition (`open-binary`, `current-process` and others, now in `subl-support.lisp`).
- NART internals LarKC never shipped. A minimal storage layer is written; lookup of a NART by its formula (`nart-lookup`) is still missing.
- KB format drift: OpenCyc 4.0 (2012) stores SBHL link nodes as sets where this 2009 engine expects lists; they are converted on input in `cfasl-kb-methods.lisp`.
- `check-type` is a no-op macro, as LarKC configured it; as a function it evaluated type names as variables.
- Keyword arguments passed to functions that take `test` and `key` positionally.
- Wrong initial values and missing guards in hand-ported loops (`map-formula-args` corrupted every formula it mapped).
- Lowercase `(:conc-name "foo-")` strings in `defstruct`, which made accessors with lowercase names that nothing could call.
- Whole files or sections inside `#| |#` (for example `dictionary.lisp`): check that a definition is not commented out before relying on it.
- A `cond` branch ending in `dolist` returns NIL instead of the accumulated value.
- Unbalanced parentheses that still load: an unclosed `defun` swallows the definitions after it (found one in `at-var-types.lisp`).
- A macro argument wrapped in an extra list, as in `(with-inference-mt-relevance (mt) ...)` or `(must (var) ...)`, which compiles as a call to an undefined function.
- Java name mangling left in a symbol (`productivity-G` for `productivity->`).
- A search loop that returns after its first element: `expression-find` and `expression-find-if` did, which silently disabled a lot of code. Fixing one of these can expose errors in code that never ran before.
- Destructive operations on a list that CL may share: `remove-if-not` can return a tail of its argument, so `nmapcar` over its result changed the original (`npackage-xnf-clause`).
- A closing parenthesis one form too late, so that the else branch of an `if` becomes the last form of the then branch (`problem-has-relevant-supporting-problem?`, which made every split conjunction fail). `tools/iflint.py` lists candidates; the six it reports now are false positives.
- A function documented as returning a destructible list that returns shared structure: `remove` on a stored list, then `nconc` by the caller, made the removal-module table circular.
- `filter-plist` reversing its result, `do-id-index` not returning from its outer loop, and a stray trailing `nil` after a `cond` (`commutative-argnums`).
- Printing an inference, strategy or problem struct without `*print-circle*` or a small `*print-level*` overflows the stack; trace with a wrapper that prints short names.
- A stray `nil` as the last form of a function whose `cond` computes the value (`content-link-supports`). `tools/condnil.py` lists candidates; most of its 32 hits are functions called for effect.
- A reconstructed macro that evaluates an argument form on every pass of its loop (`do-iterator-without-values-internal`).
- A writer function that exists but is not attached to its generic function (`cfasl-output-object` had no method for integers), and the CFASL writers for every KB object, which were stripped. To learn a wire format, put `proxy.py`-style logging between the Java client and the real server and read the bytes.
- A set-contents slot that is NIL, a list or a bare object (a one-element set) where the port expects a hash table; the set-contents functions and `do-set` now take all four.
- Errors inside `#$afterAdding` and `#$afterRemoving` hooks are swallowed unless `*debug-after-addings?*` is T; set it when a hook seems to do nothing.
- SubL's `ignore` used as a function, and names the port misspelled (`with-rw-lock-write-lock`, `iterator-done`).
- Functions named in declarations but never defined (support modules, defns, index iterators): look for the name before assuming a caller works.
- The KB names its hooks and checks by function name (`#$afterAdding`, `#$afterRemoving`, `#$defnIff`, `#$evaluationDefn`), and a name with no definition is skipped without a word. When the server does something Clyc does not, look for such a name first.
- An index iterator whose state machine is stripped loops for ever, but only on a term with a full (non-simple) index, so small tests pass. The NART-arg, rule and meta-rule iterators now build their specs as a list.
- An evaluation function is called with its arguments spread when the relation has an arity and with one list when it has none, and an argument may itself be a list (a formula, a quantity, a date) or a NART; use `define-evaluation-function`, `define-arithmetic-function` or `define-date-function`, which sort that out.
- `:exclusive t` on a removal module makes it never apply: the value must be a function of the literal (`removal-always-exclusive`), with `:supplants :all` to replace the lookup modules.
- A string compared in the wrong case: `guess-hl-module-is-check?` looked for "check" in an upper-case module name, so no module without its own expand function was ever run as a check (transitive and reflexive checks among them).
- A guard that rejects NIL where the callers mean "what is already in force" (`with-inference-mt-relevance-validate`).
- A cost function that reaches stripped code used to fail the whole literal; the module is now skipped and counted in `*missing-larkc-skipped*`.
- `(length (first (new-cyc-query ...)))` is the size of the first answer, not the number of answers.
- Assertions with direction `:code` are skipped by lookups (`direction-is-relevant`), and the server skips them too, except for `#$definingTimeUnit`, which has its own module here.
- A ported "is this module useful" test that wrongly says no (`tva-unify-useful?`); when a module with working code never shows up in `literal-removal-options`, call its `:required` function by hand.
- A strategic heuristic whose function was stripped scores 0 (`happiness-funcall`) and is counted in `*missing-larkc-skipped*`.
- Two list helpers were wrong and broke anything that touched a newly declared predicate: `alist-push` stored the value itself for a new key where a list was wanted (the arg-type cache), and `alist-has-key?` used `member` on the pairs and was never true (so no predicate had a "somewhere" cache hook, and `genl-predicate?` denied a new `#$genlPreds` link). Tests on terms that are already in the KB do not exercise the caches; make new terms.
- A hook table that is emptied with `clrhash` is not built again, because the builder runs only when the table is NIL; set it to NIL (`decache-after-addings`).
- `removal-module-expand-func-funcall-int` and its `required` twin dispatch on a fixed list of function names, some to `missing-larkc`; a function you define must be wired in there too if its name is on the list (`removal-tva-check-expand`).
- `(#$Quote X)` anywhere in a sentence failed in `quote-syntax-p` (stripped); it now passes.
- A relation with no arity in the KB gets its arguments as one list, and `define-evaluation-function` cannot tell that list from a single argument that is a list when there is an optional parameter; write such a function with `&rest` (`cyc-scientific-number-to-string`).
- `do-set` walked the hash table itself, and a body that added to the set (a proof bubbling up makes new links) then got the number 0 as an element ("0 is not of type PROBLEM-LINK"). It now lists the elements first. Never `maphash` over a table the body may add to.
- A special variable defined in a later file is not special where an earlier file binds it: `let` makes a lexical binding and the callee sees the old value. Declare it special in the binding (`rewrite-of-propagation.lisp` binds `*forward-inference-assertibles-queue*`).
- A python `str.replace` of a line that occurs in two functions changes both (`get-asserted-argument` lost its value that way and every unassert then did nothing while returning T). Assert the count before replacing.
- A one-letter test variable can collide with Lisp: `(defvar *e* ...)` fails in SBCL, where `*e*` is a constant in the `clyc` package. Give step-test variables longer names.
- Always rebuild in full. The port inlines many functions, so ASDF's partial rebuilds leave stale code.

## A question with a repeated variable through a rule (2026-12-28)

`(t0 ?X ?X ?Y)` with the rule `(implies (and (p ?X) (r ?X ?Y)) (t0 ?X ?Y ?X))` and the facts `(p a)`, `(r a b)` gave `?X = a, ?Y = b`; `(t0 ?X ?Y ?Y)` gave an answer with two values for `?X`. Neither has an answer (the conclusion can only be `(t0 a b a)`); the server gives none. Two faults together:

- `unify` returns its bindings as it made them, so a value can be a variable that another binding binds: here `?a -> ?b`, `?X -> ?a`, `?Y -> ?X` after `possibly-optimize-bindings-wrt-equivalence`, which writes such chains on purpose. `complete-execution-of-transformation-tactic` applied them to the rule's condition with `apply-bindings`, which is `sublis`, one pass: `?X` and `?Y` stayed apart and the condition was asked as `(and (p ?a) (r ?a ?X))`. It now applies the bindings until nothing changes (`clyc-apply-bindings-fully`), so the condition is `(and (p ?b) (r ?b ?b))`.
- `duplicates` in `list-utilities.lisp` (a helper the porter wrote) looked for the element itself among the keys of the rest, so with a `:key` it never found one. Its only caller is `unify-all-equal-bindings`, which unifies the two values a variable has when the bindings of a rule step and of its sub-proof are put together; it therefore did nothing, and the stripped call inside it (35356, `two-values-in-bindings-with-same-variable`) was never reached. Both are written now.

A kind of fault worth looking for elsewhere: a helper with `:key` that applies the key to one side only. And `apply-bindings` anywhere a binding list may hold variable-to-variable chains.

- `check-sbhl-caches?` (`sbhl-paranoia.lisp`) was ported as `(and *suspend-sbhl-cache-use?* ...)`, without the NOT (2026-12-28). Nothing failed, since every caller falls back to a graph search, so the SBHL caches loaded from the dump were dead weight and went stale on every assert. It showed only when the OpenCyc server was given a dump Clyc wrote. A predicate named `suspend`, `suppress` or `disable` read in the positive is worth a grep.
- A cache meant for all microtheories built under the relevance of the moment: `at-cache-initialize-relation` (2026-12-28). The check that finds this kind: build the cache entry again for every key of the loaded dump and compare (`atcache-test.sh`, `somewhere-test.sh`, `sbhlcache-test.sh`). The loaded dump is the server's own computation, so equality there shows the port computes what Cyc does.
- `sbhl-object-type-checking-p` was `(or *sbhl-object-type-checking-p* (not (suspend-sbhl-type-checking?)))`: always true, so the suspension during an unassert or a kill did nothing (2026-12-28; made a conjunction, by the sense of the names; quick group, killfam, sdcfam, metamt, nart, hooks, terms, skolems and the four cache tests unchanged).
- An error in a hook is swallowed, so a hook can be broken and every test still pass. 2026-12-28: a call I added after the closing parenthesis of its `let` (`SPEC` unbound, a compile warning nobody reads among thousands) made every `#$genls` hook stop there for an hour of commits; the cache test passed because the one step that needed the call was itself refused. Found by loading the scenario files with `*debug-after-addings?*` set. The five cache checks set it now. After a build, look for warnings in the files just changed: `grep -n 'undefined variable' -B12 LOG | grep 'file:'`, never the whole list.
- Editing any shell script while it runs breaks the run (bash reads the file as it goes): `hookerrs.sh` died with exit 127 after I changed a `sed` in it, 2026-12-28, as `run-all.sh` once did. Copy a script before a long background run, or leave it alone until the run ends.

## Order of an index leaf read from the dump (2026-12-30)

`fpred-value` and its kin give the first fact the index holds, so the order of a leaf shows. The server visits a leaf read from the dump in the order the dump has it; a leaf is a set, Clyc keeps a set as a hash table and visits it newest element first, so a dump leaf came out backwards (`(fpred-value #$spouse #$genlPreds)` gave `#$coreRelatives`, the server `#$cohabitingFamilyMembers`). `cfasl-input-set-contents` now puts the elements in last one first while a term's index is read (`*cfasl-set-input-last-first?*`, bound in `dumper.lisp`), and only then: doing it for every set of the dump turned the SBHL graphs round too, and the first instances of `#$GasGiant` a query gives no longer matched (`api6` lines 4 and 9). Terms with a simple index (a plain list) were right before, which is why 60 questions on random terms agreed (forms test `fpv`) while 9 of 17 on well-known terms did not (`fpv2`, now 17 of 17). `apipair` 562 to 566, `apifort` 1607 to 1608.

Later the same day, from the answers group: the change is right for the leaves of the argument and predicate indexes (`unary` 617 to 621 of 630, `ruled1` 1103 to 1110 of 1156, `nofacts3` 4716 to 4718, `quat2` 4531 to 4533, `depspec2` 74 to 76, `tern1` 4994 to 4995: questions with a limit on the number of answers, where the order decides which ones come) and wrong for the microtheory index, which the server visits the other way round (`nofacts1`, `(#$assertionMt ?X #$LogicalTruthMt)`, lost and put right in `final-index-iterator-filtered`). `#$NamesForTermFn` lists the names in index order (`evaluate2`).

## A tool file redefined an engine function (2026-12-30)

`cfasl-sexpr.lisp` (the dump-to-text tool, loaded into every image by `tools/build-core.sh` after the system) defined its own `cnf-p`, stricter than the ported one in `clauses.lisp`, and so replaced it in the running image: `assertions-low.lisp` and the API name `cnf-p` used the tool's version, which signalled an error on a dotted list (`apipred` line 19). The tool's function is now `cfasl-sexpr-cnf-p`. No other name defined in that file is also defined in the engine (checked by name). Quick group, `assert`, `edit`, `rulekinds`, `sampassert2`, `samprule`, `rulesweep1`, `editsweep3`, `reassertsweep1`, `mergesweep3`: no change; `apipred` 94 to 95 of 101. When a function does not behave as its source reads, look for a second definition outside `larkc-cycl/` (`grep -rn "(defun NAME " --include=*.lisp .`).

## A build that ends "done]" can still have lost half a file (2026-12-30)

A `defun` of `boolean` (a symbol of the Lisp package, so locked) in `api-functions5-clyc.lisp` made the compiler give up on the rest of that file, and `tools/build-core.sh` still saved an image and ended its log with `done]`: every function after the bad form was simply undefined. After adding definitions, call one of them (or `grep -c "is undefined" ` in the test output) before trusting the image.

## A renamed function and its `return-from` (2026-12-30)

When `fi-assert-int`, `fi-unassert-int`, `fi-kill-int`, `fi-create-int` and `fi-rename-int` were renamed `…-unjournalled` (commit `9edde58`), fifteen `(return-from fi-…-int nil)` forms inside them kept the old name. SBCL compiles such a form into a call that signals "Execution of a form compiled with errors" when it is reached, and the build goes on; the paths are the refusals (a bad microtheory, a name in use, a term that is not there), so most tests passed. `eqscen` showed it (a kill of a term already gone). `tools/build-core.sh` now prints each such form as `;;; CLYC COMPILE ERROR: ...`: after a build, `grep -a -c "CLYC COMPILE ERROR" LOG` must give 0. When renaming a function, rename its `return-from` forms.

## A special variable bound before its definition loads (2026-12-30)

`(let ((*x* ...)) ...)` in a file that loads before the `defvar` of `*x*` (or above it in the same file) is compiled as a lexical binding: no error, and nothing outside the form sees the value. SBCL says so in a style warning ("using the lexical binding of the symbol ..., not the dynamic binding"), which the build muffles. A build with the warnings shown (the `build-core.sh` command without the `muffle-warning` handler) had three such variables:

- `*kb-journal-replaying?*` in `new-cyc-query` for a `:conditional-sentence?` question (`inference-kernel.lisp`): the hypothetical microtheory and terms it makes were written to the journal.
- `*removal-recursive-ask-depth*` in `the-set-of-elements-by-query` (`removal-modules-clyc-core.lisp`, above the `defvar`) and in the abduction module: the limit of four nested questions did not count these.
- `*parse-indexical-dates?*` in `clyc-date-fields-or-error` (`api-functions5-clyc.lisp`).

Each file now declares the variable special at its head. The check to repeat after adding a variable that is bound in more than one file: `grep -a -A3 "using the lexical binding" LOG` on such a build; the two names left (`*is-thread-performing-cleanup?*`, `*stream-requires-locking*`) are never defined and nothing reads them.

## `remove-duplicates` and `delete-duplicates` keep the first in SubL (2026-12-30)

Lisp's keep the LAST of equal elements, SubL's the FIRST: on the server `(remove-duplicates '(1 2 1 3 2))` is `(1 2 3)`, in Lisp `(1 3 2)`. The port called Lisp's in 47 places directly and in more through helpers (`fast-delete-duplicates`), so the order of what was left could differ from Cyc's wherever duplicates were dropped. `subl-support.lisp` now shadows both names in the package with SubL's (Lisp's keywords; a caller that passes `:from-end` gets what it asks for; a long list under a standard test goes through a hash table). Checked on the groups `quick`, `answers`, `forms`, `steps`, `scen`: no score moved by it (`simpcnf` 59 or 61 and `apiill1` 737 or 738 vary by chance on either image).

## Keys of a rule index for a term with a simple index (2026-12-31)

`key-predicate-rule-index`, `key-isa-rule-index`, `key-genls-rule-index`, `key-genl-mt-rule-index`, `key-function-rule-index` and `key-decontextualized-ist-predicate-rule-index` reached `(missing-larkc 30235..30242)` for a term whose index is a plain list (few assertions) as soon as one of them was a rule, so the keys came back empty after a swallowed error. Found by `browser-index-test.sh`: the server's index frame lists the microtheories under Antecedent and Consequent for `#$holdsIn` and `#$nearestIsa`, Clyc's did not. Reconstructed with `clyc-simple-rule-index-keys`: the senses that match, below a sense the microtheories, below those the directions, each tested with the ported `matches-...-rule-index`.

## The SBHL caches of the dump were kept but not read (2026-12-31)

The dump holds caches for five hierarchy predicates (`*isa-cache*`, `*genls-cache*` and the rest): for about eighty much-asked nodes (`#$ReifiableFunction` among them) the terms below each. Clyc kept them current on assert, unassert and kill, but only `sbhl-any-with-predicate-relation-p` read them; `sbhl-predicate-relation-p`, which `isa?` and `genl?` go through, walked the graph every time. It now answers from the cache when `sbhl-cache-use-possible-p` says so, no truth value is asked for and no justification is being gathered (RECONSTRUCTED, at the head of the function in `sbhl/sbhl-search-methods.lisp`). `*suspend-sbhl-cache-use?*` T gives the walk back.

Checked by `tools/tests/sbhl-cache-test.sh` (no server, about a minute): cache against walk for every 23rd constant and 29th NART with every cached node under four views, then for new terms after each of sixteen asserts, unasserts and kills. 3,724,528 comparisons, none differ. It showed in SKSI joins first: `nart-substitute` asks `(isa? functor #$ReifiableFunction)` for every proof, and a join over 25,000 rows fell from 5.9 s to about 1.8 s with this and the SKSI caches.

## The SBHL cache after a kill (2026-12-31)

Reading the dump's SBHL caches in `sbhl-predicate-relation-p` (same day, earlier) cost one line of `killsweep2` in the full regression `all108`: killing `#$TransitiveBinaryPredicate` took 1,635 deductions away where it had taken 1,218 (the server 1,105), and the next kills counted differently after it. After that kill the cache had lost relations that still hold by another path, `(#$isa #$genlMultiMediaFeatures #$Predicate)` and five more of 25,788 pairs of that collection's instances and specs against the cached nodes; none was wrong the other way. So truth maintenance, asking whether a deduction's support still held, got a wrong no and removed it. The comparison made when the cache was put in use looked at 3.6 million pairs after asserts, unasserts and kills of the test's own new terms, which have no second path.

Repair: `*clyc-sbhl-cache-no-unsure?*` is set at the first removal of a link of a cached predicate and at the first kill; from then on a no of the cache is checked by a walk of the graph, a yes is still taken. Until then the cache is the dump's, which agrees with the graph pair for pair. `killsweep2` is 146 of 150 again with its old figures. The cause, found the same evening: the cache names for each relation only the most general microtheories it holds in. `#$genlMultiMediaFeatures` was a `#$TransitiveBinaryPredicate` in `#$UniversalVocabularyMt` and a `#$MultiMediaClassificationPredicate` in `#$MultiMediaAnalysisMt`; the cache had `(#$isa X #$Predicate)` under the first only, and `possibly-remove-from-sbhl-caches` took that out when the first link went and wrote nothing for the second. It now finds the term's relations again from the graph whenever it has taken one out (`reset-cached-sbhl-relations-for-node`). Cache and graph then agree for the 309 instances and specs of the killed collection against every cached node, with all microtheories in view and from three single ones (97,626 pairs). `sbhl-cache-test.sh` kills that collection as its last step. The check of a no stays as a second guard.

## SubL's functions that differ from Lisp's of the same name (2027-01-02)

The port calls Lisp's function wherever the original called SubL's, and a few differ. Found so far, each asked of the server and now SubL's for the whole port (shadowed in the `:clyc` package, `subl-support.lisp`):

- `remove-duplicates`, `delete-duplicates` keep the first of equal elements (2026-12-30).
- `union` gives its first list with each new element of the second put in front (`(union '(1 2 3) '(5 4 3))` is `(4 5 1 2 3)`; SBCL `(2 1 5 4 3)`); `nunion` gives the first list and then the new elements in order; `set-exclusive-or` gives what only the first has, last first, then what only the second has, last first; `nset-difference` keeps the order of its first list. `intersection` and `set-difference` agree with SBCL (last first).
- `cdo` steps its variables one after the other (`do*`).
- `sort` is stable for vectors as well as lists (SBCL's is not for vectors).

Only for a request through the API (the table in `eval-in-api.lisp`), since ported code does not depend on them: arguments by place where Lisp has keywords, no ratios, `string/=` as T or NIL, `integer-length` of a negative number, the second value of `parse-integer`, `hash-table-test` as a function.

Not matched and not matchable: the order in which a hash table is gone through. The server's follows the hash codes (keys `"c" "a" "b"` come out `a b c`, integers in ascending order), SBCL's the order of entry. Where the original iterates over a set or dictionary and the order shows (a tie between tactics, which of two equal proofs is kept), Clyc can differ. The tests that compare lists do so in any order (`sort-answers.py`).

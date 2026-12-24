# Probing the OpenCyc server

How to ask the 4.0 server safely, what makes a run hang, and where the server is no reference. Paths are relative to `clyc/` unless absolute; newest findings are at the end.

- A test file with a constant the KB lacks hangs the server run (it stops in its debugger). `answers-test.sh --server` has no check for that; grep the names in `opencyc-4.0-kb.lisp` first.
- A comparison script that cuts long lines before comparing reports false differences; `answers-test.sh` no longer cuts.
- The server's `print` cuts a list at 100 items ("..."), and its prompt adds `[Time: ...]` to the line. `answers-test.sh --server` binds `*print-length*` to NIL and strips the timing; a saved answer with exactly 101 items is a sign of the old mistake.
- A test server left running on a port makes the next test talk to the old code. Wait for it to exit, or stop the one process listening on that port; never `pkill` by a pattern that would match the user's own Clyc.
- The server makes prototype terms (`#$ThePrototypicalBinaryPredicate` and the like) on the first `#$isa` of a new term in `#$UniversalVocabularyMt`, as the port does; they stay after the term is killed, which is why assertion counts in the step tests do not return to zero.
- When probing the server, call only functions it has: an undefined one drops it into its debugger, where it prints errors until the timeout. Pipe probe output through `head`.
- The server's prompt has SubL only: `and`, `not`, `let` and `setq` are not functions there (`cand`, `cnot`, `clet`, `csetq`), a `lambda` passed to `mapcar` silently gives NILs (use `cdolist`), and printing a list of a hundred thousand terms with `*print-length*` NIL takes minutes. Sixteen accessors Clyc has are not callable at the server's prompt (`predicate?`, `collection?`, `arity-min`, `genl-mts`, `all-genl-mts` among them).
- The server is no reference for `cyc-edit` (returns NIL, changes nothing), `all-spec-any?` and `isa-siblings` (always NIL), or the `fi-` functions at its prompt (`:QUEUED`). Its constant-name order (`kb-n-constants-after`) compares letters without case and puts the capital first on a tie, and it makes a taken name unique with a random number.
- When probing the server through a pipe, write its output to a file first and grep the file: a `grep -A` in the pipe lost everything when the run was cut short.
- The `--server` runs of the three test scripts now call `tools/tests/check-names.sh` first, which refuses a file with a constant the KB lacks. A server run that hangs can leave its Java process behind; check `pgrep -f cyc.jar` afterwards and stop only the one this session started.
- `(#$isa ?X #$Person)` returns nothing on both systems: the cost is over the default `:productivity-limit`. Pass a larger limit, or `:positive-infinity`, to get the 12,877.
- Test rules in a microtheory that sees their facts: planets are not visible from `#$BaseKB`, so a rule about them proves nothing there on either system.
- A server probe that hangs leaves nothing in a pipe: send its output to a file and read the file, then look at the last tag printed to see which form it stopped on.
- A probe file with a constant the KB lacks costs ten minutes (the server waits in its debugger until the timeout). `check-names.sh` prints the name but a following command still runs: test its output (`grep -q 'Not in the KB'`) and do not start the server when it matches.
- In the server's read loop put one form on a line: several `csetq` forms on the first line of a probe gave a Java null pointer on the next form.
- A probe file with an empty line sends the server an empty form and it waits until the timeout; check that a generated query file is not empty before a `--server` run.

# Facts of Clyc's extensions

One file for each group of extensions (`units.lisp`, `event-dates.lisp`, ...), loaded at start-up when the group is on (`*clyc-extensions*`, `tools/clyc.sh --extensions=LIST`) and never otherwise. The facts are not part of OpenCyc; they go into the microtheory `ClycExtensionsMt` unless a file says otherwise, and they are not written to the journal.

A file is read, not evaluated. Its forms:

- `(:constant "Name")` makes a constant that is not there yet;
- `(:in #$SomeMt)` names the microtheory for the sentences that follow;
- any other list is a CycL sentence to assert.

See `larkc-cycl/../clyc-extensions.lisp`.

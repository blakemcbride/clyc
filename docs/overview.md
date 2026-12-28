# Clyc: an overview

This page is for a reader who knows programming and has not met Cyc. It
says what Cyc and Clyc are, explains the main ideas, shows how the system
is put together and where each part is documented, and says how far Clyc is
from the system it is measured against. It takes about fifteen minutes.

Two companion documents:

- [tutorial.md](tutorial.md) is a first session you can type in, with
  every output shown.
- [using-clyc.md](using-clyc.md) is the user guide, with the reference
  detail this page leaves out.

## What Cyc is

Cyc is a project, begun by Douglas Lenat in 1984 and carried on by the
company Cycorp, to write down ordinary knowledge about the world in a
formal language and to build a program that reasons with it. It has two
parts:

- a **knowledge base** (KB): a very large set of statements such as "Mars
  is a planet", "every planet is an astronomical body" and "if X is a
  parent of Y and Y is a parent of Z, then X is a grandparent of Z";
- an **inference engine**: a program that stores those statements, answers
  questions from them, and draws conclusions when new ones are added.

The language of the statements is **CycL**. It looks like Lisp and means
what predicate logic means.

Cycorp's full system is commercial. Three public releases matter here:

- **OpenCyc** was a free release of part of the KB together with a
  runnable engine whose source was not given. Its last version, 4.0, is
  from 2012. Its KB is under the Apache 2.0 licence.
- **LarKC**, a European research project, received from Cycorp the source
  of part of a Java version of the engine from about 2009, also under
  Apache 2.0. Much of the code had been removed before the release.
- The original **Clyc** project translated all of that Java source into
  Common Lisp. The result loaded but did not yet run.

## What Clyc is

Clyc, in this fork, is that Common Lisp translation made to work: a
complete Cyc engine that loads the whole OpenCyc 4.0 KB, answers questions
from it and takes changes to it. It runs on SBCL.

The OpenCyc 4.0 server is the yardstick. Its engine is closed and its
licence forbids decompiling it, so nothing is taken from it. What it does
is learned by asking the running server, and Clyc is corrected until the
two agree. The code that LarKC lacked has been rebuilt that way. About 590
comparison tests check Clyc against the server.

## What it can do

- Load the OpenCyc 4.0 KB in about a second: 188,111 constants, 48,238
  function terms and 1,889,842 assertions.
- Answer queries: single facts, conjunctions, negation, disjunction,
  rules to a chosen depth, arithmetic, dates, strings, lists and sets,
  function terms, and questions asked from a chosen point of view
  (a microtheory), including points of view with a time.
- Take changes: create and remove terms, assert and unassert sentences
  with type checking, run forward rules, and withdraw conclusions whose
  support has gone.
- Serve clients over both of Cyc's network protocols. The OpenCyc Java
  client library works against Clyc unchanged.
- Show the KB as web pages in a browser, with search, a query form and
  edit forms.
- Keep your changes between sessions in a journal, save the whole running
  system as a "world" for a quick start, and write the KB out as text.

## The main ideas

The examples below are real. The tutorial runs them.

### Terms

A **constant** is a name for one thing: `#$PlanetMars`, `#$Planet`,
`#$isa`. The `#$` prefix marks a constant. Names are global. By convention
a predicate starts with a small letter and everything else with a capital.

A constant can stand for an individual (`#$PlanetMars`), a **collection**
of things (`#$Planet`), a **predicate** that relates things (`#$isa`), a
**function** that builds new terms (`#$TerritoryFn`) or a microtheory
(below).

A **function term** is a function applied to arguments:
`(#$TerritoryFn #$France)` is the territory of France. It is a term like
any other. When the KB stores one as an object of its own, that object is
called a NART; an unstored one is a NAUT. Constants and NARTs together are
called FORTs. Numbers and strings are terms too.

A **variable** is a symbol that starts with a question mark: `?X`.

### Sentences

A **sentence** is a predicate applied to terms, or sentences joined by a
logical connective:

```lisp
(#$isa #$PlanetMars #$Planet)                ; Mars is a planet
(#$genls #$Planet #$AstronomicalBody)        ; every planet is an astronomical body
(#$and (#$isa ?X #$GasGiant) (#$prettyString-Canonical ?X ?NAME))
(#$not (#$isa #$TutAnn #$Planet))            ; Ann is not a planet
(#$implies (#$and (#$tutParentOf ?X ?Y) (#$tutParentOf ?Y ?Z))
           (#$tutGrandparentOf ?X ?Z))
```

Two predicates carry most of the KB. `#$isa` says that a thing is an
instance of a collection. `#$genls` says that every instance of one
collection is an instance of another. Together they form the taxonomy,
and about everything else rests on it. For example, a predicate declares
what kinds of thing its arguments must be (`#$arg1Isa`, `#$arg2Isa`), and
a sentence that breaks the declaration is refused.

A sentence with no variables and no connectives is called a GAF (ground
atomic formula): a plain fact.

### Microtheories

The KB is not one flat set of sentences. Every sentence is stored in a
**microtheory** (MT), a named context. Mars is a planet in
`#$UniverseDataMt`; Krypton is a planet in `#$WorldMythologyMt`.

Microtheories form a hierarchy through `#$genlMt`. A question asked in a
microtheory sees what is stored there and in every microtheory above it,
and nothing else. So two contexts can disagree without contradiction, and
both can share what is above them. `#$BaseKB` is at the top.
`#$EverythingPSC` is a special value that means "look in all of them".

### Assertions

An **assertion** is a sentence as stored in the KB. It has:

- the sentence, in an internal normal form;
- its microtheory;
- a truth value (true or false) and a strength (default or monotonic: a
  default can be overridden, a monotonic assertion cannot);
- a direction, which matters for rules (below);
- its **arguments**: the reasons it is in the KB. Either someone asserted
  it, or it was deduced from other assertions, or both.

The KB is the set of all terms and assertions, with indexes for finding
them.

### Rules

A **rule** is an assertion with variables, normally an `#$implies`
sentence. The grandparent sentence above is one. There are two ways to use
a rule, and the direction of the assertion picks one.

- A **backward** rule is used when a question needs it. Asking for
  grandparents makes the engine look for the two parent facts. Nothing is
  stored. This is the default for rules.
- A **forward** rule runs when it is asserted and again each time a new
  fact matches its condition. Its conclusions are stored as assertions,
  each with a record of what it was deduced from.

Backward rules cost time at each question. Forward rules cost space and
make every change slower.

### Queries and inference

A **query** is a sentence and a microtheory. The answer is a list of
**bindings**: the values of the sentence's variables for which the engine
can prove the sentence. A sentence without variables gets yes (proved) or
no answer (not proved).

**Inference** is the search for those proofs. For each part of the
question the engine picks among small specialists called modules:

- a **removal** module answers one literal directly: by looking up stored
  facts, by walking the taxonomy, by doing arithmetic, by comparing dates;
- a **transformation** applies a backward rule, replacing a literal by the
  rule's condition, which then has to be answered in turn.

A query says how many rule steps a proof may use
(`:max-transformation-depth`). The default is none, so a plain query uses
no rules. Other properties limit time, the number of answers and the cost
of a single lookup.

Two points surprise newcomers:

- **No answer does not mean false.** Cyc does not assume that what it
  cannot prove is false. `(#$not P)` holds only when the KB has grounds
  for it, such as two disjoint collections or an asserted negation. To ask
  "is P not known?" there is `#$unknownSentence`.
- **Search is bounded.** A question that would cost too much is given up,
  and the answer says why it stopped. A fuller answer may need a higher
  limit.

### Truth maintenance

Because every deduced assertion records what it rests on, the KB can be
kept consistent when it changes. Unassert a fact, and each conclusion that
rested on it is checked: if it has no other support it is removed, and so
on down the chain. Kill a term, and every assertion that mentions it goes,
with everything that rested on those. This is **truth maintenance** (TMS).

## How the system is put together

The engine has two levels. The **EL** (epistemological level) is CycL as
people write it. The **HL** (heuristic level) is the form the engine
stores and searches: clauses in conjunctive normal form, with stored
objects in place of names. Almost every part below sits on one side of
that line or carries things across it.

```
   Lisp prompt     API servers (text, binary)     KB browser (HTTP)
        |                    |                          |
        +--------------------+--------------------------+
                             |
          queries            |             changes
   +---------------------+   |   +-------------------------------+
   |  inference harness  |   |   |  assert / unassert / kill     |
   |  planner, modules   |<--+-->|  type check, forward rules,   |
   |                     |       |  truth maintenance            |
   +----------+----------+       +---------------+---------------+
              |    canonicalizer (EL <-> HL)     |
              +----------------+-----------------+
                               |
        +----------------------+-----------------------+
        |  KB: constants, NARTs, assertions, deductions |
        |  indexes           SBHL taxonomy graphs       |
        +----------------------+-----------------------+
                               |
            KB dump (CFASL files)   journal   world
```

All source paths below are under `larkc-cycl/`. The subsystem documents
are in `docs/ai-docs/`, indexed by
[ai-docs/README.md](ai-docs/README.md), which also lists the source files
of each subsystem. Those documents were written as a specification; where
one disagrees with the source, the source shows what Clyc does now. The
working notes in `notes/` record what was found while making each part
run.

**KB storage.** Constants, NARTs, assertions and deductions are objects
with integer ids, held in tables that are filled on demand from the KB
dump. See [constants](ai-docs/core-kb/constants.md),
[NARTs](ai-docs/core-kb/narts.md),
[assertions](ai-docs/core-kb/assertions.md),
[deductions](ai-docs/core-kb/deductions.md),
[microtheories](ai-docs/core-kb/microtheories.md) and
[the object manager](ai-docs/kb-access/kb-object-manager.md).

**Indexing.** Every term has an index of the assertions that mention it,
by argument position, predicate and microtheory. A lookup such as "all
`#$isa` facts with `#$PlanetMars` first" goes straight to a short list.
The index also gives the counts that the planner uses to estimate cost.
See [KB indexing](ai-docs/kb-access/kb-indexing.md) and
[KB mapping](ai-docs/kb-access/kb-mapping.md).

**The canonicalizer** (CZER) turns an EL sentence into HL clauses: it
removes `#$implies`, moves negations inward, replaces "there exists" by
skolem functions, finds or makes the NARTs, and orders everything in a
fixed way so that the same sentence always gets the same stored form. It
is used for asserts and for queries, and its inverse turns stored
assertions back into readable CycL. Beside it sits the well-formedness
checker (WFF), which applies the argument-type declarations. See
[EL to HL canonicalization](ai-docs/canonicalization/el-to-hl-canonicalization.md),
[well-formedness](ai-docs/canonicalization/wff.md) and
[argument types](ai-docs/canonicalization/arg-type.md).

**SBHL taxonomy graphs.** The hierarchy predicates (`#$isa`, `#$genls`,
`#$genlMt`, `#$genlPreds`, `#$disjointWith` and a few more) are asked so
often that they are not answered from assertions. Their links are kept as
graphs, and questions such as "is A below B" or "everything above A" are
graph searches that respect microtheories. Everything else leans on this:
type checks, microtheory visibility, inheritance. See
[SBHL](ai-docs/graph-reasoning/sbhl.md) and, for other transitive
predicates, [GT and GHL](ai-docs/graph-reasoning/graphl-ghl-gt.md).

**The inference harness** runs a query. It keeps a *problem store*: the
question, the subproblems it breaks into, and the proofs found. A
*strategist* and its *tacticians* decide what to try next. Each possible
step is a *tactic* with an estimated cost: a removal module for one
literal, a join order for a conjunction, a rule to apply. *Workers* carry
the tactics out. See
[the kernel and its data structures](ai-docs/inference/inference-kernel-and-datastructures.md),
[strategist and tacticians](ai-docs/inference/strategist-and-tacticians.md),
[workers](ai-docs/inference/workers.md),
[backward inference](ai-docs/inference/backward-inference.md) and
[inference parameters](ai-docs/inference/inference-parameters.md). Much of
the planner was among the code removed before the LarKC release and has
been rebuilt from the server's behaviour; [../notes/planner.md](../notes/planner.md)
records how.

**The modules.** There are 461 registered inference modules. Each says
which literals it applies to, what it costs and how to run it. See
[removal modules](ai-docs/inference/removal-modules.md), the catalogue
[hl-inference-modules.md](hl-inference-modules.md), the generated status
list [hl-module-status.md](hl-module-status.md) and
[../notes/modules.md](../notes/modules.md).

**Changing the KB.** An assert is canonicalized, checked, stored and
indexed. Then come the hooks the KB names for the predicate (for example
to update the taxonomy graphs), forward rules, and truth maintenance. See
[KE and user actions](ai-docs/kb-access/ke-and-user-actions.md),
[HL modifiers](ai-docs/kb-access/hl-modifiers.md),
[forward propagation](ai-docs/kb-access/forward-propagation.md),
[TMS](ai-docs/kb-access/tms.md) and
[../notes/kb-editing.md](../notes/kb-editing.md).

**The API servers.** Cyc's API is the engine's own functions, called by
name over a socket. The text server takes one form a line. The binary
server speaks CFASL, Cyc's serialization format, which is what the Java
client uses. Both evaluate what they are sent, so they listen on the
loopback address (127.0.0.1) only. See
[the Cyc API](ai-docs/runtime/cyc-api.md),
[evaluation in the API](ai-docs/runtime/eval-in-api.md),
[CFASL](ai-docs/persistence/cfasl.md), the generated
[api-reference.md](api-reference.md), and "The API servers" in the
[guide](using-clyc.md).

**The KB browser** is new code (`kb-browser.lisp`), not a port: pages for
terms, assertions and microtheories, search, a query form that can show
what each answer rests on, and edit forms. It also listens on the loopback
address only. See "The browser" in the guide.

**Persistence.** Clyc reads the OpenCyc KB dump, a directory of CFASL
files ([dumper and loader](ai-docs/persistence/kb-dumper-loader.md)). It
does not write that format. Changes are kept in two ways, both new code:
the **journal** (`kb-journal.lisp`), a text file of every create, assert,
unassert and kill, replayed at start; and the **world** (`world.lisp`), a
saved image of the whole running system, which starts in a few seconds.
See "The journal" and "The world" in the guide.

## How Clyc compares with OpenCyc 4.0

The README keeps a table, part by part, with estimates drawn from the
comparison tests and from counts of what is defined. They are estimates,
not measurements. In summary, as of 28 December 2026:

| Area | Clyc against the OpenCyc 4.0 server |
|---|---|
| KB load | 100%: the full KB, same counts |
| Taxonomy | about 98% |
| Canonicalizer and well-formedness checks | about 95% |
| Assert, unassert, kill, type checking | about 95% |
| Forward inference and truth maintenance | about 93% |
| Backward rules; microtheories and time; API servers | about 90% each |
| Planner (join order, rule depth, tactics) | about 87% |
| Removal modules | about 85%: 362 of 461 complete |
| Journal, saved worlds, text export | about 80%; no writer for OpenCyc dumps |
| API functions | about 60%: some 1,300 utility functions missing |
| KB browser | about 40%: a simpler browser |
| KB hooks | about 30% by count: 78 of 264 defined |
| English generation and parsing | about 10%: templates only |
| External data sources (SKSI) | about 0% |

For the core that most use depends on (load, query, change the KB, serve
clients) the README puts Clyc at roughly 90% of the server's behaviour,
and nearer 70% when everything is counted. The table itself, with what
stands behind each row, is in [../README.md](../README.md).

Agreement is the aim but not a rule without exception. The server is
sometimes wrong, and where Clyc's answer is true and fuller the difference
is recorded and kept. The guide lists these cases under "Where they
differ".

## What is not there yet

- **Language.** English is produced from names and templates, without
  inflection. Nothing parses English into CycL.
- **External sources.** SKSI, the layer that reasons over outside
  databases, is almost entirely missing.
- **Utility functions.** About 1,300 of the server's API functions have no
  definition. Calling one over the API returns an error.
- **Some modules.** A predicate whose module is incomplete is answered
  from stored facts alone and can give fewer answers than the server.
- **Hooks.** Most of the functions the KB names to run after a change keep
  caches Clyc does not have. An undefined one is skipped silently.
- **Join order.** In some conjunctions the server finds answers by a route
  Clyc does not take, and the other way round.
- **Dumps.** There is no writer for KB dumps in the OpenCyc format.
- **The browser** is much simpler than Cyc's own.

Left out on purpose, and not to be added: the few constructs that would
let a query or an asserted sentence run arbitrary Lisp code.

The current list, with causes, is in
[../notes/status.md](../notes/status.md) and at the end of the
[guide](using-clyc.md). The README also has a plan for going beyond Cyc
(units of measure, reasoning about time and space, abduction); none of
that is built yet.

## Where to go next

1. [tutorial.md](tutorial.md): half an hour at the prompt.
2. [using-clyc.md](using-clyc.md): the reference for everyday use.
3. [../README.md](../README.md): the glossary of Cyc's many abbreviations
   and notes on CycL syntax.
4. [ai-docs/README.md](ai-docs/README.md) and the `notes/` directory, when
   you want to read or change the source.

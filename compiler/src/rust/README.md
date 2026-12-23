# rust/: the front end

Rust and Blaze source to typed bodies, then to SSA for `ir/`. Goal: every one of the top 5,000 crates
compiles, fast.

Law
- No type, trait, function, macro or crate is known by name. std is an ordinary crate read from the
  pinned source (`~/.blaze/library/<digest>/library`). The language is known through `#[lang]`,
  `#[rustc_builtin_macro]`, `#[rustc_intrinsic]` and `#[rustc_*]` attributes only.
- Never guess. A construct without support returns a named `Gap`. A program error returns a coded
  error. An empty answer, a default type or a skipped token is a bug.
- Every corpus crate compiles with rustc, so an error on it is ours. `ui/` cases say what to refuse.
- Dense ids, columns, arenas. No per-node heap object, no pointer in a stored table, no global lock
  on a hot path. A stage's output is immutable once the next stage starts.
- Work is per item. Outlines are parsed for every crate; a body only when something needs it.
- One pass owns each fact. Later stages read the fact, never the tokens.

Stages. Each one except `world` is a rung of `zig build ladder`, which also has `lex`, `reject`
(programs that rustc refuses) and `tests` (a crate's own tests).

| stage | input to output | home |
|---|---|---|
| graph | manifests, index, features, target to packages in build order | `package/` |
| syntax | tokens to tree | `syntax/` |
| names | trees to expanded trees, definitions, scopes, resolved paths | `names/` |
| items | definitions to generics, bounds, types, signatures, impls | `items/` |
| bodies | trees to types, adjustments and callees per expression | `body/` |
| flow | typed bodies to a control-flow graph; moves and borrows | `flow/` |
| code | reachable instances to SSA in `ir/` | `mono/` |
| run | tests pass; output equals rustc's | `ladder/` |
| world | a crate to records of its definitions and inferred facts: `blaze world DIR`, one for each member where that is a workspace, `--features A,B`, `--all-features`, `--tests` for the crates of its tests; its checked bodies: `blaze world --graphs DIR` | `world/` |

Order, lowest first; a part imports itself and the parts before it, and `zig build check` refuses the rest:
base files, `syntax`, `package`, `names`, `types`, `layout`, `items`, `body`, `flow`, `code`, `mono`, `host`,
`session.zig` with `check.zig`, `world`, `mod.zig`, `tests`. `items` asks for closures and constants through `Database.Above`, which `mono` fills in.
A test that needs a higher part goes to `tests/`.
Blaze extensions: [states and tests](extensions.md).

Contracts: `ids.zig`, `syntax/tokens.zig`, `syntax/tree.zig`, `types/ty.zig`, `types/query.zig`.
Change a contract in its own commit, with every user ported.

Test bottom-up: a construct alone, then std `core`, then leaf crates by downloads, then the rest.

## Typed facts

Ask for one definition by its world id, or leave it out for the package.

```
blaze world DIR --facts=type --definition crate::total
blaze world DIR --facts=check
blaze world DIR --facts
```

Each line is one [row](world/fact.zig) or an `unread` reason. The single key
of `value` is the kind. For example, `{"range":{"min":0,"max":7}}` has two
integer bounds. `place.node` is the difference from the definition's syntax
index and `place.token` counts from its first token. Both survive shifting
a definition in its file. Edits within that tree can renumber its nodes.
Use `Row.key()` to follow a `because` edge. An open effect is possible.
Derived rows report the compiler's conclusion without claiming independent proof.

| Kind | What the producer observed |
|---|---|
| `type`, `given`, `failure` | Expression and pattern types, implicit input expressions and the error type of a checked result |
| `argument`, `end`, `copy`, `allocation` | Lowered parameter order from zero, normal-path drops, copy operands and direct allocator calls |
| `target`, `effect` | The direct function or selected trait provider and the effects reachable through each call |
| `range`, `check` | Integer assignments observed by the range proof and checks removed or retained at flow |
| `inlined`, `vector_width` | Inliner records and lane counts of optimized SSA operations under the speed goal |

Only the last two kinds need optimization. With no kind, the request includes
them. A program starts at its entry. A library starts at the selected concrete
functions. Generic bodies have machine rows only for reached instances.
Machine observations use the definition root because SSA lacks an exact source
node per operation. The checked-body store keeps the front end's read dependencies.
Machine decisions use the exact crate and dependency digest, compiler, target,
goal and root selection. Run the filtered `rust.world typed facts` tests for
the move, invalidation and cold versus warm comparisons.

The table cannot yet say which source check survived final instruction
selection, how many bytes a dynamic allocation requested, whether a flow
copy became a memory transfer, or which runtime target an indirect call took.
Ranges outside signed 128-bit endpoints are omitted. A missing row gives no
evidence that an operation was absent. [Package kinds](/packages/code-facts/README.md)
work over quoted code.

## Checked bodies

`blaze world DIR --graphs --reached` starts with every body in the requested crate. It follows references into
the standard library and path and registry dependencies, including calls in closures and promoted constants.
The `destructor` field names the method called by drop glue for a type with a `Drop` impl. Blaze includes
it even when a value never needs dropping.

Each line is one JSON object for a body, data type or impl. Only the requested crate uses `crate::`.
Later dependencies with the same crate name get suffixes starting at `#2` in session order.

A body has a `graph` or a `why` explaining why checking or lowering failed. A generic graph is written once.
A trait call names the selected method in `runs` and its arguments in `with` when known. For calls through
parameters, Blaze follows the arguments supplied by concrete callers without changing the generic graph.
An open parameter or failed trait selection leaves `unresolved: true`. Blaze also reports failed concrete
selections on stderr once per method. The reader must resolve these calls or report them as unknown.
A reference marked `declaration: true` has no independent checked body. This includes extern functions,
intrinsics and constructors. A closure's graph belongs to its enclosing body.

A reader that supplies its own types to an open generic function can need implementations that no caller
in the crate selects. To include those today, add a caller with those types to the input crate.

Run `zig build test -j2 -Dfilter='rust.world reached bodies'` in `compiler/` to check body identity,
generic dispatch and repeatability. The library test uses the pinned rust-src tree on the Mac.
Set `BLAZE_STD` to the unpacked rust-src library as CI does if the pin is absent.

`blaze world --both DIR` writes the default records followed by those of `--tests`.
The plans share the standard library. Test dependencies can change feature resolution,
so each plan keeps its own verdicts. Use separate commands for graphs.
Run `zig build test -j3 -Dfilter='rust.world after any edits'` in `compiler/` to compare
kept records with a fresh run. Set `BLAZE_SEED` and `BLAZE_SECONDS` to vary the sequence.

### World references

Read `refs` by byte span. Element 3 is the target ID or `"unresolved"` followed by a reason.
A call through a bound has the ID of the trait's declaration.
A named declaration, checked access, literal label and pattern label share a field ID.
Examples include `crate::Point::<field x>`, `crate::Pair::<field 1>` and
`crate::Event::Move::<field x>`. The enclosing type is the item in `uses`.
Plain tuple elements have no declaration. An unchecked label has no field target.

In `Point { x }` the one ref is `[start,end,"crate::Point::<field x>","shorthand"]`.
The same word supplies the value in a literal or binds it in a pattern.
To rename the field to `y`, write `y: x`. To rename the variable to `y`, write `x: y`.
Keep binding modifiers with the variable, as in `y: ref mut x`.
A macro spelling with conflicting targets stays unresolved. Inactive spans are in `unread`.

For a census, copy at least 12 packages to separate subdirectories of a sample directory.
Run `blaze world DIR >DIR/world.jsonl` for each copy, then in `compiler/` run
`BLAZE_WORLD_SAMPLE=$sample zig build test -j3 -Dfilter='rust.world sample dot accesses'`.
Count source dot tokens in loaded files once, including macro tokens, with default features.
The same test checks each parsed literal and pattern label in active, checked functions
against the field ref count, exact byte span and shorthand marker. It lists mismatches by
file and byte offset. Macro arguments parsed only during expansion need separate tests.
The test attributes blocked bodies by reported checker failure. Other includes omitted refs
without evidence for a more specific cause. Use the same copies and flags for both versions.

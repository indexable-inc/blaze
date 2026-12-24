# Checking control flow

Run from `compiler/` with Zig 0.17.1.

```sh
export PATH="$(git rev-parse --show-toplevel)/compiler/tools/bin:$PATH"
export BLAZE_TEST_JOBS=2
zig build check -j2
zig build test -j2 -Dfilter=rust.flow
BLAZE_ORACLE=1 zig build test -j2 -Dfilter=rust.flow
zig build test -j2 -Dfilter=rust.flow.speed -Doptimize=ReleaseFast
zig build ladder -j2 -- "$fixture" --rung=flow --jobs=1
```

Use one small crate for `$fixture`. During coordinated rounds read the shared
flow score for library and corpus results.

`BLAZE_ORACLE=1`, on a Mac with the pinned toolchain, gives each fixture to rustc too, after our own check. It checks parameterized
functions and visitor impls as libraries and runs the zero-argument functions with expected
results. It checks receiver reservations against two scalar method calls,
runs a destructor fixture on normal and panic exits, and compares the order
of scrutinee destruction and the else branch under Rust 2021 and 2024.
The Zig tests evaluate scalar graphs and inspect cleanup edges directly.
The evaluator cannot execute destructor calls with unwind edges. The marker
test also evaluates an instrumented graph. It keeps the generated flag tests,
records marker digits at drop sites and routes overflow to the cleanup entry.
The normal result encodes the return value followed by both digits. The panic
result contains just the digits.

Use `runWithItems` with a per-body arena, the item worker, the thread's solver
cache and the erased signature output. The root expression can diverge. Its type alone cannot
supply the return place. `run` is for fixtures without nominal type queries.
Use `family` with an output list to collect graphs for closure bodies.
A diagnostic carries a Rust code and the offending origin. A gap propagates
as a Zig error. Only a successful graph is ready for code generation.

The ladder counts known functions and named initializers in each root before
item indexing. Use `--failures` for the root behind each failure. Vendored
workspaces use the dependency plan and report duplicate language items by name.
A missing dependency, failed expansion or unanswered item blocks the crate
even when individual bodies lower. Only successfully lowered bodies enter
the throughput calculation. One node is one expression or pattern. The
straight-line benchmark uses prebuilt typed columns and reports equivalent
source bytes. It includes allocation, building, checking, drop elaboration
and graph validation. It excludes parsing and type checking.

## Limits

The move analysis tracks locals and field paths. The borrow check has two
steps. `check/constrain.zig` gives every lifetime position of the body a node
and derives all "a outlives b" edges: from each call, impl header, impl
condition, projection, cast, aggregate, assignment and the signature itself.
`check/loans.zig` solves them once, for loans and for lifetimes. It accepts a
body when no access overlaps a live loan and no declared lifetime must outlive
one that it is not promised to. The bounds that type checking owes
(`typed.outlives`) are paid when their constraints were generated; one that was
not is `GapOutlives`.

An edge marked `guess` is stricter than the language, so a failure through it
proves no error: it is `unproved_lifetime`, at the place that made the edge.
Every proof that does not hold gives a place. Lifetimes written inside a body,
other than on a plain reference binding, are `GapRegionAnnotation`. A hidden
type that borrows is `GapOpaqueMemberConstraint`.

A loan holds while a live local has it in a lifetime position of its type, or
while the caller could keep it. Liveness runs backwards and separates use from
end: a local that will only be ended holds what its destructor can look at
(`check/reach.zig`, which knows `#[may_dangle]`). Then a forward pass takes each
loan from its borrow to the last holder, or to the write that replaces a
reference on its path. A conflict that depends on a `guess` edge is
`unproved_loan`, at the place of the conflict; every other one is an error. A loan that is live across a
suspension is `GapSuspendedLoan`.

The region pass checks reference returns and annotated bindings against
signature and predicate bounds. It follows nested references through arrays
and slices, enforcing invariance below mutable references. Direct calls can
return a static reference, one tied to a single late-bound input, or a shared
reference that keeps every input of its region alive. The
oracle distinguishes rustc's unnumbered lifetime diagnostic from numbered
errors. Higher-ranked closure requirements and opaque member constraints
remain open.

Formatting evaluates the source expressions once, then constructs a slot
per placeholder. Width and precision can share a count slot. The packet
builder receives a byte template and a shared reference to the slots.
The tests check the template and the call graph with synthetic language items.

`stored.zig` keeps one graph per generic body, of the library and of every crate.
A drop whose type depends on a parameter stays in it as a question. An instance
answers it in `drops/tidy.zig`: a drop that ends nothing goes, with its flag. Only
two bodies get a graph for their arguments, through the same record with a wider
key: one with `inline for` and one whose linear obligations depend on them. Ownership gaps
distinguish missing language items, unresolved projections and unknown
generic copy bounds so the ladder can report each cause separately.

Drop flags guard individual leaves of tuples, structural records and closure
environments. A consuming call moves the environment into the child graph.
Moving a field out of a concrete type with a destructor reports E0509.
A drop calls the one drop function of its type, an instance like any other.
`mono/glue.zig` builds it: the destructor, then one call per field, on normal and
unwind paths. Enums with consecutive implicit
discriminants switch to the active fields. Array loops share the next index
with their unwind path. Explicit discriminants and owned pointees remain open.
`coroutine.pair` makes resume and cancellation graphs from checked yields.
For an async function, `family` returns the constructor and appends resume
and cancellation graphs in that order. The last resume input replaces the
task context on each poll. The item fixture supplies the opaque definition
required by the signature query. The names pass and native instance builder
still need to support that path. Block tests use a closure definition for
each generator or async block until the names pass supplies those children.
Dropping suspended owned values, nested futures and loans live across suspension report gaps.
Structural validation checks references, ranges, phase and cleanup invariants.
It cannot prove the semantics of a graph.

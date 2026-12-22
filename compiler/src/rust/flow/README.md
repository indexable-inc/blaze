# Checking control flow

Run from `compiler/` with Zig 0.17.1.

```sh
zig build check
zig build test -Dfilter=rust.flow
python3 src/rust/flow/oracle.py
zig build test -Dfilter=rust.flow.speed -Doptimize=ReleaseFast
zig build ladder -- "$library/core" "$library/alloc" "$library/std" --rung=flow --jobs=3
zig build ladder -- ~/.blaze/corpus --rung=flow --jobs=6
```

The oracle reads literal fixture rows from `test.zig`. It checks parameterized
functions as libraries and runs the zero-argument functions with expected
results. It checks receiver reservations against two scalar method calls,
runs a destructor fixture on normal and panic exits, and compares the order
of scrutinee destruction and the else branch under Rust 2021 and 2024.
The Zig tests evaluate scalar graphs and inspect cleanup edges directly.
The evaluator cannot execute destructor calls with unwind edges. The marker
test also evaluates an instrumented graph. It keeps the generated flag tests,
records marker digits at drop sites and routes overflow to the cleanup entry.
The normal result encodes the return value followed by both digits. The panic
result contains just the digits.

Use `runWithItems` with a per-body arena, the item worker and the erased
signature output. The root expression can diverge. Its type alone cannot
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

The move analysis tracks locals and field paths. Loan liveness runs backwards.
When assignments give a reference multiple origins, a forward pass records
the loans reaching each block exit and each overwrite. This pass handles up
to 64 direct loans. Combinations with reborrows, reservations or captures
report gaps. Reborrows with a single origin keep their backing loans live.

The region pass checks reference returns and annotated bindings against
signature and predicate bounds. It follows nested references through arrays
and slices, enforcing invariance below mutable references. Direct calls can
return a static reference or one tied to a single late-bound input. The
oracle distinguishes rustc's unnumbered lifetime diagnostic from numbered
errors. Higher-ranked closure requirements and opaque member constraints
remain open.

Tuple drop flags guard individual leaves. Glue expands supported destructors
and fields on normal and unwind paths. Enums with consecutive implicit
discriminants switch to the active fields. Array loops share the next index
with their unwind path. Explicit discriminants and owned pointees remain open.
`coroutine.pair` makes resume and cancellation graphs from checked yields.
Source-level coroutine support requires typed bodies from the body checker.
Structural validation checks references, ranges, phase and cleanup invariants.
It cannot prove the semantics of a graph.

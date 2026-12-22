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

The oracle compiles only the literal test sources in `test.zig`. It compares
their expected codes and results with rustc. The Zig tests use the same table
to check the diagnostics or evaluate the lowered graphs. The cleanup test
inspects edges directly. The evaluator does not execute destructors.

Use `runWithItems` with a per-body arena, the item worker and the erased
signature output. The root expression can diverge. Its type alone cannot
supply the return place. `run` is for fixtures without nominal type queries.
A diagnostic carries a Rust code and the offending origin. A gap propagates
as a Zig error. Only a successful graph is ready for code generation.

The ladder counts known functions and named initializers in each root.
A missing dependency, failed expansion or unanswered item blocks the crate
even when individual bodies lower. Only successfully lowered bodies enter
the throughput calculation. One node is one expression or pattern. The
straight-line benchmark uses prebuilt typed columns and reports equivalent
source bytes. It includes allocation, building, checking, drop elaboration
and graph validation. It excludes parsing and type checking.

## Limits

The move analysis tracks whole locals. Direct loans use backwards liveness
and one loan origin per carrier. General outlives constraints, closure captures
and coroutine state machines remain open. The graph can describe richer
programs than the checker handles. Structural validation only checks references,
ranges, phase and cleanup invariants. It cannot prove the semantics of a graph.

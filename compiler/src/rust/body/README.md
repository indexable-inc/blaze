# Checking Rust bodies

From `compiler/`, use the installed Zig 0.17.1 toolchain.

```sh
zig build check
zig build test -Dfilter=rust.body
BLAZE_ORACLE=1 zig build test -Dfilter=rust.body
zig build ladder -Doptimize=ReleaseFast -- --rung=bodies --jobs=1 "$library/core"
zig build ladder -Doptimize=ReleaseFast -- --rung=bodies --jobs=4 "$corpus"
```

`BLAZE_ORACLE=1`, on a Mac with the pinned toolchain, asks rustc about each snippet of the tests after our own check,
and fails when one of the two accepts it and the other does not. Another code is printed. It emits metadata only.
The ladder accepts package roots, directories of packages and a corpus directory
containing `top5000.tsv`, `src/` and `index/`. It reads the corpus offline.
Use `--unlocked` to measure a different resolution without lock files.

## Reading the score

A single root shares the item database across body workers. Multiple roots run on independent workers. The corpus planner loads dependencies in build
order. A standalone package has no dependency graph. Neither mode runs build
scripts or procedural macros. Missing inputs and incomplete upstream passes
block the root. The denominator includes roots that failed to load. Body
counts cover known root definitions only. A missing expansion can hide
additional functions. The rung checks named initializers separately.
The score cannot certify borrowing, code generation or execution.

The per-core rate divides original source bytes or lines by summed time
spent lowering and checking successful source functions, including signature
queries. It excludes parsing, expansion, dependency planning, index construction,
failed checks and generated bodies. The explicit-call count uses the parsed
source before expansion. Wall time includes the upstream stages.

## Calling the passes

Use one symbol table per dependency closure. Build the item index before method
selection. Keep the item worker arena alive for the session. Pass a separate
arena to `lower` and `check` and give each worker its own local type interner.
The HIR, type columns and adjustment slices share the body arena. Read
`faults` before accessing columns. A failed check returns only the diagnostic.
Unsupported operations propagate named Zig errors to the ladder.

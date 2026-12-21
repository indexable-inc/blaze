# The native Blaze compiler

This directory is the `blaze` compiler: Rust and Blaze source in, signed machine code out,
with no LLVM, C toolchain or external linker. The Rust crates under `crates/` are the older
implementation and the standard library. Fix compiler bugs here.

## Build and test

Use Zig 0.17.1. The build refuses other versions and says where to look.

| Goal | Command, run in `compiler/` |
|---|---|
| Does it typecheck? | `zig build check` |
| Test one topic | `zig build test -Dfilter=<topic> --summary all` |
| Before a pull request | `zig build test && zig fmt --check .` |
| After changing `codegen/` or hardware kernels | `zig build test-bench` |
| Try it on a project | `zig build run -- check <path> --stats` |

A filter that matches nothing still passes, because five unnamed tests always run. If the summary
says 5 tests, yours did not run.

## How source becomes a program

1. **Load.** `front/manifest` reads `Cargo.toml` and features. `sema/workspace` finds crates and files.
2. **Parse and expand.** `front/lexer`, `front/parser`, then `front/macro` for `cfg` and `macro_rules!`.
   Expansion feeds new modules back into loading until nothing changes.
3. **Resolve names.** `sema/resolve` builds the item table. `sema/trait_index` answers "which impl?".
4. **Check types.** `sema/typeck`, then `sema/borrowck`. `blaze check` stops here.
   It does not yet type-check function bodies, so a wrong type or unknown method inside one passes.
5. **Lower.** `sema/lower` starts at the entry points and turns only reachable, monomorphized
   functions into SSA.
6. **Optimize.** `ir/opt` over the columnar SSA in `ir/ssa`.
7. **Emit.** `codegen/aarch64` or `codegen/x86_64`, wrapped by `macho`, `elf64` or `pe_coff`.
   `blaze run` can load code through `codegen/jit` instead, and `tier0/demand` compiles
   functions on first call.

`store/` caches the results of these steps by content. `fast/` holds the thread pool and
in-memory emitters.

## Where to change things

| Symptom or task | Start in |
|---|---|
| Valid syntax is rejected | `src/front/parser` |
| A macro or `cfg` expands wrongly | `src/front/macro` |
| A crate, feature or module is not found | `src/sema/workspace`, `src/front/manifest` |
| A name or import does not resolve | `src/sema/resolve` |
| The wrong impl or method is chosen | `src/sema/trait_index`, `src/sema/lower/traits/` |
| A type is inferred wrongly | `src/sema/typeck/` |
| A call lowers wrongly | `src/sema/lower/call/`, then `src/sema/lower/methods/` |
| A loop or iterator lowers wrongly | `src/sema/lower/iter/` |
| A std function is missing or wrong | `src/sema/lower/stdlib/`, `sysroot/` |
| It compiles, but the program misbehaves | `src/ir/opt`, then `src/codegen/` |
| A cached result is stale | `src/store/artifact_cache`, `src/store/dep_fn_cache` |
| A flag or its output is wrong | `src/cli/`, `src/report/` |

Prefer making the general path handle a case over adding a special case for one std method.

## Trying real projects safely

`blaze climb <workspace> --json` groups the errors of a whole workspace by cause.
A compiler bug on a large project can consume all memory on the machine in under a minute.
Cap memory and time on the first run of any new project.

Before a new experiment, search the recorded facts and dead ends: `rg -i <topic> agents/kb/`.

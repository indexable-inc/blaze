# The native Blaze compiler

This directory is the `blaze` compiler: Rust and Blaze source in, signed machine code out,
with no LLVM, C toolchain or external linker. The Rust crates under `crates/` are the older
implementation and the standard library. Fix compiler bugs here.

## Build and test

Use Zig 0.17.1. The build refuses other versions and says where to look.

| Goal | Command, run in `compiler/` |
|---|---|
| Does it typecheck? | `zig build check` |
| Fetch and verify the pinned ripgrep tree and its locked crates | `zig build fixtures` |
| Link the correctness suite without running it | `zig build test-link -Dtarget=x86_64-windows-gnu` |
| Test one topic | `zig build test -Dfilter=<topic> --summary all` |
| Run the paired body fixtures and snapshot checks | `zig build test -Dfilter=sema.check --summary all` |
| Before a pull request | `zig build test && zig fmt --check .` |
| After changing `codegen/` or hardware kernels | `zig build test-bench` |
| Try it on a project | `zig build run -- check <path> --stats` |

`test_runner.zig` runs tests in parallel worker processes, slowest first, and prints the count, the
total time and the slowest five. `BLAZE_TEST_JOBS` sets the workers and `BLAZE_TEST_LIMIT` the seconds
one test may take. Tests must not depend on order. Never assert on elapsed time in `test`: assert the
cause (a cache hit, a count, an outcome) and measure in `test-bench`, which runs one test at a time.

The first test build needs curl and network access for the ripgrep fixture.
Zig caches the verified tree and registry in its build cache. Test workers receive
that registry as CARGO_HOME. The runner prints each skipped test by name.

A filter that matches nothing still passes, because five unnamed tests always run. If the summary
says 5 tests, yours did not run.

## How source becomes a program

1. **Load.** `front/manifest` reads `Cargo.toml` and features. `sema/workspace` finds crates and files.
2. **Parse and expand.** `front/lexer`, `front/parser`, then `front/macro` for `cfg` and `macro_rules!`.
   Expansion feeds new modules back into loading until nothing changes.
3. **Resolve names.** `sema/resolve` builds the item table. `sema/trait_index` answers "which impl?".
4. **Check types.** `sema/typeck` registers signatures and runs `sema/borrowck`.
   The CLI then runs `sema/check` on active function and method bodies, including unused ones.
   `check` exits 0 for full coverage, 1 for errors, or 2 for incomplete coverage.
   Build, run and test stop on errors and allow incomplete bodies through to lowering.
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
| A type is inferred wrongly | `src/sema/check/` for bodies, `src/sema/typeck/` for declarations |
| A call lowers wrongly | `src/sema/lower/call/`, then `src/sema/lower/methods/` |
| A loop or iterator lowers wrongly | `src/sema/lower/iter/` |
| A std function is missing or wrong | `src/library_index.zig`, `src/sema/sysroot_loader.zig`, then `src/sema/lower/stdlib/` |
| It compiles, but the program misbehaves | `src/ir/opt`, then `src/codegen/` |
| A cached result is stale | `src/store/artifact_cache`, `src/store/dep_fn_cache` |
| A flag or its output is wrong | `src/cli/`, `src/report/` |

Prefer making the general path handle a case over adding a special case for one std method.

## Tracing a library method

The build runs `src/library_index.zig` on the vendored files listed in `build.zig`.
It expands integer impl macros and records source and dependencies by method name.
The temporary `Member` list tracks methods that use these bodies. An entry without
a matching declaration fails the build. The index includes all receiver widths for
each selected name, so check the resolved owner when debugging overloads.

At runtime `attachLibrary` adds candidate impls to the workspace. The parser records
body locations and `src/sema/lower/core/body.zig` parses the body on demand.
Run `zig build test -j6 -Dfilter='library bodies'` to exercise the installed CLI.

## Measuring body coverage

Run `blaze check <path> --json` and inspect `.bodies` for checked, total, errors and
the first unsupported construct per incomplete body, grouped by frequency.
The parser's function count includes declarations and inactive items. The coverage
denominator counts active bodies in the resolver. A poisoned expression must record
its first reason through `Body.unknown` before returning `TY_ERROR`.

`--stats` reports `body_hits` separately from parsed file cache hits. Use `--no-cache`
to force a walk. The check-only snapshot in `src/sema/check/snapshot.zig` stores
the ordered results for one expanded workspace. Edits invalidate the full vector.
Bump the snapshot version when changing checker semantics. Lowering always uses a
fresh walk to obtain the checked literal types.

## Trying real projects safely

`blaze climb <workspace> --json` groups the errors of a whole workspace by cause.
A compiler bug on a large project can consume all memory on the machine in under a minute.
Cap memory and time on the first run of any new project.

Before a new experiment, search the recorded facts and dead ends: `rg -i <topic> agents/kb/`.

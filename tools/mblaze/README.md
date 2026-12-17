# mblaze — Strict ISO C99 Stage-0 Bootstrap Compiler for Blaze

`mblaze` is a zero-dependency, human-auditable ISO C99 transpiler that lowers Blaze/Rust `.rs`
sources directly to deterministic, zero-UB ISO C99. It compiles cleanly under GCC, Clang, TinyCC,
and CompCert. The workspace driver uses POSIX processes for parallel work
and runs serially on Windows.

## Frozen-Snapshot + Auditable Portable Seed + DDC Plan

1. **2-Stage `mrustc` Path:** Grow `mblaze` along the bottom-up crate ladder (see
   [LADDER.md](LADDER.md)) until it compiles one pinned lean `blaze-min` snapshot directly to C99,
   then **freeze `mblaze`** permanently (zero ongoing C maintenance).
2. **Stepping-Stone Chain + Portable Seed:** Future releases advance via pure-source stepping
   stones (`mblaze -> v0.2 -> v0.3 -> ... -> latest`) and publish a fast 1-hop portable seed
   (WASM64/C) whose SHA-256 is provably derived from that chain.
3. **Diverse Double-Compiling (DDC) & `verify_chain`:** `mblaze` emits 100% deterministic C99
   (zero timestamps, zero host paths, zero pointer-order dependence). Building `mblaze` with two
   independent C99 compilers (Clang vs GCC/TinyCC) under `SOURCE_DATE_EPOCH=0` yields byte-identical
   C99 and Stage-2 == Stage-3 SHA-256 hashes, verifiable by anyone with `cc` + `git` via
   `tools/mblaze/src/verify_chain.c` (built-in FIPS 180-4 SHA-256, zero external libraries).

## Build & Verify

For a quick Stage-0 regression check, select one standalone fixture from
`tools/mblaze/tests` by its filename without `.rs`.

```sh
make -j2 -C tools/mblaze test-stage0-case CASE=31_emit_c99_slices OUT=/tmp/blaze-stage-out/gated
```

Make reuses the Stage-0 compiler at `OUT` while its sources, headers and
Makefile are current. Use a separate `OUT` when changing compiler flags.
Each run emits fresh C in a private directory, compiles and runs it at
`-O0` and `-O1`, and checks for zero exits and identical stdout. The first
failure stops the check. This skips the workspace graph and Stage-1 build.
Use `test-ladder` for external crates and expected stdout, and `test-host`
for host and exit-code fixtures.

Use Make's job slots to compile the C sources in parallel. Give concurrent builds
different `OUT` paths so each uses its own object directory. Make tracks source
and header changes. Changing `CC`, `CFLAGS` or `SANFLAGS` updates
`$OUT.obj/flags.stamp` and rebuilds all parallel objects.

```sh
make -C tools/mblaze -j4 mblaze-parallel CC=clang SANFLAGS= OUT=/tmp/mblaze-fast
make -C tools/mblaze -j4 mblaze-parallel CC=clang OUT=/tmp/mblaze
```

Both use strict C99 with conversion and sign-conversion warnings. The second build
also enables ASan and UBSan.

```sh
# 1. Build mblaze (strict ISO C99 + ASan/UBSan)
cc -std=c99 -O2 -Wall -Wextra -Werror -Wpedantic -Wconversion -Wsign-conversion -fsanitize=address,undefined \
  tools/mblaze/src/arena.c tools/mblaze/src/diag.c tools/mblaze/src/lexer.c tools/mblaze/src/macro.c \
  tools/mblaze/src/clone.c tools/mblaze/src/core_prelude.c tools/mblaze/src/const_eval.c \
  tools/mblaze/src/trait_solver.c tools/mblaze/src/workspace.c tools/mblaze/src/process_pool.c \
  tools/mblaze/src/parser.c \
  tools/mblaze/src/resolve.c tools/mblaze/src/emit_c99.c tools/mblaze/src/main.c -o /tmp/mblaze

# 2. Run full suite (27/27 tests incl. 37 real crates live + 16 leaf .o + 39 full real crates .o + 5-mod harness)
cc -std=c99 -O2 -Wall -Wextra -Werror -Wpedantic -Wconversion -Wsign-conversion \
  tools/mblaze/tests/verify_stage0.c -o /tmp/verify_stage0
/tmp/verify_stage0 --ladder /tmp/mblaze tools/mblaze cc -fsanitize=address,undefined

# 3. Run zero-dep DDC SHA-256 chain verifier across all 82 targets (pass --cc1 clang --cc2 gcc-14 --cc3 filcc for 3-family DDC)
cc -std=c99 -O2 -Wall -Wextra -Werror -Wpedantic -Wconversion -Wsign-conversion \
  tools/mblaze/src/verify_chain.c -o /tmp/verify_chain
/tmp/verify_chain
```

## Tracing a `using` argument

1. In [parser.c](src/parser.c), `parse_using_clauses` records requirements in declaration
   order. `parse_with_binding` lowers providers to scoped `let using` bindings and keeps
   the body as the block's tail expression.
2. In [clone.c](src/clone.c), `clone_usings` substitutes each requirement's type.
   `mb_clone_expr_subst` discards resolved arguments so each specialization chooses its own.
3. In [resolve.c](src/resolve.c), follow `resolve_using_signature`, then
   `resolve_using_for_call` and `select_using`. Check `closure_ensure_using_capture`
   for enclosing providers and `resolve_drop_with` for contextual cleanup.
4. In [emit_c99.c](src/emit_c99.c), `finish_abi_call` emits array result storage
   first when needed, then the receiver if present, ordinary arguments and finally
   `using` arguments in declaration order. Bare function pointers include those
   trailing arguments in their explicit parameter list. Check the same order in
   `emit_fn_sig` for prototypes and definitions across shards and in
   `push_vtable_sig` for vtable slots and wrappers, where `_data` replaces `self`.

[test_shards.sh](tests/test_shards.sh) compares single-file and four-shard output for
[scopes and closures](tests/80_using_scopes.rs),
[cross-module containers](tests/81_using_cap_containers.rs),
[generic and dynamic dispatch](tests/82_using_dispatch.rs), and
[`Provide` and `DropWith`](tests/83_using_provide_drop.rs).

Run these static checks from the repository root. They leave linking, generated C,
fixture execution and Stage-1 compatibility unchecked.

```sh
cc -std=c99 -Wall -Wextra -fsyntax-only tools/mblaze/src/*.c
cc -std=c99 -Wall -Wextra -Itools/mblaze/src -Itools/mblaze/runtime -fsyntax-only \
  tools/mblaze/tests/test_abi_contract.c tools/mblaze/tests/test_drop_match.c \
  tools/mblaze/tests/test_mono.c tools/mblaze/tests/verify_stage0.c
bash -n tools/mblaze/tests/test_shards.sh
git diff --check
```

## Windows ARM64 host

Put LLVM-MinGW's `bin` directory on `PATH` and run these commands from the
repository root in Command Prompt. With `CC` unset, `bootstrap.cmd` prefers
`aarch64-w64-mingw32-clang.exe` on ARM64, including under an emulated shell.
The live harness reuses the Stage 0 compiler from the first command.

```bat
bootstrap.cmd --verify-stage0 --stage1
target\bootstrap\stage1\blaze-bootstrap.exe --help
bootstrap.cmd --stage1-live --mblaze-bin target\bootstrap\stage0\mblaze.exe
```

To run just the Stage 0 suite and real-crate harness, use
`bootstrap.cmd --stage0-only --verify-stage0`. Windows runs these checks serially.

Stage 1 selects `aarch64-pc-windows-msvc` by default on a Windows ARM64 host.
To check target resolution without an offline sysroot, run

```bat
target\bootstrap\stage1\blaze-bootstrap.exe build --manifest-path crates\blaze-bootstrap\tests\front\Cargo.toml --target aarch64-pc-windows-msvc --print-closure
```

Windows ARM64 output is experimental. Stage 1 links PE32+ executables with
an `.exe` suffix unless an explicit output path is supplied. To build and run
the freestanding smoke test from a native Windows ARM64 command prompt, use

```bat
target\bootstrap\stage1\blaze-bootstrap.exe build --manifest-path crates\blaze-bootstrap\tests\freestanding\Cargo.toml --no-sysroot
target\blaze-bootstrap\freestanding.exe
echo %ERRORLEVEL%
```

The program returns 42. Every crate in a `--no-sysroot` build must declare
`#![no_core]`. Regular projects, including `#![no_std]` crates that use
`core`, require an offline sysroot containing the target.

The release workflow provides `windows-arm64-bootstrap` and
`windows-arm64-sysroot` as separate Actions artifacts. Extract both from the
same workflow run into `target\bootstrap` and `target\sysroot` respectively.
The compiler checks the manifest against its embedded toolchain ID.
This fixture prints `hello from Windows ARM64` from an `atexit` callback and
returns 8, the pointer size in bytes.

```bat
target\bootstrap\stage1\blaze-bootstrap.exe build --sysroot target\sysroot --manifest-path crates\blaze-bootstrap\tests\windows-arm64\Cargo.toml
target\blaze-bootstrap\windows-arm64.exe
echo %ERRORLEVEL%
```

The reference emitter supports scalar Windows variadic calls and definitions.
Windows ARM64 executables use loader-managed static thread-local storage
with alignment up to 8192 bytes. Stage 1 honors named Windows `raw-dylib`
imports, including `link_name` and `+verbatim`. The `windows-tls` fixture
checks DLL resolution, initialization and isolation across two threads.
The PE entry passes UTF-8 arguments to C main and lang_start, including
empty arguments, and exits with code 87 on invalid UTF-16. PE unwind
metadata covers canonical frame-pointer functions with integer and
floating-point saves, multiple exits, and large function fragments.
Unrecognized frames use end-only records. The default panic strategy is
abort. Select `panic = "unwind"` in the active profile to run Rust cleanup
and catch handlers. The ARM64 SEH protocol is private to Blaze. Unwinding
across DLLs or a non-unwinding ABI is unsupported.

To build the Stage 2 CLI and its companion executables from the repository
root, use the same Stage 1 and sysroot for all three binaries.

```bat
target\bootstrap\stage1\blaze-bootstrap.exe build -p blaze-cli --bin blaze --sysroot target\sysroot --out target\blaze.exe
target\bootstrap\stage1\blaze-bootstrap.exe build -p blaze-launcher --bin blaze-launcher --sysroot target\sysroot --out target\blaze-launcher.exe
target\bootstrap\stage1\blaze-bootstrap.exe build -p blaze-fact-shim --bin blaze-fact-shim --sysroot target\sysroot --out target\blaze-fact-shim.exe
target\blaze.exe --version
```

Keep the companion executables beside `blaze.exe`. The release test in
`.github/scripts/windows-arm64-stage2.sh` demonstrates how to install the
packaged sysroot and build the storage and Rust unwind fixtures offline.
For trusted local projects, `blaze run --allow-all` runs a standalone PE.
Adding `--jit` requests code on demand in a single-use launcher. Both modes
give the program unrestricted access under your Windows account. Windows
cannot enforce individual capability grants for these runs.

To check Stage 0 with MSVC, run the following in a separate ARM64 Developer
Command Prompt with the ARM64 build tools installed.

```bat
set "CC=cl"
bootstrap.cmd --stage0-only
```

Stage 1 needs LLVM-MinGW because the generated C represents zero-sized Rust
markers with empty structs. MSVC rejects these structs and some static
initializers. Clang targeting the Microsoft ABI gives an empty struct four
bytes, changing the layout of types that contain it.

## Parallel workspace checks

`mblaze --check --workspace DIR -j4` reads and lexes dependencies in
parallel, then processes them in graph order. Add `--check-crates` to check
each crate separately with its dependencies and replay diagnostics in graph
order. The compiler accepts `-j4`, `-j 4` and `--jobs 4`. The job count
ranges from 1 through 1024 and defaults to one.

From the repository root, run `mblaze --check --workspace tools/mblaze/tests/scope_driver`
to check the generic scope walk without compiling all of bootstrap. The fixture
calls `resolve_crates` with concrete source and worker types so Stage-0 checks
generic bodies that a standalone `blaze-scope` check skips.

`--print-graph-deps` extends each `--print-graph` row with tab-separated
fields for direct dependency indices, crate directory and active features.
Indices refer to zero-based output rows. Lists use commas.

For a static bootstrap audit, each row of [stage1_graph.txt](tests/stage1_graph.txt)
lists a package followed by its direct dependencies with the bootstrap features
enabled. Use package names even for renamed imports. When manifests change,
review the affected rows against the manifests and update the active
`package/feature` entries in [stage1_graph.awk](tests/stage1_graph.awk).
`test-ladder` runs the workspace driver's `--stage1` cases and compares
packages, edges and features with `--print-graph-deps` in any dependency order.

From the repository root, summarize the fixture before updating the package
counts in the Makefile and `tests/test_workspace.c`. Each row contributes
one package and one edge per remaining field.

```sh
awk '{ edges += NF - 1 } $1 == "blaze-bootstrap" { direct = NF - 1 }
     END { print NR, "packages,", edges, "edges,", direct, "direct bootstrap dependencies" }' tools/mblaze/tests/stage1_graph.txt
```

To time an older compiler against a new build, run this from the repository root.

```sh
sh tools/mblaze/tests/compare_checks.sh /tmp/mblaze-wt-fast /tmp/mblaze-wt-final
```

The script checks the `blaze-bootstrap` main file and each crate in the
`blaze-code` graph. For older compilers without `--check-crates`, the
`blaze-code` baseline includes `--print-graph` and one `--workspace-pkg`
process per crate in graph order. The new build checks the graph in one
invocation per job count. The script compares stdout, stderr and exit status
against the baseline at both `-j1` and `-j4`. Matching diagnostics with
exit 1 count as a match even though the compiler rejected the input.

Bootstrap reuses generated C and objects under `<out-dir>/cache/{c,obj}`.
It checks the copied bytes against SHA-256 sidecars before installing them.
Object keys include compiler bytes and, for Clang and GCC, preprocessed input.
Both `--no-cache` and `--verify-ddc` bypass the cache. On POSIX, bootstrap
locks `<out-dir>/.bootstrap.lock` for the build, including uncached runs,
because logs, stage outputs and receipts share that directory. Use different
output directories for simultaneous builds and leave the lock file in place.

To compare serial and parallel output, run these commands
from the repository root. Omit the bootstrap argument to skip the cold,
warm, bypass and damaged-cache runs of `--subset-29`. The
`test-process-pool` target exercises the worker pool in isolation.

```sh
make -C tools/mblaze test-process-pool CC=clang SANFLAGS= OUT=/tmp/mblaze-fast
make -C tools/mblaze -j4 mblaze-parallel bootstrap CC=clang SANFLAGS= OUT=/tmp/mblaze-fast
sh tools/mblaze/tests/test_parallel.sh /tmp/mblaze-fast /tmp/mblaze-fast-bootstrap
```

## Host CLI checks

Run `make -j2 -C tools/mblaze test-host CC=clang OUT=/tmp/mblaze` against a built
compiler to check native exit statuses, path operations, file reads and map lookups.
The host fixture also calls the bootstrap executable writer on a hard link to its
running image, checks for a fresh inode, and runs the replacement. Rebuild
`mblaze` after editing its host prelude before running this check.
Programs using the host prelude link `runtime/mblaze_std_shim.c`. The generated
entry point forwards argv and unwraps `std::process::ExitCode` into the process status.


## Bootstrap receipts

Use `mb_verify_bootstrap_receipt` to check an mblaze receipt. It validates the
BZHC01 Merkle chain and interprets its hashed `version_tag` as the evidence kind.
The general-purpose BZHC01 verifier checks framing and hash links only.

| Kind | SHA-256 in `output_seed_hash` | `stage2_eq_3_hash` |
| --- | --- | --- |
| `live_harness` or `live_harness_subset29` | Executed harness | Zero |
| `stage1_only` | Linked Stage 1 compiler | Zero |
| `stage1_override` | Supplied compiler used for a smoke run | Zero |
| `stage2_eq_3_fixpoint` | Stage 2 compiler | Equal Stage 3 hash |

Only a two-hop receipt can end in a fixpoint. Its second source hash covers
the complete `blaze-cli` directory and every local library package in its
`--print-graph` closure, plus `pins/`, `Cargo.toml`, `Cargo.lock` and `blaze.lock`.
The driver hashes each sorted repository-relative path, a zero byte, and the
file's SHA-256 into one SHA-256 digest before and after the builds. Changed
inputs or unequal binaries prevent receipt emission. The unsigned chain records
the comparison made by the driver. Reproducing the build and authenticating
the compiler remain separate checks.

`make -C tools/mblaze test-abi-contract CC=clang` exercises forged evidence.
`make -C tools/mblaze test-stage1-driver CC=clang` also checks live receipts
and uses fixture compilers to test both outcomes of the binary comparison.

## Diagnostics


```sh
/tmp/mblaze --group-errors --max-errors 16 --check path/to/lib.rs
make -C tools/mblaze error-census
/tmp/mblaze_error_census --workspace path/to/crate --jobs 8 --check-only
```

Multi-error recovery across items is enabled by default. `--all-errors` and
`--keep-going` explicitly request the default behavior. `--group-errors` and
`--error-summary` group diagnostics on stderr. `--jsonl-errors` writes JSONL to
stderr. `--max-errors` caps diagnostics for the invocation, including errors in
external crates (default 64, range 1..1024).

`--emit-partial` emits partial C after recoverable resolution errors and returns
exit status 1. `--check` stops after resolution.

For a small set of workspaces, run
`sh tools/mblaze/tests/check_owners.sh /tmp/mblaze blaze-flow blaze-build blaze-bootstrap blaze-bootstrap/main`
from the repository root. This checks one graph at a time to bound memory use.
Each row separates diagnostics in the target crate from the workspace total
and reports the checker exit status. It also prints diagnostics in blaze-own,
blaze-format-core and blaze-memchr that dependent instantiations can expose.
An unexpected diagnostic, a crashed checker or a full diagnostic buffer
stops the report because its counts may be incomplete.

The census groups diagnostics and deduplicates repeated reports at exact source locations.
Add `--locations` to print each diagnostic after the summary for site-by-site comparison between runs.
Its `--emit-partial` mode uses Clang to check the partial C output.

Use `--crate-status` to append `CRATE PASS <crate-name>` or
`CRATE FAIL <crate-name>` for each crate in discovery order. PASS means the
mblaze process exited with status zero. Nonzero exits, signals, and timeouts
produce FAIL. Diagnostic counts and the Clang phase are independent of this
status.

From the repository root, compare two compiler builds with bash or zsh.
Substitute your compiler paths as needed. The first column lists crates that
passed only before, and the second lists crates that passed only after.

```bash
/tmp/mblaze_error_census --mblaze /tmp/mblaze-before --workspace crates/blaze-bootstrap --check-only --crate-status > before.log
/tmp/mblaze_error_census --mblaze /tmp/mblaze-after --workspace crates/blaze-bootstrap --check-only --crate-status > after.log
LC_ALL=C comm -3 \
  <(awk '$1 == "CRATE" && $2 == "PASS" {print $3}' before.log | LC_ALL=C sort -u) \
  <(awk '$1 == "CRATE" && $2 == "PASS" {print $3}' after.log | LC_ALL=C sort -u)
```

Run `make -C tools/mblaze test-diag` to test diagnostics. Set `OUT` to a unique
absolute path such as `/tmp/mblaze_w1_san` to isolate the compiler, test runner,
and diagnostic fixtures in concurrent runs.

After building mblaze, use the same `OUT` to check workspace crate resolution
before emitting C99 and compiling objects with warnings treated as errors.

```sh
timeout 125 make -C tools/mblaze CC=clang OUT=/tmp/mblaze_w1_san test-workspace-c99 WORKSPACE_CRATES=blaze-ids
```

`WORKSPACE_CRATES` defaults to `blaze-memchr blaze-ids blaze-id blaze-code`.
Optionally override it with `WORKSPACE_CRATES=blaze-ids` as above, or a quoted
list such as `WORKSPACE_CRATES="blaze-ids blaze-id"`. The target uses the existing
compiler at `OUT` and leaves `<OUT>_<crate>.c` and `<OUT>_<crate>.o` for inspection.

## Implemented Subset (Stage 0 + M2 + Rung 1..3 + Waves D–K)

- **Wired Engines & Runtime Shims (Waves F–K):**
  - **40 Real Crates (`39/39` full `.o` + `blaze_sys` PAL) + 37 Live ASan+UBSan Execution (Waves H–K):** **39/39** complete unmodified real Blaze crates compile to strict ISO C99 `.o` (**37 executing live under ASan+UBSan, 82/82 DDC SHA-256 verified**), including `blaze-own` (55 files / 56.6K LOC / 205 `using` clauses), `blaze-text` (55.7K C99 lines + compile-time 128-bit Ryu `POW5`/`POW5_INV` tables), `blaze-tar` (66.6K C99 lines), `blaze-cond` (77.0K C99 lines BDD/cfg solver), `blaze-data` (39.3K C99 lines), `blaze-zstd`, `blaze-deflate`, `blaze-regex`, `blaze-roots`, `blaze-meter`, `blaze-reclaim`, `blaze-trace`, `blaze-machine`, `blaze-units`, `blaze-semver`, and `blaze-queue` — with zero duplicate `--extern` or `mb_lib_keep_*` linker symbols and full Linux 8 MB ASan stack + strict C99 `posix_madvise` cleanliness! Wave K added `#[rustc_comptime]` body stubbing, `const_eval` `&mut self` writeback + 128-bit static table emission, `dyn Trait` vtable/coercion/DST fixes, trait-vs-trait and trait-vs-inherent `__t__<Trait>` method disambiguation, `ManuallyDrop<T>` auto-deref, `#[derive(Default)]` `T::default()`, `RangeBounds`, `MbUtf8Chunks`/`MbUtf8Chunk`, `Iter::try_fold`/`skip_while`/`flatten`, `FilterIter::all`/`any`, `iter::from_fn` `.any()`/`.all()`, `slice::binary_search`/`sort_unstable_by_key`, `Reverse<T>`, and iterative `else if` flattening in `resolve.c`/`emit_c99.c`.
  - `src/core_prelude.{h,c}` wired into `resolve.c` (58 built-in `core::`/`alloc::` types including
    `Location`, `Allocator`, `NonZero*`, `Ordering`, `Pin`, `Layout`, `ManuallyDrop`, `Simd`; 69
    built-in traits; 393 methods).
  - `src/workspace.{h,c}` wired into `main.c` (`mblaze --workspace <crate-dir>` automatic
    Cargo.toml topological dependency resolution + `--print-graph`).
  - Portable ISO C99 **`core::simd::Simd<T, N>`** lowered to nominal structs (`Simd__<T>__<N>`)
    with element-wise ops, `from_array`/`splat`/`from_slice`/`from_le_bytes`/`to_array`/`as_array`/
    `rotate_elements_{left,right}`/`interleave`/`swizzle` — proven live on full unmodified
    `crates/blaze-blake3`!
  - Defaulted generic type/const params, GATs (`type Item<T>`), transitive & glob `pub use`,
    overloaded generic trait-method return-type disambiguation (`Narrow<T>`/`Widen<T>`), computed
    array length expressions (`[T; MAX_DEPTH + 1]`), and full `str`/`slice`/`Range` helpers.
  - `src/const_eval.{h,c}` wired into `resolve.c` / `emit_c99.c` for compile-time `const fn` &
    inherent enum `const fn` methods, const struct/enum/array initializers, and `const` array
    lengths (`PackageEdition::BLAZE_DEFAULT`, `const N: usize = ...`).
  - `src/trait_solver.{h,c}` wired into `resolve.c` / `emit_c99.c` for `Deref::deref` auto-deref
    method resolution and associated type projections (`F::Bits`, `Self::Target`).
  - `runtime/mblaze_intrinsics.h` + `runtime/mblaze_atomics.h` included by every emitted C99 unit
    (hardware/portable atomics including `compare_exchange`/`fetch_{add,sub,and,or,xor}`, bit ops,
    unaligned loads/stores, big/little-endian `from_be_bytes`/`to_be_bytes`).
  - ISO C99 sret `[T; N]` return lowering, `[T; 0]` pedantic-safe sizing, `FnMut` mutable-pointer
    closure captures, full `chunks`/`chunks_exact`/`chunks_exact_mut`/`zip`/`rev`/`take_while`/
    `filter`/`fold`/`count`/`first_chunk::<N>`/`get_mut` slice & iterator lowering.

- **Multi-Crate & Macros:** Repeatable `--extern <name>=<path>` cross-crate loader with isolated
  `crate::` roots, `pub use` re-exports, `use Enum::*;` glob variant imports, order-independent
  sibling-module macro tree prescanning (`mb_prescan_mod_tree`), `use Macro_ as Macro;` aliases
  (`T![#]`, `$crate`), and cross-crate `#[macro_export] macro_rules!` expansion; portable
  host `#[cfg(...)]` / `cfg!(...)` evaluator (modules importing `core::arch` or `std::arch`
  use `target_arch="c99"` to select portable implementations,
  `debug_assertions=false`, no-op `debug_assert*!`); built-in `offset_of!`, `matches!`, `assert!`,
  `assert_eq!`, `assert_ne!`, `panic!`, `unreachable!`, `todo!`, `unimplemented!`, `format!`,
  `vec!`, `write!`, `writeln!`, `stringify!`, `thread_local!`, `cfg_if!`.
- **Generics, Const Generics, Traits & Fn Pointers:** Generic & `const N: usize` / `const B: bool`
  `struct`/`enum`/`fn`/`impl` + demand-driven monomorphization, `<T>::MAX`/`MIN`/`BITS`, associated
  types/consts, `impl Trait` args/returns + `Option<impl Iterator>`, `dyn Trait` fat pointers,
  true ISO C99 `fn(A) -> R` function pointers (from non-capturing closures & free functions),
  default struct field values, `extern "ABI"` fns/blocks.
- **Full Primitives, UTF-8, Rust 2024 & Blaze Capabilities:** Portable ISO C99 128-bit `u128`/`i128`
  (zero `__int128` GNU extension), `f32`/`f64` floats, 32-bit Unicode `char` + `Chars` / `CharIndices`
  / `Lines` UTF-8 iterators, `const` pattern matching, C99 reserved keyword escaping, `with`/`using`
  capability threading, Rust 2024 let-chains, labeled loops & value blocks, destructuring pattern
  params, slice patterns, `&[u8; N]` byte strings, `split_first_chunk::<N>`, deferred `let x;` /
  `let x = None;` / untyped-int inference, `Option`/`Result` combinators (`map`/`map_err`/`map_or`/
  `or_else`/`unwrap_or_default`/`is_some_and`/`is_none_or`), `Iterator` (`map`/`find`/`all`/
  `position`/`rposition`/`eq`/`from_fn`), `memchr`, and C99 `core` prelude (`runtime/mblaze_core.h`
  + `runtime/mblaze_rt.h`).

### Check individual Stage-1 objects

With an existing compiler, run the same workspace selection and C99 optimization
as the link driver. This target promotes Clang warnings to errors and keeps each
generated C file and object beside the compiler. Use library names from
`--workspace crates/blaze-bootstrap --print-graph` or `main` for the executable.

```sh
make -C tools/mblaze -j2 test-stage1-units CC=clang OUT=/tmp/mblaze_stage1 STAGE1_UNITS="parser blaze_flow blaze_lir blaze_typeck blaze_emit blaze_build main"
```

For a runtime probe after editing generated C, relink the self-contained main
unit with both runtime shims. This leaves the full bootstrap build intact.

```sh
make -C tools/mblaze -j2 stage1-debug-link CC=clang OUT=/tmp/mblaze_stage1 STAGE1_MAIN_C="$stage1/obj/blaze_bootstrap_bin.c"
timeout 10 /tmp/mblaze_stage1_stage1_debug --help
```

Use the full `bootstrap --stage1 --jobs 2` build for verification. The debug
link omits the library object collision audit and uses unoptimized C.

### Reproduce a Stage-1 type error

Check the failing body before repeating the full Gate D build. From the
repository root, use the smaller front-end fixture for a standard library
or fixture function. The default context uses the actual CLI dependencies.

```sh
make -j2 -C tools/mblaze stage1-check-item ITEM='core::prefetch_read,helper::two,helper::check_projected_field' ITEM_CONTEXT=front-smoke
make -j2 -C tools/mblaze stage1-check-item ITEM=core::prefetch_read
```

Make rebuilds Stage 1 as needed. Both body probes accept `ITEM_CONTEXT=front-smoke`,
`ITEM_CONTEXT=blaze-bootstrap` or the default `ITEM_CONTEXT=blaze-cli`.
To check compiler edits before rebuilding, pass `STAGE1_EXE=/absolute/path`
to either probe. Make requires an executable, skips the build graph and
marks the log `compiler=pinned`. This runs the selected binary exactly as
linked, even if its source has changed. Gate D rejects this override.

Use a unique `crate::function` or the 32-digit hex item key from a diagnostic
in the same build context. To check several bodies, pass a comma-separated
list in one `ITEM` or `--check-item` argument. Stage 1 resolves all selectors
against one workspace graph before checking bodies in order. The first
error stops the batch.

For a named free constant, pass its hex key to evaluate the initializer and
its dependencies without linking. For example, to replay `RESOLVE_CRATE`
from the CLI build, use the constant's key from the error.

```sh
make -j2 -C tools/mblaze stage1-check-item ITEM=671685cefdec49623e0a745ff99be8f6
```

### Check bodies touched by a Git diff

Run from the repository root. By default, `stage1-check-changes` compares the
working tree to `HEAD`, including staged and unstaged edits and non-ignored
untracked Rust files. Set `BASE` to another commit or branch, and optionally
set `PATH_FILTER` to one workspace-relative Rust file or directory.

```sh
make -j2 -C tools/mblaze stage1-check-changes
make -j2 -C tools/mblaze stage1-check-changes BASE=origin/main ITEM_CONTEXT=front-smoke PATH_FILTER=crates/blaze-bootstrap/tests/front
make -j2 -C tools/mblaze stage1-check-changes ITEM_CONTEXT=blaze-bootstrap PATH_FILTER=crates/blaze-bootstrap/src STAGE1_EXE=/tmp/blaze-stage-out/stage1-blaze-bootstrap-O1
```

Make writes a unique manifest under `STAGE1_SMOKE_DIR` before rebuilding
and stops if generation fails or no Rust ranges match. The logged command
includes the manifest path. To inspect ranges without a build, run
`sh tools/mblaze/changed-items.sh HEAD crates/blaze-bootstrap/src`.
Each tab-separated row gives the path, first new line and line count.
A zero count marks a deletion after the given line.

Coverage is partial. Stage 1 reports ranges it cannot map to checkable
bodies in the selected context. Both probes skip the dedicated borrow
checker, instance walk, native emission and link. Run the matching smoke
test and Gate D to verify the executable.

### Reuse an optimized Stage-1 compiler

Keep the default `STAGE1_OPT=0` while editing the compiler for quick rebuilds.
For repeated checks with a fixed compiler, pass `STAGE1_OPT=1` or
`STAGE1_OPT=2` on each invocation. This compiles every shard and both
runtime shims at `-O1` or `-O2`, respectively.

```sh
make -j2 -C tools/mblaze OUT=/tmp/blaze-stage-out/gated STAGE1_OPT=1 stage1-check-item ITEM=core::prefetch_read ITEM_CONTEXT=front-smoke
make -j2 -C tools/mblaze OUT=/tmp/blaze-stage-out/gated STAGE1_OPT=2 JOBS=8 stage1-blaze-bootstrap
make -j2 -C tools/mblaze OUT=/tmp/blaze-stage-out/gated STAGE1_OPT=2 JOBS=8 gate-d
```

Use the same `OUT` and `SHARDS` to reuse `graph.mk` and generated C across
successive builds. Concurrent Make invocations should use separate `OUT`,
`STAGE1_SMOKE_DIR` and custom `STAGE1_BIN` paths. All three modes compile the files in
`$(OUT).stage1/shards-<count>/shards.list` in parallel and link them in
manifest order with the two runtime shims. `SHARDS` defaults to 16 function
shards plus a separate main unit. Set `JOBS` to a positive integer to limit
parallel C compiler workers independently of Make's `-j`. The default uses
the host CPU count, capped at the number of translation units.

```sh
make -C tools/mblaze stage1-blaze-bootstrap-O2 SHARDS=16 JOBS=8
```

The `stage1-blaze-bootstrap-O1` and `stage1-blaze-bootstrap-O2` goals select
the matching optimization level for that Make invocation. Make appends
`-O1` or `-O2` to the compiler's base path, including a custom `STAGE1_BIN`.
Leave the suffix off that variable. The default `-O2` executable is
`/tmp/blaze-stage-out/stage1-blaze-bootstrap-O2`.
Gate D, Gate E, body probes and smoke checks publish under `STAGE1_SMOKE_DIR`
at level 0 and in its `O1/` or `O2/` subdirectory at higher levels.
For example, the optimized Gate D command above writes
`/tmp/blaze-stage-out/O2/stage2-blaze`. The hello fixture manifest and
smoke checks' offline records stay at the shared input root.
Standalone smoke checks require the matching linked compiler.

Gate D and Gate E share Stage-1 objects and executables across `OUT` paths
through `STAGE1_CACHE_DIR`. It defaults to `$HOME/.cache/mblaze/stage1`
when `HOME` is set and nonempty. Otherwise sharing defaults to off.
Pass `STAGE1_CACHE_DIR=` to disable sharing explicitly. `make clean` removes
the generated shard directories for the selected `OUT` and keeps the cache.

SHA-256 object and binary keys include the optimization level, cache schema,
compiler command, version, tool bytes, flags
and relevant environment variables. Object keys cover source, runtime headers
and preprocessed input. Each shard key also covers its filename and the
complete `shared.h`. A body-only edit can reuse the other shards, while
a shared declaration change recompiles every shard. Link keys include linker
bytes, `LDFLAGS`, and the ordered object snapshots passed to the linker.
The link puts `-pthread` and `-lm` after the objects. Writers install
a payload named by its digest before atomically replacing the key's
`.sha256` pointer. Readers verify a private copy and rebuild missing or
corrupt entries.

Keep both caches local and writable only by trusted users. Anyone who can
replace both a payload and its digest can supply executable code. Keep sources
and tools stable during a build. Start a fresh cache after changes to SDK
libraries or hidden wrapper dependencies. A wrapper must forward tool probes
and expose changes in its behavior through the hashed command, tool bytes,
version or environment. Disable caching if it cannot do so.

For direct emission use `mblaze input.rs --emit-shards out --shards 16`.
Both `--shards` and `SHARDS` accept unsigned decimal counts clamped to 1–256.
Compile only the relative paths in
`out/shards.list` with the runtime include directory on the search path.
For host programs compile both `mblaze_std_shim.c` and `mblaze_sys_bridge.c`
with `-DMBLAZE_SHARDED=1` so they use the state defined by `shard_main.c`.
Reusing a directory with a smaller count can leave unlisted files.
`shared.h` holds types, declarations and inline helpers. `shard_main.c`
owns the entry point, shared runtime state, constants and vtables. The
remaining files group functions by FNV-1a of the mangled name modulo the
count. For a single translation unit continue to use `-o output.c`.

Run `make -C tools/mblaze test-shards CC=clang` for emission and linkage
checks (also included in `make -C tools/mblaze test`) and
`make -C tools/mblaze test-stage1-cache CC=clang` for cache
reuse and recovery. Neither runs a gate.

For a syntax-only shard audit from the repository root, check each script
separately. A single `sh -n` treats additional paths as script arguments.

```sh
git diff --no-ext-diff origin/main -- tools/mblaze
git diff --check
(
    set -e
    cd tools/mblaze
    cc -std=c99 -Wall -Wextra -fsyntax-only src/*.c
    for script in stage1-cache.sh tests/test_shards.sh tests/test_stage1_cache.sh; do
        sh -n "$script"
    done
)
```

### Rebuild Stage-1 and probe Gate D

From the repository root, use a dedicated Stage-0 path for the incremental
debug build. Both probes rebuild Stage-1 if needed. `stage1-front-smoke`
compiles and runs the front-end fixture without a timeout and checks that
stdout contains exactly two lines, `hello` and `sum = 4`.
On macOS, run `make -C tools/mblaze check-front-imports` afterward with the
same `STAGE1_SMOKE_DIR` and `STAGE1_OPT`. It inspects the existing binary with `xcrun dyld_info`
and checks libSystem bindings for the direct `mach_task_self_` read in
`__got` and the static pointers to `mach_task_self_` and `getpid` in `__const`.

```sh
make -j2 -C tools/mblaze OUT=/tmp/blaze-stage-out/gated stage1-blaze-bootstrap
make -j2 -C tools/mblaze OUT=/tmp/blaze-stage-out/gated stage1-front-smoke
make -j2 -C tools/mblaze OUT=/tmp/blaze-stage-out/gated gate-d
```

After Stage-1 is ready, `gate-d` and both body probes print the path to a
unique log under `STAGE1_SMOKE_DIR` (default `/tmp/blaze-stage-out`). Both
compiler streams appear live on the console and in the log. The first line
records the UTC start time and command. Phase starts and progress reports
include cumulative `elapsed_s` in whole seconds. Subtract consecutive times
to measure a phase or batch. The last line records total `elapsed_s` and
the compiler's `exit` status, including failures. Make fails on a compiler
or logging error. Run `make -j2 -C tools/mblaze test-stage1-log` to check
failure reporting without building a compiler.

Stage-1 reports `processed/queued` every 16,384 instances and at the end of
every walk, including small smoke tests. The denominator
includes completed work and grows as new callees appear. Equal counts mean
the walk finished. During `phase=emit`, Gate D reports `encoded/total`
every 16,384 compiled functions and at the final count. This total is fixed
and excludes synthetic TLS helpers. Watch for `phase=validate-records`,
`phase=link` and `phase=write` before `phase=done`.

`items` counts distinct definitions. The five largest `name[ItemKey]=count`
entries include pending specializations. Many instances can share one checked
body. For example, each closure type can specialize the same `Fn::call` item.
Gate D already emitted 1,031,998 functions in #3597, close to the former
1,048,576-instance cutoff. A `reachability limit` error reports two independent
limits. A new instance may have up to 128 ancestors of the same item on its
discovery path. Siblings only count toward the total of `u32::MAX` distinct
instances, which keeps queue indices and function IDs representable.
`inconsistent reachability index` means a queued instance failed the lookup
check against its interned arguments or structural key.

For a consteval `Missing` error, look for the `body` and `missing` lines.
They identify the evaluating body (when known) and the requested item by
hex key, with names and source anchors when available. `unindexed` means
the bootstrap item index has no entry for that key.

Stage-0 lists the bootstrap libraries in `$OUT.stage1/graph.mk.raw`.
The Makefile checks the row count from `--workspace crates/blaze-bootstrap --print-graph`.
Count each reachable manifest once, including the root library. The separate
`main.rs` entry point and two host shims add no graph rows. Make
refreshes the graph when Stage-0, a tracked manifest or the lockfile changes.
It uses `fd` to track files and directories in those crates’ `src/` trees.
Editing only the CLI or ECS reuses Stage-1. The two host shim objects
remain cached in `$OUT.stage1`. By default the probe runs
`/tmp/blaze-stage-out/stage1-blaze-bootstrap` and writes
`/tmp/blaze-stage-out/stage2-blaze` on success. Use `test-stage1-cli` below
to check the version banner under the real executable name.

Stage-1 lowers and emits functions with up to 12 workers by default (online CPU count,
or four if unavailable). C99 builds without `-DMBLAZE_PTHREADS -pthread`
or hardware atomics default to one worker.
Set `BLAZE_BOOTSTRAP_JOBS=1` for serial lowering and emission or
choose a larger count independently of Make's `-j` and shard `JOBS`.
Gate D reports `worker_commits` over all processed reachability rows,
including helpers. Divide `worker_slots` by `worker_batches` for the mean
dispatch width. Slots count every dispatch entry, including outstanding work
and results later discarded or retried serially. CPU use is measured separately.
`bump_used_mb` and `bump_held_mb` cover only the persistent compiler arena.

To compare the complete front-smoke executable at 1, 4, 8 and 12 workers, run
`make -j4 -C tools/mblaze STAGE1_OPT=2 test-stage1-determinism`. To cap this comparison
at four workers, add `STAGE1_DETERMINISM_JOBS='1 2 4'`. The list must start
with the serial reference `1` followed by at least one parallel worker count.

For Gate E runs with grants, use `make -C tools/mblaze -j2 gate-e-launcher`
with the same `STAGE1_SMOKE_DIR` and `STAGE1_OPT` as Gate D. Stage-1 builds `blaze-launcher`
beside `stage2-blaze`. This optional target leaves the Stage-2 CLI untouched.

Stage-1 checks reachable bodies as it lowers them to AIR/LIR. For
`Malformed(ArrayLength)`, inspect the reported declaration locations because
each portable type ID is local to its `body` or `world` table.

### Run Stage-1 checks on Apple silicon

With the pinned toolchain shelf installed and the linked compiler at
`/tmp/blaze-stage-out/stage1-blaze-bootstrap`, run each gate in order.

```sh
make -C tools/mblaze -j2 test-stage1-println
make -C tools/mblaze -j2 test-stage1-shim
make -C tools/mblaze -j2 test-stage1-cli
```

The hello check uses `$STAGE1_SMOKE_DIR/Cargo.toml` when present and otherwise
creates a temporary workspace for `hello_println`.

Gate B runs `test-stage1-hello` and `test-stage1-front` in parallel and
compares stdout byte for byte. Gate C checks that `blaze-fact-shim`
refuses to run outside its native runner with exit 127 and a diagnostic.
Gate D checks the `stage2/blaze --version` banner.

Override `STAGE1_BIN` to select another compiler and `STAGE1_SMOKE_DIR`
to change the output directory. Each check builds a fresh ARM64 Mach-O
in a private temporary directory and publishes the binary, stdout and
stderr only on success. A failure leaves previous verified outputs intact.

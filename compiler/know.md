# What we know about this repository

Before unfamiliar work, run `blaze know <path or words>`. It checks each matching claim
and hides stale ones. Use `blaze know --check` to find them. Paths in `about:` and `holds:` start at the repository root.

Record costly surprises that code alone cannot explain. Skip task histories.
Choose a symbol or config line that changes with the claim. Use `seen: <date>`
only for machine behaviour no file can verify.

    ## <the claim, as one sentence>
    about: <paths this matters for>
    holds: <file> has `<exact text>`
    <why, and what to do>

## A shared Zig cache lock can stall a Mac build
about: compiler
seen: 2026-12-23
If a sample of the idle Zig process shows `flock` on a shared cache file, retry in compiler with `export ZIG_GLOBAL_CACHE_DIR=$PWD/.zig-cache/local-global`. Leave the other builds and their locks alone.

## Zig 0.17.1 on this Mac must use the default backend
about: compiler
holds: compiler/build.zig
`-fno-llvm` leaks memory until the machine dies. `-fincremental` panics in the linker.
Zig is at `~/.local/zig`. Run `zig build` from `compiler/`.

## A "failed command" line from `zig build test` can be a pass
about: compiler
seen: 2026-12-21
Any stderr triggers it. Trust the exit code and "Build Summary".

## New internal crates may not use Rust's std
holds: Cargo.toml has `std = "bstd"`
Exempt crates are listed under `std-allow-rust`, which only shrinks.

## Our std is Rust's source with compiler/library.patch
about: library, std, compiler/library.patch, compiler/src/store/pins.zig
holds: compiler/src/store/pins.zig has `library_digest`
Copy `~/.blaze/library/<library_digest>/library` to edit. In compiler run `zig build release -- write-library DIR` or during a merge `zig build release -- merge-library`. Resolve named files with git add in the printed directory and repeat.
`zig build release -- library library.patch OUT` reports stale digests and checksums, and `zig build quick`
fails on a stale digest. See [the pin](/packages/site-web/guides/toolchain.md#moving-the-pin).

## Our std can hand a test its randomness, clock and environment
about: compiler/library.patch, compiler/src/rust/mono/footprint.zig
holds: compiler/library.patch has `src/sys/world.rs`
`std/src/sys/world.rs` in `compiler/library.patch`, installed around each test that `footprint` calls fixed.

## LIR passes that emit blocks out of order must patch forward operands
about: packages/lir/src/simplify
holds: packages/lir/src/simplify/dce.bl has `copy_remapped_with_fixups`
`val_map[old]` can still be empty. Use that function; never leave a zero operand.

## Replace a macOS binary by deleting it first
seen: 2026-11-30
Overwriting in place gets every running copy killed for a bad signature. `rm`, then `cp`.

## /tmp is a symlink on macOS
seen: 2026-11-30
Store paths open with `O_NOFOLLOW`. Pass `/private/tmp/...`.

## rustc_lexer is overwritten on every toolchain bump
about: packages/rustc_lexer
holds: Cargo.toml has `std-vendored-upstream`
Edits there are lost unless the bump script changes too.

## The homes checker requires a Cargo.toml even for Zig modules
about: compiler/tools/dev/homes.txt compiler
holds: compiler/tools/dev/homes.zig has `Cargo.toml`
For a compiler intrinsic list its consuming crate and put the Zig module path in the last column.

## Every done extension links to a named Zig test
about: compiler/src/rust/extensions.md
holds: compiler/src/rust/extensions.md tests
End each completed row with `| done | [exact test name](relative/file.zig) |`.
Run `blaze know --check` after renaming tests.

## A new type in the library database must be one that an image can hold
about: compiler/src/rust, compiler/src/project/library_image.zig
holds: compiler/src/project/library_image.zig has `pub const Root = struct {`
Library session = one mapped file (`~/.blaze/store/images-1`). Exclude `anyopaque`, functions
and untagged unions (see `store/heap_image.zig` header). Interior pointers need `pointed`.
Count new kinds of saved answers in `Table.bodies`, or no build writes them.

## Recorded answers of UI tests can be the old trait solver's
about: compiler/src/ladder/reject.zig, compiler/src/rust/types/solve
holds: compiler/src/ladder/reject.zig has `twice_as_deep`
Use the corpus build from `compiler/tools/bin/dev rustc`. Older nightlies differ. The new solver goes twice
as deep and often only warns past the limit. `-Znext-solver=no` reproduces E0275. Add files
the default solver accepts to `decided` in `reject.zig`.

## A Windows container needs a profile to start, and registryRead to open a socket or start a process
about: compiler/src/rust/host/windows_box.zig, windows
holds: compiler/src/rust/host/windows_box.zig has `capability("registryRead")`
Seen on windows-2025, 2026-12-23. Without a profile `CreateProcessW` says 2. Without the right WSAStartup says 10107 and a
start says 5. An AppContainer that is not less privileged reaches the manager of services, so do not turn that off.
A draft pull request with only the Windows rows answers such questions: tests in 7 minutes, the archive in 14.

## Zig 0.17.1 can miss a u128 overflow in its own x86-64 code
about: compiler
holds: compiler/src/rust/syntax/scale.zig has `(most - `
`@mulWithOverflow` and `std.math.mul` on u128 gave a wrong product without the overflow bit in an unoptimised
x86-64 build. AArch64 and LLVM are right. Compare with `(max - add) / factor` before the product.

## A new field of the names database that outlives a question is named in `keeps`
about: compiler/src/rust/names compiler/src/rust/items
holds: compiler/src/rust/items/mod.zig has `.nothing = &.{`
The build stops with "outlives a question: name it once in `keeps`". `.nothing` is for a field that no answer depends on.

## Native Blaze refuses user macros only in blaze-2027 because blaze-2026.11 tests still use broke! and plants!
about: compiler/src/rust/names, compiler/src/rust/edition.zig, macros
holds: compiler/src/rust/edition.zig has `.no_user_macros => ed == .blaze2027`

## Values that must be finished work in the native compiler
about: compiler, docs/plan/design/linear.md, drop, close, transaction
holds: compiler/src/rust/effect.zig has `drop_with`
`#[blaze::linear]`: the value cannot be dropped, each path hands it on. `#[blaze::drop_with]`: ending it needs something
handed in. Neither reports an error of a cleanup that runs by itself: only a call by hand can. The replacement for both is
[how a value ends](design/end-of-a-value.md). See [forms, tests and limits](src/rust/extensions.md).

## packages/ holds every package, and the older compiler is gone
about: packages, crates, catalog, library, apps, scripts, examples
holds: Cargo.toml has `"packages/harness/harness"`
seen: 2026-12-23
One folder each: libraries, apps (harness, shell, UI, CAD) and, with only a `package.bl`, tools pinned at a commit elsewhere.
`crates/`, `catalog/`, `examples/`, `library/`, `apps/` and `scripts/` are gone. A folder has no `blaze-` prefix, the crate in it still has.
`packages/bstd` only re-exports `packages/runtime` (`Io`, tasks, capabilities, simulation) and other packages, and goes away. See [the package plan](/packages/bstd/packages.md).

## A `zig build` with no CPU time for minutes can be waiting for another build's cache lock
about: compiler
seen: 2026-12-23
`zig build-exe --name configurer` stood still for 16 minutes with 0.1 s of CPU time, all threads in a lock.
Compare elapsed and CPU time with `ps -o etime,time`. On macOS, check `sample PID 1` for `flock` and
`lsof -p PID` for a shared cache manifest. When the lock persists, stop only your build and retry from
compiler/ with `ZIG_GLOBAL_CACHE_DIR=$PWD/.zig-cache/global` so workers do not compete for that manifest.

## A package program can run in a test world
about: compiler/library.patch, compiler/src/project/passed.zig, compiler/src/project/answers.zig, compiler/src/rust/mono/footprint.zig
holds: compiler/src/project/commands.zig has `tests run again when a package program`
The harness snapshots the build's `CARGO_BIN_EXE_*` paths. In std, `sys/world/child.rs` sends each start its own seed,
the parent's clock and private directory. A missing completion discards the pass. Question `p` checks the executable
bytes and permissions. The child's `.passed` records whether `main` can observe anything else. Check that file and
the harness's shared groups before assuming that every successful start can be skipped.

## Process start time is wrong for the last command of a zsh script
about: compiler, timing, zsh
seen: 2026-11-26
zsh execs it without forking, so it inherits the shell's birth time. A 1.2 ms check printed 4.3 s. Use a monotonic clock from `main`.

## Linear values must be handed over on every normal path
about: compiler, linear, drop
holds: compiler/src/rust/tests/linear.zig has `#[blaze::consumes]`
Add `Drop` only if abandoning the value on an error exit is valid. Never panic in `Drop`.

## The x86 archive tests check Linux and Windows relocation bytes on a Mac
about: compiler/src/codegen/object.zig, compiler/src/rust/mono/natives.zig, compiler/tools/release/main.zig
holds: compiler/src/rust/tests/programs.zig has `x86 archive COFF relocation bytes`
holds: compiler/src/rust/tests/programs.zig has `x86 archive ELF relocation bytes`
holds: compiler/test_runner.zig has `BLAZE_TEST_JOBS`
From compiler/ run `BLAZE_JOBS=4 BLAZE_TEST_JOBS=4 zig build test -j4 -Dfilter='x86 archive'`.
The build, test runner and compiler have separate worker limits. Rebuild the fixtures with the commands
in `src/rust/tests/archive_x86.c`. The tests read final executable addresses. Only a target host can run the binaries.

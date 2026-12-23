# What we know about this repository

Before unfamiliar work, run `blaze know <path or words>`. It checks each matching claim
and hides stale ones. `zig build test` fails until you correct or delete broken facts.

Record costly surprises that code alone cannot explain. Skip task histories.
Choose a symbol or config line that changes with the claim. Use `seen: <date>`
only for machine behaviour no file can verify.

    ## <the claim, as one sentence>
    about: <paths this matters for>
    holds: <file> has `<exact text>`
    <why, and what to do>

## Zig 0.17.1 on this Mac must use the default backend
about: compiler
holds: compiler/build.zig
`-fno-llvm` leaks memory until the machine dies. `-fincremental` panics in the linker.
Zig is at `~/.local/zig`. Run `zig build` from `compiler/`.

## A "failed command" line from `zig build test` can be a pass
about: compiler
seen: 2026-12-21
Any stderr triggers it. Trust the exit code and "Build Summary".

## All Rust backends compile from LIR through one interface
about: crates/blaze-emit, crates/blaze-tier
holds: crates/blaze-tier/src/seam.rs has `Reference`
Reference = oracle. Fast = baseline. Optimizer = AArch64 and x86-64 default.
Selector refusal returns an error. No silent fallback.

## The store core does no I/O, so simulation runs the real code
about: crates/blaze-cas
holds: crates/blaze-cas/src/plain/core.rs has `merge_holds_most`
It emits effects and accepts completions. Compaction keeps eight bytes per surviving record in memory.

## blaze-cli has a binary target and no library
about: crates/blaze-cli
holds: crates/blaze-cli/Cargo.toml has `[[bin]]`
holds: crates/blaze-cli/Cargo.toml lacks `[lib]`
Test it with `--bin blaze`, never `--lib`.

## Effects are five words computed bottom-up
about: crates/blaze-effects
holds: crates/blaze-effects/src/lib.rs has `check_declared`
panic, alloc, block, diverge, state. `state` comes from primitives such as a shared-to-mut cast, not from type names.

## Linear values must be handed over on every normal path
about: crates/blaze-flow, crates/blaze-ladder
holds: docs/plan/design/linear.md has `#[blaze::consumes]`
Add `Drop` only if abandoning the value on an error exit is valid. Never panic in `Drop`.

## The status line is drawn from pure data
about: crates/blaze-screen
holds: crates/blaze-screen/src/lib.rs has `no_std`
Drivers pass in the clock and write the bytes. Change this crate instead of printing from an engine stage.

## New internal crates may not use Rust's std
holds: Cargo.toml has `std = "bstd"`
Exempt crates are listed under `std-allow-rust`, which only shrinks.

## The native compiler's std is not library/ but Rust's source with compiler/library.patch
about: library, compiler/library.patch, compiler/src/store/pins.zig
holds: compiler/src/store/pins.zig has `library_digest`
An edit in `library/` changes only the older compiler. After a change to the patch: new `DIGEST` and `library_digest`,
then the SHA-256. `zig build release -- library library.patch OUT` prints each that is wrong, and `zig build quick`
fails on a stale digest. docs/release.md.

## Both of our stds can hand a test its randomness, clock and environment
about: library/std/src/sys/provider, compiler/library.patch, compiler/src/rust/mono/footprint.zig
holds: library/std/src/sys/provider/caps.rs has `pub trait HostHooks`
`library/` (older compiler): `HostHooks` per thread at every file, network, clock and random call. Native compiler:
`std/src/sys/world.rs` in `compiler/library.patch`, installed around each test that `footprint` calls fixed.
Look at the first before adding a seam to the second.

## Editing library/ means regenerating its digest
about: library
holds: library/DIGEST
holds: scripts/release/src/bin/library_archive.rs has `digest`
Run `blaze run -q -p scripts-release --bin library_archive -- '{"command":"digest"}'`.
A stale digest makes every fresh home fail at startup.

## Lean proofs are checked by lean_gate
about: lean, docs/plan/proofs.md
holds: scripts/src/bin/lean_gate.rs has `sorry`
`{"command":"sources"}` needs no Lean. `check` builds the proofs. `write` regenerates docs/plan/proofs.md.

## LIR passes that emit blocks out of order must patch forward operands
about: crates/blaze-lir/src/simplify
holds: crates/blaze-lir/src/simplify/dce.rs has `copy_remapped_with_fixups`
`val_map[old]` can still be empty. Use that function; never leave a zero operand.

## Export-only LIR is stored under its own key
about: crates/blaze-cli/src/build
holds: crates/blaze-cli/src/build/walk_cache.rs has `lir_stub_ptr_key`
So `run` and `test` never load a stub. A missing payload at link time is an error, not a re-lower.

## macOS binaries need chained fixups
about: crates/blaze-launcher
holds: .cargo/config.toml has `fixup_chains`
The older format rebases about 50,000 pointers before `main`.

## Replace a macOS binary by deleting it first
seen: 2026-11-30
Overwriting in place gets every running copy killed for a bad signature. `rm`, then `cp`.

## /tmp is a symlink on macOS
seen: 2026-11-30
Store paths open with `O_NOFOLLOW`. Pass `/private/tmp/...`.

## Instances are seldom the same across crates with their own lock files
about: compiler/src/rust/mono docs/plan/design/body-store.md
holds: docs/plan/design/body-store.md has `Would stored instances be found by other crates`
Across 53 related crates, sharing by crate key would save 7–10% of instructions. Different
features and versions prevent most hits. Target same-root rebuilds. Instances independent
of root items account for 85% of instructions.

## Fetching published records is off unless asked for
about: crates/blaze-remote
holds: crates/blaze-cli/src/store/take.rs has `FRESH_NS`
`--origin` with `--origin-key` turns it on. Signatures are checked once before workers start.

## HTTP/3 serves anonymous public reads only
about: crates/blaze-http/src/h3
holds: crates/blaze-remote/src/http3.rs has `Routed`
Signed requests stay on HTTP/1.1. A failed QUIC handshake is an error naming the host.

## rustc_lexer is overwritten on every toolchain bump
about: crates/rustc_lexer
holds: Cargo.toml has `std-vendored-upstream`
Edits there are lost unless the bump script changes too.

## tools/gate.txt is the only list of checks
about: scripts
holds: scripts/src/bin/gate.rs has `const LIST: &str = "tools/gate.txt"`
Unlisted checks fail the gate.

## Status regions leak into scrollback, not the visible screen
about: crates/blaze-screen
seen: 2026-11-30
Test in a detached tmux and read `tmux capture-pane -p -S -300`.

## Process start time is wrong for the last command of a zsh script
about: crates/blaze-cli/src/engine_check.rs
seen: 2026-11-26
zsh execs it without forking, so it inherits the shell's birth time. A 1.2 ms check printed 4.3 s. Use a monotonic clock from `main`.

## A fresh Maker per export wave is slower and wrong
about: crates/blaze-cli/src/engine_export.rs
seen: 2026-11-26
Tried and reverted: 18.4 s became 22.1 s and a cross-crate `#[track_caller]` closure became a stub. Keep one per worker.

## Removing Wasmtime does not speed up a warm check
about: crates/blaze-cli
seen: 2026-11-26
Tried: `--version` stayed at 3.2 ms. macOS process start alone is about 2 ms.

## The homes checker requires a Cargo.toml even for Zig modules
about: tools/homes.txt compiler
holds: scripts/src/bin/homes.rs has `root.join(dir).join("Cargo.toml").is_file()`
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
Use the corpus build from `tools/bin/dev rustc`. Older nightlies differ. The new solver goes twice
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
handed in. So closing a file or a transaction can return an error. Forms, tests and limits: compiler/src/rust/extensions.md.
docs/plan/design/linear.md describes the older compiler.

## crates/ holds three things: bstd, the older compiler, and apps
about: crates, library, apps, scripts
holds: apps/Cargo.toml has `../crates/`
holds: library/DIGEST
seen: 2026-12-23
Of 581 crates bstd reaches 81, the older compiler 106 more, and neither reaches 394 (harness, shell, UI, CAD, tools).
`apps/` is only a list of the last kind and has no code. `library/` is read by the older compiler alone.
The plan is to delete the older compiler with `library/` and `scripts/`, and to keep bstd.

## A `zig build` with no CPU time for minutes hangs and does not wait
about: compiler
seen: 2026-12-23
`zig build-exe --name configurer` stood still for 16 minutes with 0.1 s of CPU time, all threads in a lock.
Compare elapsed and CPU time with `ps -o etime,time`. Stop your own process and start it again.

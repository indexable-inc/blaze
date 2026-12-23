---
status: current
summary: "blaze's own pinned nightly: what it is, how it is fetched and checked, and how its pin moves."
---
# blaze's own toolchain

blaze builds every project with one Rust toolchain that it controls and ships, whatever the project pins:
`blaze-2026-10-27` today. It ignores `rust-toolchain`, `rust-toolchain.toml`, rustup's settings and
`RUSTUP_TOOLCHAIN`, and never runs or asks rustc. The project's own toolchain, and its CI, stay the final word on
whether the code builds.

A release holds two compilers ([release.md](release.md#what-an-archive-holds)). Both follow the pinned nightly, but each
has its own copy of the standard library:

| Compiler | Its standard library |
|---|---|
| native (`compiler/`) | Rust's own source with `compiler/library.patch`. `compiler/src/store/pins.zig` pins it, and the first command that needs it fetches it into `~/.blaze` |
| older (`crates/`) | [`library/`](#the-standard-library-library), read from the toolchain shelf |

The shelf, `library/` and the C toolchain below are the older compiler's.

## Why one toolchain, and why blaze's

blaze compiles your code and the standard library itself, and must behave as that nightly's rustc would: how types
are laid out, how functions are called, what a `TypeId` hashes, the names of symbols, libtest's
entry point, the proc-macro bridge and what rustc answers about targets. blaze knows those facts
for one toolchain. Following each project's pin would mean knowing and checking them for every release.

## What it is today

- **Name:** `blaze-<date>` (`blaze-2026-10-27`), after the date of the Rust nightly it is built
  from (`tools/pins/toolchain`, `nightly-2026-10-27`). `blaze toolchain` prints the pin
  (`Rust nightly-2026-10-27`) and takes no flags.
- **Bytes:** the upstream nightly's archives are named with their sha256 in `tools/pins/rust.txt`
  (written by `scripts/src/bin/toolchain_pins.rs`, read at compile time by `crates/blaze-pins`, the one
  Rust reader of `tools/pins/`; [tools/pins/README.md](../tools/pins/README.md)), with its version line,
  `1.101.0-nightly (16d1ffac1 2026-10-26)`.
- **Where:** the older compiler downloads none of these bytes. It reads the toolchain as records from the
  per-user shelf `~/.blaze/toolchain/` (`crates/blaze-cli-source/src/toolchain.rs`), cut from the
  tree by `scripts/release/src/bin/toolchain_cut.rs` ([the design](plan/design/toolchain.md)).
  `~` is the user's home as `blaze_core::home::user` finds it. rustup's directory is never read.
- **The standard library's source** is not the toolchain's `rust-src`, which blaze neither
  downloads nor reads: it is blaze's own `library/` ([below](#the-standard-library-library)).
  `RUST_SRC_PATH` is not read; the front end reads `library/` from the toolchain shelf
  (`crates/blaze-toolchain`). Where
  `rust-src` is still installed it is for something that is not blaze: rust-analyzer
  in an editor of this repository.
- **Who uses it:** a build script's `RUSTC` and `RUSTDOC` are answered by blaze itself
  (`crates/blaze-build-script`), from the recorded answers `tools/pins/answers/rustc.json`
  (`crates/blaze-pins`). The user's `cargo`, `rustc` and pins are untouched, and blaze reads none
  of them. No rustc is run to find any of it ([no-rustc.md](no-rustc.md), step B).
- **Bumps:** by hand, to a newer nightly ([Moving the pin](#moving-the-pin)).

## The C toolchain and pinned LLVM metadata

Blaze compiles native code with its own back end (`crates/blaze-emit`) and no longer links LLVM
([contributing.md](contributing.md#llvm)).
`tools/pins/llvm.json` and `tools/pins/clang.json` pin the reference LLVM/Clang version (23.1.4) used for
CPU-alias tables and C-import / native-linking tooling. What else blaze still takes from the
machine's C toolchain (the C driver the linker asks for crt files, the macOS SDK, MSVC's
libraries, build scripts' `CC`) and the plan to replace it with one hermetic C toolchain:
[c.md](plan/design/c.md).

## Moving the pin

The pin moves by hand. Update `tools/pins/toolchain` and `tools/pins/rust.txt`
(`scripts/src/bin/toolchain_pins.rs`), re-vendor upstream crates, update `library/` and `library/DIGEST`
(`scripts/release/src/bin/library_archive.rs`), and regenerate blaze's registry of rustc's lints
(`crates/blaze-lint-defs/src/rustc.rs`, `scripts/src/bin/lint_table.rs`).
The gate's `lint_table check` fails a tree whose registry was written from another commit than
`library/UPSTREAM`'s, or was edited.

## The standard library: library/

The source of the standard library blaze compiles is in the repository, at `library/`, so
that blaze can change it. It is the Rust project's at the commit of blaze's nightly, as that nightly's
`rust-src` has it: `library/` of rust-lang/rust with the `backtrace` submodule, apart
from blaze's changes, and the third-party crates of `library/Cargo.lock` (hashbrown, libc, compiler_builtins'
deps, addr2line, gimli, object, ...) vendored in `library/vendor` with the
`library/.cargo/config.toml` that reads them from there. They are vendored rather than fetched
from crates.io so that a cold build needs no network beyond blaze's store, and so that their
paths, which panics and `file!()` show, are the ones `rust-src` gives: blaze names a file of
it `/rustc/<commit>/library/...` as rustc does, wherever it is on disk.

Where blaze reads it (`crates/blaze-toolchain`): as source packs on the toolchain shelf, listed
by one manifest record whose digest, `crates/blaze-toolchain/PINNED`, is compiled into blaze
([the design](plan/design/toolchain.md)). `library/DIGEST`
(`scripts/release/src/bin/library_archive.rs` writes and checks it) names the release's `library-<digest>.tar.xz`.

- `library/UPSTREAM` says which: the commit, the nightly and the sha256 of its `rust-src`,
  read from the nightly's channel manifest.
- It is not a member of blaze's workspace: no fmt or test of blaze's reads it, and
  `.gitattributes` keeps upstream's bytes.
- The branch `upstream/library` holds upstream's standard library snapshots so `git diff
  upstream/library -- library/` shows blaze's changes to `library/`.

To change the standard library, edit it under `library/`, run
`blaze run -q -p scripts-release --bin library_archive -- '{"command": "digest"}'`, cut the shelf again
(`scripts/release/src/bin/toolchain_cut.rs`) and commit.
Nothing checks it against upstream file by file: the smoke corpus and real crates' own tests
are what hold blaze's behaviour to the nightly's.

## What it means for a project

- A project that pins another toolchain (a stable release, an older nightly, in a
  rust-toolchain file, `rustup override` or `RUSTUP_TOOLCHAIN`) builds with blaze's. The pin is
  not read: blaze runs nothing to learn what it names, and says nothing about the file.
- `edition` applies as cargo applies it. `rust-version` is read for resolving dependencies
  (cargo's `incompatible-rust-versions`), but blaze does not yet refuse a member whose
  `rust-version` is newer than blaze's Rust, as cargo does.
- Rust keeps building old code, so stable code builds; `#![feature(...)]` code builds too.
- Code blaze's toolchain cannot build (a nightly feature it removed, a library item newer than
  it) fails with blaze's error. A project that needs another Rust pins another blaze.
- Keep `cargo build`/`cargo test` with the project's toolchain in CI. blaze is for the edit
  loop; the project's toolchain decides.

## No rustc

blaze never runs rustc ([no-rustc.md](no-rustc.md)). The pinned nightly only defines what blaze must agree with: its
language, layouts, ABI, `TypeId`s and answers about targets.

---
status: plan
summary: "What still reads the Rust compiler crates after releases switch to one compiler, and what to move before deleting them."
date: 2026-12-23
phase: unstarted
---
# Retire the Rust compiler sources

## Today

A release needs one compiler. Building the repository still needs parts of `crates/`. Keep the libraries that programs use.
The references below group readers by the change they need. Line numbers refer to this checkout.
This is a source and manifest inventory. A clean build with the old sources absent is still due.

## Separate shared crates from the compiler

- `Cargo.toml:3–7,54,380,400,542` includes every crate except explicit exclusions, gives scripts
  workspace membership and resolves local paths. Remove compiler members, profile overrides and dependency entries together.
  Regenerate the lock and check the workspace. Check optional, example and test dependencies
  before classifying an apparently unused crate.
- `crates/blaze-std/Cargo.toml:34,71` builds bstd with `blaze-comptime` and `blaze-report`.
  Reflection re-exports the former at `crates/blaze-std/src/reflect.rs:246–248`.
  CLI diagnostics import the latter at `crates/blaze-std/src/cli/error.rs:18`.
  Preserve these interfaces or move their implementations into surviving libraries.
  The latter pulls in `blaze-lex` at `crates/blaze-report/Cargo.toml:27`. Keep the shared
  code, including the protocol feature enabled at `Cargo.toml:423`, or first move its consumers.
  `crates/blaze-std/tests/refusals.rs:15,122,148` imports CLI test support and runs
  `build --compile-all --manifest-path`. Move the support into the test and port both the
  failing examples and their passing twins to native builds.
- `compiler/sources.zig:213,221` embeds Rust files from `blaze-rows` in the native REPL.
  Keep these inputs for every source generation, including CI (`.github/workflows/ci.yml:77,106`).
- `.github/workflows/site.yaml:11–13,56,61` builds the site Wasm and generator. Keep the
  site crates and ECS. Replace the standalone pin at line 52 once native builds support the Wasm
  target and the generator runs with explicit output grants. Retain the generator's
  bstd dependency (`crates/blaze-site-gen/Cargo.toml:25`).
- `.github/workflows/lean.yaml:45` hashes crate proofs. `tools/lean/lakefile.toml:18,24`
  imports proofs from core and bstd. Keep those trees. Move the cache paths and
  `scripts/src/bin/lean_gate.rs:77` with them if they move.
- `tools/dev/pkgbench.zig:61,137–168` copies bstd, integer, LEB128, GPU and ownership sources.
  `tools/bfind/Cargo.toml:26–37`, `tools/harness/real_smoke/edition/Cargo.toml:13` and
  `tools/ci/ecosystem.json:50` use local libraries too. Preserve the paths or update the
  fixtures and benchmark inputs alongside the crates.

## Remove the script dependencies

`scripts/Cargo.toml:31–60` gives even unrelated binaries dependencies on the old front end,
code generator and toolchain. Separate the scripts that stay, including the docs indexer,
from those dependencies before dropping the packages. Paths below are under `scripts/src/bin/`.

- Retire the bootstrap graph and export checks (`gate.rs:53–54`, `bootstrap_fixpoint.rs:24,2133`),
  the old toolchain smoke cases (`smoke.rs:91,562`) and the old optimizer rule generator
  (`superopt.rs:73`). Transfer any unique acceptance cases to the native compiler first.
- Generate command facts from native help (`reality.rs:37`). Replace the ZIR reader
  (`smith/extract.rs:15`) with native parsing if the corpus still needs it. Update old
  source attribution in `corpus/scheduler.rs:539` and `corpus/ledger.rs:781`.
- Port the checks worth keeping from `dups.rs:48`, `lint_ratchet.rs:1121` and
  `lint_table.rs:47`, then remove their lint crates and stale baselines. Remove the CLI
  rules in `homes.rs:1080` and obsolete facts such as `.agents/know.md:39` at the repository root.
- Limit scans to surviving packages. Check `blaze_scripts.rs:250`, `allocs.rs:872`,
  `ambient.rs:892`, `domains.rs:499`, `layouts.rs:1004`, `thirdparty/walk.rs:8`,
  `untyped.rs:766` and `perfladder/measure.rs:114`. Preserve the Unicode generator's
  output crate (`unicode_tables.rs:47`). Drop the old library path from `changed.rs:503`
  and `docs.rs:93`.

## The checkout's standard library is gone

`library/` was the older compiler's copy. The native compiler finds its pinned copy in `~/.blaze/library` and CI unpacks one
(`.github/actions/library/action.yml`). What the older compiler still reads goes with it: `scripts/release/`,
`crates/blaze-cli-source/src/toolchain/`, `crates/blaze-bootstrap/src/graph.rs`, `crates/blaze-cli/src/build_id_graph.rs`, and the
tests of `blaze-zir`, `blaze-scope` and `blaze-ladder` that take `library/` as a corpus.

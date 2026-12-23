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

- `Cargo.toml` lists workspace members, exclusions and local paths. Remove compiler members, profile overrides and dependency entries together.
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
  imports proofs from core and bstd. Keep those trees. Update the cache paths if they move.
- `tools/dev/pkgbench.zig:61,137–168` copies bstd, integer, LEB128, GPU and ownership sources.
  `tools/bfind/Cargo.toml:26–37`, `tools/harness/real_smoke/edition/Cargo.toml:13` and
  `tools/ci/ecosystem.json:50` use local libraries too. Preserve the paths or update the
  fixtures and benchmark inputs alongside the crates.

## The checkout's standard library is gone

`library/` was the older compiler's copy. The native compiler finds its pinned copy in `~/.blaze/library` and CI unpacks one
(`.github/actions/library/action.yml`). What the older compiler still reads goes with it:
`crates/blaze-cli-source/src/toolchain/`, `crates/blaze-bootstrap/src/graph.rs`, `crates/blaze-cli/src/build_id_graph.rs`, and the
tests of `blaze-zir`, `blaze-scope` and `blaze-ladder` that take `library/` as a corpus.

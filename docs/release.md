---
status: current
summary: "Releases: what release.yaml builds and publishes, the R2 layout, the smoke corpus and installing a channel."
---
# Releases

`.github/workflows/release.yaml`, on a `v<version>` tag (`v[0-9]*`) or by hand, builds `blaze`
(blaze-cli) for macOS ARM64 and Linux ARM64 with the stage 0 `.github/blaze-cli-version` names,
publishes it to R2 and GitHub, and moves `canary` and `stable` to it (`stable` optional by hand).
There is no yanking and no promotion apart from a release.

## Versioning

Public `stable` drops use Minecraft-style `MAJOR.MINOR` milestones (`0.1` -> `0.2` -> `0.3`...,
with `0.X.Y` for bugfix patches between drops), while daily bleeding-edge builds on `canary` keep
dated `0.YYYYMMDD.N` tags (`promote_stable=false`) so engineering ships continuously without
burning public version numbers. `1.0` is cut once the core Rust drop-in contract is stabilized
with few bugs on real macOS/Linux Cargo workspaces (including native `build.rs` / `-sys` crates);
after `1.0`, releases continue on `1.x` (or year-based drops) and `2.0` is reserved for a genuine
full-stack paradigm shift. See [landing](../.agents/skills/landing/SKILL.md).

## Where the bytes are

Everything fetched from blaze's own releases comes from one place, the R2 bucket
`blaze-releases` at its custom domain `https://blaze-releases.ix.dev`, served from Cloudflare's
edge: a release's archive and sums, the channels' pointers, the standard library's source
archive, install.sh's download (CI's stage 0 too, `.github/actions/blaze`) and the pinned LLVM
(`pins/llvm.json`'s `release`, which `llvm.py fetch` reads). The v2 binary fetches none of it. GitHub's release CDN ran at 0.3 to 0.55 MB/s per download from a
developer's Mac on 2026-11-05, minutes for a 155 MB archive. GitHub is no fallback: a key R2
lacks is an error naming it (install.sh's `BLAZE_RELEASES` names another place laid out the same). Every
byte is still checked against its pinned hash before use (the release's `SHA256SUMS` and
`B3SUMS`, the library's digest, the pin's sha256), so the bucket and the edge are trusted for
availability, not for content.

| key | what | `Cache-Control` |
|---|---|---|
| `v<version>/<asset>` | each asset of a release: `blaze-v<version>-<triple>.tar.gz` and its `.sha256`, `SHA256SUMS`, `B3SUMS`, `library-<digest>.tar.xz` | a year, `immutable` |
| `channels/<channel>` | the version `stable` or `canary` names, and a newline | 60 s |
| `native/<name>` | a pinned native input's archive (`llvm.json`'s targets), its name ending in its sha256's first 16 hex digits | a year, `immutable` |

A version is one release for good, and a native archive's name carries its hash (a rebuild gets
a new name), so the immutable keys never change bytes and are cached at the edge and by clients.

`scripts-release/src/bin/r2_put.rs` owns the layout. The `release.yaml` workflow invokes
`$BLAZE_SCRIPTS/r2_put` through `.github/scripts/release-publish.sh` with `"run": true` to upload
release assets and channel pointers directly to R2. The uploader signs requests with pure-Rust AWS
SigV4 and streams uploads through `curl` using `R2_ENDPOINT`, `R2_ACCESS_KEY_ID`, and
`R2_SECRET_ACCESS_KEY`. A dry run without `"run": true` prints the planned `PUT` list.
To backfill an existing release, set those variables and run these commands.

    gh release download v0.2 -R indexable-inc/blaze -D out
    blaze run -q -p scripts-release --bin r2_put -- '{"kind": "release", "tag": "v0.2", "dir": "out", "run": true}'

R2 holds every release from v0.20261105.1 on (.1 and .4, the pin on 2026-11-05), v0.20261027.0
(stable on 2026-11-05) and LLVM 23.1.4 at e152d9fa2bc2. A pin to an older release fails until it
is put there the same way.

## The smoke corpus

`harness/smoke/` holds small programs that must build and run correctly with `blaze run` and
`blaze test`, each with the output it must print, and the projects (`smoke.json`); the release
smoke gate runs via `scripts/src/bin/smoke.rs` (`harness/versus/`).

- **std** (no dependencies):
  `HashMap` insert and iterate, `thread::spawn` + `join`, `thread_local!`, `Mutex`/`OnceLock`/
  atomic statics, `std::env` and `std::fs` basics, `const_heap` (`Vec`, `String`, `Box` and
  `BTreeMap` in constants), and `arbitrary_ints` (`u3` and `i7` of `#![blaze::arbitrary_ints]`:
  overflow panics in dev and wraps in release, compiled code agrees with const eval).
- **crates** (from crates.io, at the versions their Cargo.lock pins): tokio (multi-threaded
  runtime, a TCP echo on localhost), a serde_json round trip, proc-macro derives (thiserror,
  clap's derive), and three constants of real crates: SHA-256 of 1 MiB (`ce_sha256`, sha2), a
  Cargo manifest parsed with basic-toml (`ce_toml`) and 4 MiB inflated with miniz_oxide
  (`ce_inflate`).
  `const_heap` and the three `ce_` cases call ordinary functions in a `const`, which the pinned
  nightly refuses (E0015) and blaze does not yet (issue #1440). Each asserts that the constant
  equals what the program computes at run time, and prints the values. `expected.txt` has the
  same values computed independently (Python's `hashlib` and `tomllib`, and the same
  arithmetic).
- **projects** (real repositories at pinned commits): ripgrep and blaze itself (its `blaze` binary's
  `--version`, from `-p blaze-cli`).
- **apps** (large applications at pinned commits, with the system libraries each builds with
  in its entry): cargo 0.92.0 (which says `cargo 1.91.0`), zed v1.24.4 (a window it does not open: `--help`; its tests are
  those of the crates below gpui, since the whole suite with both builds is longer than a
  hosted runner's six hours), servo v0.7.0 (`--version`; the tests of crates without a window
  or a GPU), bun's Rust port (bun-v1.4.3, after building its C and C++ with
  the tools bun's own build lists on PATH), NVIDIA Dynamo v1.6.1 (the workspace, on macOS `dynamo-llm`
  without its Linux-only default feature; its Python bindings built and imported; the CPU-only
  vLLM mocker server's `--help`; its tests that need no GPU), Dmitriy Kovalenko's fff v0.11.0
  (the file finder formerly fff.nvim: its MCP server's `--version` and health check; the tests
  of fff-search and the crates below it), fframes v1.3.0 (a video rendering framework, with
  the prebuilt static FFmpeg and Skia its build scripts download: its hello-world example's
  timeline and one frame rendered to PNG on the CPU; the tests of the crates that need no GPU),
  flox v1.19.2 (in the environment of flox's own package build: the CLI's `--version`; the tests of flox-core and
  flox-config) and OpenAI's Codex CLI rust-v0.165.0 (its workspace `codex-rs`, the entry's
  `dir`; `codex --version`; the tests of codex-apply-patch, codex-protocol, codex-execpolicy
  and codex-features, which need no model, network or credentials). What a runner without a
  GPU cannot build or test is listed with why in the entry's `excluded`.

## 3-OS Zig Compiler & Open-Source Ecosystem Stable Gate

Every stable release (`0.x`, `0.x.y`, `1.0`, or `release/*`) **must** pass `.github/workflows/ecosystem-release-gate.yml` before tagging or publishing:

1. **3-OS Zig `0.17.1` compiler matrix (`zig-compiler-3os`):** `compiler/` builds cleanly with Zig `0.17.1` and passes CLI smoke + host-supported tests on **`macOS ARM64` (`macos-15`)**, **`Linux x86_64` (`ubuntu-latest`)**, and **`Windows x86_64` (`windows-latest`)**.
2. **Declarative open-source ecosystem gate (`ci/ecosystem.json` -> `ecosystem-stable-gate`):** every `tier = "stable-required"` project (`BurntSushi/ripgrep`, `indexable-inc/hello`, `crates/blaze-std/bl`) must build and pass every smoke check fail-closed. Projects marked `tier = "climbing"` (e.g. `sharkdp/hyperfine`, `sharkdp/fd`, `XAMPPRocky/tokei`) run non-blocking and report progress to `$GITHUB_STEP_SUMMARY`; external maintainers can add their public repo with a 5-line PR to `ci/ecosystem.json`.

Daily dated canary tags (`v0.YYYYMMDD.N`) remain non-blocking. Maintainers can dry-run the exact fail-closed gate before tagging via `workflow_dispatch` with `release_gate=true`.

## Hermetic CI

Every external GitHub Action under `.github/` (workflows and composite actions) is pinned to an immutable 40-character
commit SHA (zero floating major tags). The legacy C99 Stage-0 bootstrap (`tools/mblaze`) has been
removed in favor of the native Zig `0.17.1` `blaze` compiler under `compiler/`.

## Installing a channel

```sh
curl -fsSL https://ix.dev/blaze | sh                         # stable
curl -fsSL https://ix.dev/blaze | sh -s -- --channel canary  # the newest release
curl -fsSL https://ix.dev/blaze | sh -s -- --version 0.2
```

`BLAZE_CHANNEL=canary` is the same as `--channel canary`; `--version` wins over a channel.

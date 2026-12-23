---
status: current
summary: "Releases: the three workflows, what an archive holds, the R2 layout, the smoke corpus and installing a channel."
---
# Releases

Three workflows, each with one job to do:

| workflow | does |
|---|---|
| `archive.yml` | builds an archive for each system, uses it as a new user does, and publishes nothing. Pull requests that touch a release run it too. |
| `release.yaml` | by hand, on `main`: runs `archive.yml`, signs the archives, publishes them to R2 and GitHub, then runs `install.yml`. It moves no channel. |
| `channel.yml` | by hand: runs `install.yml` for a published version, then points `stable` or `canary` at it. |

    gh workflow run release.yaml -f version=0.20261222.0
    gh workflow run channel.yml -f channel=canary -f version=0.20261222.0

A version is `0.YYYYMMDD.N`. A version once published never changes; a bad one gets a successor.

## What an archive holds

`blaze` is the native compiler (`compiler/`). `blaze-old` beside it is the older Rust compiler, from the
release `0.20261202.0`, the last one that it could build of itself. The native one starts it for each
command in the table of `compiler/src/cli/older.zig`, and for options that it does not know itself.
`release rows` fails when the native one passes what a row of the table is there for, so a row goes as
soon as it can. `blaze --old COMMAND` and `blaze --new COMMAND` choose by hand.

The native compiler alone is not complete. Without the older one, as on Linux on x86-64, there is no `ci`, `inspect`,
`why`, `explain`, `clean`, `gc`, `completions`, `man`, `prof`, `query`, `codemod`, `rpc`, `peer` or `warm-toolchain`,
and programs run confined to their package. On Linux neither compiler runs native build scripts yet, so ripgrep
and other projects with one cannot be checked in full or run. There `blaze test` is the native one's too, and gives
tests no network and no temporary directory; `blaze --old test` does on ARM64, where users may make namespaces.

| system | archive holds |
|---|---|
| macOS on ARM64, Linux on ARM64 | both compilers |
| Linux on x86-64 | the native compiler only: the older one was never published for it |
| Windows | no archive |

`compiler/tools/release` writes the archives and tests them. Nothing in it calls another program for
that, and the same input gives the same bytes on every machine. It pins the older compiler's archives
by SHA-256.

The archive does not hold two things that the native compiler needs: the source of the standard library
(9 MB) and, on macOS, Zig, whose C compiler build scripts use (54 MB). `compiler/src/store/pins.zig` pins
both by SHA-256, and the first command that needs one fetches it into `~/.blaze`. The library is Rust's
own with `compiler/library.patch`. After a change to the patch, run this and pin the checksum it prints:

    cd compiler && zig build release -- library library.patch /tmp/native

## Where the bytes are

Everything comes from one place, the R2 bucket `blaze-releases` at `https://blaze-releases.ix.dev`.
GitHub has a copy of each release, for people; no program reads it. Every byte is checked against a
pinned checksum or the release's `SHA256SUMS`.

| key | what | `Cache-Control` |
|---|---|---|
| `v<version>/<asset>` | `blaze-v<version>-<triple>.tar.gz` and `SHA256SUMS` | a year, `immutable` |
| `channels/<channel>` | the version that `stable` or `canary` names, and a newline | 60 s |
| `native/<name>` | an input that blaze fetches; its name ends in the first 16 digits of its SHA-256 | a year, `immutable` |
| `install.sh` | `site/install.sh` with stable's checksums in it; `channel.yml` writes it | 60 s |

## The smoke corpus

`harness/smoke/` holds small programs that must build and run correctly with `blaze run` and
`blaze test`, each with the output it must print, and the projects (`smoke.json`). They run by hand with `scripts/src/bin/smoke.rs` (`harness/versus/`).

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

## Before a stable release

`channel.yml` refuses to move a channel to a version that fails `install.yml`. Before `stable`, `ci.yml`
must pass on the commit, and `ecosystem.yml` for the version: it builds every `stable-required` project in
`ci/ecosystem.json`.

## Hermetic CI

Every external GitHub Action under `.github/` (workflows and composite actions) is pinned to an immutable 40-character
commit SHA (zero floating major tags). The compiler under
`compiler/` builds with Zig `0.17.1`; there is no C bootstrap.

## Installing a channel

```sh
curl -fsSL https://blaze-releases.ix.dev/install.sh | sh                         # stable
curl -fsSL https://blaze-releases.ix.dev/install.sh | sh -s -- --channel canary
curl -fsSL https://blaze-releases.ix.dev/install.sh | sh -s -- --version 0.20261222.0
```

`BLAZE_CHANNEL=canary` is the same as `--channel canary`; `--version` wins over a channel.

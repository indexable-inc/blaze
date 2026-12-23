---
status: current
summary: "Releases: the two workflows, what an archive holds, the R2 layout and the smoke corpus."
---
# Releases

The installer follows the newest release that installs everywhere. The Homebrew tap follows
the reviewed formula. Two workflows publish and test the release archives.

| workflow | does |
|---|---|
| `archive.yml` | builds an archive for each system, uses it as a new user does, and publishes nothing. It also runs on `main` when what a release ships changed. |
| `release.yaml` | by hand, on `main`: runs `archive.yml`, signs the archives, publishes them to R2 and GitHub, runs `install.yml` for them, and then makes the version the latest. |

    gh workflow run release.yaml -f version=0.20261222.0

A version is `0.YYYYMMDD.N`. A version once published never changes; a bad one gets a successor.

## Updating the Homebrew tap

After `latest` succeeds, download the run's `homebrew` artifact. Review its
`blaze.rb` as a change to [Formula/blaze.rb](../Formula/blaze.rb) and land it by PR.
The install workflow tests the proposed tap on Apple silicon. The tap updates when the
PR merges. Never stamp the tap from a failed or prerelease build.

To reproduce the change from the promoted manifest, run this from the checkout root.

```sh
(
  set -eu
  base=https://blaze-releases.ix.dev
  version=$(curl -fsS "$base/channels/stable")
  sums=$(mktemp)
  trap 'rm -f "$sums"' EXIT
  curl -fsS "$base/v$version/SHA256SUMS" > "$sums"
  (cd compiler && zig build release -- formula "$version" "$sums" ../Formula/blaze.rb)
  git diff -- Formula/blaze.rb
)
```

## What an archive holds

`blaze` is the native compiler (`compiler/`). `blaze-old` beside it is the older Rust compiler, from the
release `0.20261202.0`, the last one that it could build of itself. The native one starts it for each
command in the table of `compiler/src/cli/older.zig`, and for options that it does not know itself.
`release rows` fails when the native one passes what a row of the table is there for, so a row goes as
soon as it can. `blaze --old COMMAND` and `blaze --new COMMAND` choose by hand.

The native compiler alone is not complete. Without the older one, as on Linux and Windows on x86-64, there is no `ci`, `inspect`,
`why`, `explain`, `clean`, `gc`, `completions`, `man`, `prof`, `query`, `codemod`, `rpc`, `peer` or `warm-toolchain`.
`blaze run` and `blaze test` are the native one's everywhere. Tests get
no network; `blaze --old test` gives it on ARM64, where users may make namespaces.

| system | archive holds |
|---|---|
| macOS on ARM64, Linux on ARM64 | both compilers |
| Linux on x86-64 | the native compiler only: the older one was never published for it |
| Windows on x86-64 | the native compiler only |

`compiler/tools/release` writes the archives and tests them. Nothing in it calls another program for
that, and the same input gives the same bytes on every machine. It pins the older compiler's archives
by SHA-256.

The archive does not hold two things that the native compiler needs: the source of the standard library
(9 MB) and, on macOS, Zig, whose C compiler build scripts use (54 MB). `compiler/src/store/pins.zig` pins
both by SHA-256, and the first command that needs one fetches it into `~/.blaze`. The library is Rust's
own with `compiler/library.patch`. After a change to the patch, run this twice. It prints the
digest for `DIGEST` in the patch and for `library_digest`, then the checksum to pin. `zig build quick` fails while
the digest is that of another patch:

    cd compiler && zig build release -- library library.patch /tmp/native

## Where the bytes are

Everything comes from one place, the R2 bucket `blaze-releases` at `https://blaze-releases.ix.dev`.
GitHub has a copy of each release, for people; no program reads it. Every byte is checked against a
pinned checksum or the release's `SHA256SUMS`.

| key | what | `Cache-Control` |
|---|---|---|
| `v<version>/<asset>` | `blaze-v<version>-<triple>.tar.gz` and `SHA256SUMS` | a year, `immutable` |
| `channels/stable` | the version of the latest release, and a newline; the name is from when there were channels | 60 s |
| `channels/canary` | the same, for an installer from then | 60 s |
| `native/<name>` | an input that blaze fetches; its name ends in the first 16 digits of its SHA-256 | a year, `immutable` |
| `install.sh` | `site/install.sh` with the latest release's checksums in it | 60 s |
| `install.ps1` | `site/install.ps1` | 60 s |

## The smoke corpus

`tools/harness/smoke/` holds small programs that must build and run correctly with `blaze run` and
`blaze test`, each with the output it must print, and the projects (`smoke.json`). They run by hand with `scripts/src/bin/smoke.rs` (`tools/harness/versus/`).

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

## Before a release

`ci.yml` must pass on the commit. `main` tests only the newest commit of a queue, so take one that has a run,
or start one with `gh workflow run ci.yml --ref main`. A version that fails `install.yml` is published but never becomes the
latest: fix the cause and publish the next one. `ecosystem.yml` builds the projects in `tools/ci/ecosystem.json`
with the latest release every day.

## Hermetic CI

Every external GitHub Action under `.github/` (workflows and composite actions) is pinned to an immutable 40-character
commit SHA (zero floating major tags). The compiler under
`compiler/` builds with Zig `0.17.1`; there is no C bootstrap.

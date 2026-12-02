<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="docs/brand/fire/header-dark.webp">
    <img alt="blaze" src="docs/brand/fire/header-light.webp" width="344" height="184">
  </picture>
</p>

<h3 align="center">Rebuild Rust in milliseconds.</h3>

<p align="center">Type <code>blaze</code> wherever you'd type <code>cargo</code>.<br>Blazingly fast Rust, literally.</p>

<p align="center">
  <a href="https://github.com/indexable-inc/blaze/releases/latest">
    <img alt="Latest Release" src="https://img.shields.io/github/v/release/indexable-inc/blaze?style=for-the-badge&label=latest%20release&color=22c55e">
  </a>
  <a href="https://github.com/indexable-inc/blaze/actions/workflows/blaze.yaml">
    <img alt="CI Status" src="https://img.shields.io/github/actions/workflow/status/indexable-inc/blaze/blaze.yaml?branch=main&style=for-the-badge&label=CI">
  </a>
  <a href="docs/install.md#what-you-need">
    <img alt="Platforms: macOS arm64 · Linux arm64" src="https://img.shields.io/badge/platforms-macOS%20arm64%20%C2%B7%20Linux%20arm64-111827?style=for-the-badge">
  </a>
  <a href="https://discord.gg/KWnzdyJpZ3">
    <img alt="Join the Blaze Discord" src="https://img.shields.io/badge/Discord-Join%20Community-5865F2?style=for-the-badge&logo=discord&logoColor=white">
  </a>
  <a href="https://x.com/andrewgazelka">
    <img alt="Follow @andrewgazelka on X" src="https://img.shields.io/badge/X-@andrewgazelka-000000?style=for-the-badge&logo=x&logoColor=white">
  </a>
</p>

<p align="center">
  <a href="#install">Install</a> ·
  <a href="#try-it">Try it</a> ·
  <a href="#architecture-and-arm64-neon">Architecture &amp; ARM64 NEON</a> ·
  <a href="#learn-more">Docs</a> ·
  <a href="#community-and-contact">Community</a>
</p>

> [!TIP]
> **Stay on the latest release:** blaze ships fast — if you hit a bug on an older build, update first!
> Check your version with `blaze --version` and upgrade cleanly anytime with:
> ```sh
> curl -fsSL https://ix.dev/blaze | sh                         # latest stable release
> curl -fsSL https://ix.dev/blaze | sh -s -- --channel canary  # daily bleeding-edge build
> ```
> Questions, bugs, or ideas? Join the **[Blaze Discord](https://discord.gg/KWnzdyJpZ3)**, tag **[@andrewgazelka](https://x.com/andrewgazelka)** on X, or email **[andrew@ix.dev](mailto:andrew@ix.dev)**.

## Install

```sh
curl -fsSL https://ix.dev/blaze | sh
```

For **macOS on Apple Silicon** (`aarch64-apple-darwin`) and **Linux ARM64** (`aarch64-unknown-linux-gnu`),
with or without Rust installed: blaze ships its own bundled Rust toolchain shelf under `~/.blaze/toolchain/`
(`blaze-2026-10-27`), never reads `rustup`, and runs zero `cargo` or `rustc` processes
([toolchain.md](docs/toolchain.md), [install.md](docs/install.md)).

That installs **stable**. **Canary** is the newest build, cut directly from `main`
([release.md](docs/release.md)):

```sh
curl -fsSL https://ix.dev/blaze | sh -s -- --channel canary
```

Re-run either command to upgrade in place, and run `blaze --version` to verify the exact build you are running.

## Try it

In any Rust project:

```sh
blaze check     # typecheck & lint without emitting code
blaze build     # JIT-on-call executable (--release for standalone PGO-optimized)
blaze run       # compile and run directly from records
blaze test      # run tests directly from records
```

The first build loads your workspace and compiles every crate itself, with no `cargo` and no `rustc`.
Edit a function and run again: blaze recomputes only the items whose inputs changed. Additional commands
include `blaze ci`, `blaze why`, `blaze inspect`, `blaze explain`, `blaze gc`, `blaze clean`, and
`blaze --version` ([usage.md](docs/usage.md)).

## Architecture and ARM64 NEON

blaze replaces the whole edit-compile-run pipeline with one stateless, content-addressed engine — no
`cargo`, no `rustc`, and no background daemon. Every query, typecheck, lint, and compiled function is an
item-grain record written once to `blaze-cas` and read in place (`pread` / read-only `mmap`), with the
OS page cache as the only cache ([plan.md](docs/plan.md)).

### ARM64 NEON SIMD across the stack

blaze is built from the ground up for Apple Silicon and Linux ARM64, using **ARM64 NEON** SIMD from the
first byte of source text to emitted machine code:

- **Streaming L1 NEON lex and parse (`crates/parser`, `crates/blaze-lex`, `crates/syntax`):**
  64-byte-at-a-time NEON `tbl`/`tbx` byte classification bitmaps (`classify.rs`), branchless keyword
  hashing, and direct flat Structure-of-Arrays (SoA) CST construction (`FlatTreeSink`).
- **1-pass deterministic automaton linting (`crates/blaze-lint`):**
  compile-time dense deterministic trie automaton (`matcher.rs`) matching token sequences in a single pass
  over lexed tokens, plus PGO-guided AoS→SoA NEON layout hints (`pgo.rs`) and `blaze check --fix`.
- **Native `Soa<T>` auto-vectorized NEON codegen (`crates/blaze-lir`, `crates/blaze-typeck`):**
  unified alias analysis proving disjoint `Soa<T>`/`UnmanagedSoa<T>` columns and consuming bounds-check
  elision (`Op::Assume`) to drive 128-bit SIMD loop auto-vectorization — adaptive 4×/2× unrolling, quad
  independent 128-bit accumulators saturating Apple Silicon's NEON pipes, contiguous `ldp q, q` / `stp q, q`
  pairs, and strict-IEEE ordered FP vectorization.
- **Native SOTA AArch64 backend (`crates/blaze-emit/src/sota/`):**
  pure-SSA typed SoA AArch64 Machine IR (`MFunc`) with native `V128` NEON ALU, Apple Silicon macro-op
  fusion (`add/sub+cbz -> subs/adds+b.eq/ne`), a 28-GPR leaf register pool, and whole-program ephemeral
  Zero-ABI (`InternalFast`) + PGO (`blaze export`) targeting `aarch64-apple-darwin` and
  `aarch64-unknown-linux-gnu` ([sota-a64-architecture.md](docs/plan/design/sota-a64-architecture.md)).

### Verified AArch64 hardware-floor numbers

21-pass interleaved 1 P-core medians on **Apple M5 Max** running `blaze-zstd` (`corpus.rs`, `4,847,844 B`,
100% byte-identical output to `rustc`, 0 legacy `isel` fallbacks;
[sota-a64-architecture.md](docs/plan/design/sota-a64-architecture.md#verified-results-apple-m5-max-1-p-core-mbscore)):

| Workload (`blaze-zstd`, 1 P-core) | `blaze` (`Sota` AArch64) | `rustc` | Ratio |
| --- | ---: | ---: | ---: |
| Compress `Fast (-1)` | `792.60 MB/s/core` | `787.40 MB/s/core` | `1.0066×` |
| Decompress | `3,121.80–3,164.50 MB/s/core` | `3,157.50 MB/s/core` | `0.989×–1.002×` |
| Compress `Default (-3)` | `564.60 MB/s/core` | `588.70 MB/s/core` | `0.959×–0.964×` |

## Good to know

- **Platforms:** macOS on Apple Silicon (`aarch64-apple-darwin`) and Linux ARM64
  (`aarch64-unknown-linux-gnu`) are first-class targets. Intel Macs and Windows are not supported
  ([install.md](docs/install.md#what-you-need)).
- **blaze is its own toolchain:** It builds every project with its bundled pinned nightly
  (`blaze-2026-10-27`), whatever `rust-toolchain.toml` pins; both stable and `#![feature(...)]` code
  build. Keep `cargo` or your CI as the final word while blaze matures ([toolchain.md](docs/toolchain.md)).
- **No silent fallbacks:** Proc macros and pure-Rust build scripts run sandboxed; when blaze cannot build
  something yet, it fails with a clear diagnostic instead of silently invoking `cargo` or `rustc`.

## Community and contact

- **Discord:** Join the **[Blaze Discord](https://discord.gg/KWnzdyJpZ3)** to discuss builds, compiler
  internals, bugs, and upcoming features with the team and community.
- **X / Twitter:** Tag **[@andrewgazelka](https://x.com/andrewgazelka)** on X for quick updates,
  feedback, or questions.
- **GitHub Issues:** Hit a bug or a behavior difference from `cargo`? Update to the latest release first
  (`curl -fsSL https://ix.dev/blaze | sh`), then open an
  [issue](https://github.com/indexable-inc/blaze/issues) with your `blaze --version` output and repro.
- **Email Andrew directly:** Reach out at **[andrew@ix.dev](mailto:andrew@ix.dev)** for anything urgent or
  important, or if your team wants early access to fast Rust CI built on blaze.

## Learn more

- [Install](docs/install.md): system requirements, release channels, and sandbox setup
- [Using blaze](docs/usage.md): day-to-day commands and current scope
- [Toolchain](docs/toolchain.md): blaze's bundled pinned nightly and `library/`
- [Releases](docs/release.md): release channels, R2 distribution, and the smoke corpus
- [Architecture plan](docs/plan.md): the end-to-end design of blaze
- [SOTA AArch64 & NEON architecture](docs/plan/design/sota-a64-architecture.md): pure-SSA backend, Zero-ABI, and M5 Max results
- [Full docs index](docs/README.md): every current document and design spec
- [What's new](https://ix.dev/blaze/updates): changelog and release notes (or Watch → Custom → Releases on GitHub)
- [Contributing](docs/contributing.md) · [Security](.github/SECURITY.md)

## Credits

blaze stands on the shoulders of giants. Thank you to the people who built:

- [rust-analyzer](https://github.com/rust-lang/rust-analyzer), whose parser and syntax tree blaze reads Rust with
- [object](https://github.com/gimli-rs/object), for reading and writing executables
- [Rust](https://github.com/rust-lang/rust) and its compiler crates
- [rustd](https://github.com/DioxusLabs/rustd) (DioxusLabs), whose code blaze includes
- [Makepad](https://github.com/makepad/makepad), whose live-coding work inspired much of blaze, and
  its JIT [relax](https://github.com/makepad/makepad/tree/work/libs/relax), behind `makepad run`

None of these projects endorses blaze.

blaze was called ra-jit until 2026-10-24; Made at [ix](https://ix.dev)
for den's native app. MIT or Apache-2.0.

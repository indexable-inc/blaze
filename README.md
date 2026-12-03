<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="docs/brand/fire/header-dark.webp">
    <img alt="blaze" src="docs/brand/fire/header-light.webp" width="344" height="184">
  </picture>
</p>

<h3 align="center">Rebuild Rust in milliseconds.</h3>

<p align="center">Type <code>blaze</code> wherever you'd type <code>cargo</code>.<br>Blazingly fast Rust, literally.</p>

<p align="center">
  <a href="https://github.com/indexable-inc/blaze/releases/latest"><img alt="Latest Release" src="https://img.shields.io/github/v/release/indexable-inc/blaze?style=flat&label=release&labelColor=0d1117&color=f97316"></a>&nbsp;
  <a href="https://discord.gg/KWnzdyJpZ3"><img alt="Discord" src="https://img.shields.io/badge/discord-join-1f2430?style=flat&logo=discord&logoColor=white&labelColor=0d1117"></a>&nbsp;
  <a href="https://x.com/andrewgazelka"><img alt="X @andrewgazelka" src="https://img.shields.io/badge/@andrewgazelka-1f2430?style=flat&logo=x&logoColor=white&labelColor=0d1117"></a>&nbsp;
  <a href="docs/install.md#what-you-need"><img alt="Platforms: macOS arm64 · Linux arm64" src="https://img.shields.io/badge/arm64-macOS%20%C2%B7%20Linux-1f2430?style=flat&labelColor=0d1117"></a>
</p>

<p align="center">
  <a href="#install">Install</a> &nbsp;·&nbsp;
  <a href="#try-it">Try it</a> &nbsp;·&nbsp;
  <a href="#how-it-works">How it works</a> &nbsp;·&nbsp;
  <a href="#learn-more">Docs</a> &nbsp;·&nbsp;
  <a href="https://discord.gg/KWnzdyJpZ3">Discord</a>
</p>

## Install

```sh
curl -fsSL https://ix.dev/blaze | sh
```

For macOS on Apple silicon and Linux, with or without Rust installed: blaze builds with its own
Rust, whatever rustup or the project pins, and the installer downloads it once (about 125 to
160 MB; none when rustup already has that same nightly; [toolchain.md](docs/toolchain.md)).
Rather use crates.io or Nix? [Other ways to install](docs/install.md).

That installs **stable**. **Canary** is the newest release, out as soon as it is built
([release.md](docs/release.md)):

```sh
curl -fsSL https://ix.dev/blaze | sh -s -- --channel canary
```

## Try it

In any Rust project:

```text
blaze run     # like cargo run
blaze test    # like cargo test
blaze build   # like cargo build
```

The first build loads your project and compiles every crate of it, with no cargo build and no
rustc. Then change a function and build again: blaze builds only what
the edit changed. blaze answers `build`, `check`, `run`, `test` and `clean`; other cargo
commands are not blaze's yet.

## How it works

blaze keeps what it compiled as records written once and read in place, with no cargo or rustc
under it and no daemon. After an edit it compiles only the functions you changed and links the
program again with its own linker. Across the stack — from streaming lex/parse and single-pass
linting to its native Optimizer (`opt`) AArch64 backend — blaze targets Apple Silicon and Linux ARM64 with
**ARM64 NEON** SIMD ([plan.md](docs/plan.md),
[opt-a64-architecture.md](docs/plan/design/opt-a64-architecture.md)).

## Good to know

- **macOS on Apple silicon and Linux.** Windows has no installer, and v2 has not been run there
  ([v1 on Windows](docs/platforms.md#windows-x86-64-msvc)).
- **blaze is its own toolchain.** It builds every project with its own Rust, `blaze-2026-10-27`
  (today the nightly of that date), whatever the project pins; stable code and
  `#![feature(...)]` code build. Your toolchain and CI stay the final word
  ([why](docs/toolchain.md)).
- **It's young.** Keep `cargo check` or your CI as the final word. If something differs from
  cargo, re-run the installer to update, include `blaze --version`, and
  [tell us](https://github.com/indexable-inc/blaze/issues).

All the details: [what works and what doesn't yet](docs/usage.md#what-works-and-what-doesnt-yet).

## Learn more

- [Install](docs/install.md): requirements, crates.io, Nix
- [Using blaze](docs/usage.md): day to day, making plain `cargo build` use blaze
- [How it works](docs/plan.md): the plan of blaze v2, and a map of its crates
- [AArch64 & NEON backend](docs/plan/design/opt-a64-architecture.md): Optimizer (`opt`) native codegen and Apple Silicon results
- [CI runner](docs/plan.md) and [roadmap](docs/plan.md): where blaze is going
- [Contributing](docs/contributing.md)

## Updates

[What's new](https://ix.dev/blaze/updates) has every change worth knowing, each as a short lesson on the course,
with the ones new since your last visit marked. For release news: Watch → Custom → Releases on GitHub.

## Community & using blaze at work

Join the **[Blaze Discord](https://discord.gg/KWnzdyJpZ3)**, tag **[@andrewgazelka](https://x.com/andrewgazelka)**
on X, or email **[andrew@ix.dev](mailto:andrew@ix.dev)** (include `blaze --version` when reporting a bug).

We're also working with a few teams on fast Rust CI, built on blaze. If your team
waits on Rust builds, tell us what slows you down at [andrew@ix.dev](mailto:andrew@ix.dev) — teams
we work with get early access and a direct say in what we build next.

## Contributing

How to build blaze from a checkout, run its tests and send a change:
[docs/contributing.md](docs/contributing.md). To report a security problem:
[.github/SECURITY.md](.github/SECURITY.md).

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

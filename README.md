<div align="center">

<p>
  <a href="https://ix.dev/blaze/">
    <picture>
      <source media="(prefers-color-scheme: dark)" srcset="packages/site-web/brand/fire/header-dark.webp">
      <img alt="blaze" src="packages/site-web/brand/fire/header-light.webp" width="344">
    </picture>
  </a>
</p>

<h3>A Rust compiler and build system for AI agents.</h3>

<p>Blaze checks, tests, builds and runs Rust projects without <code>rustc</code>, Cargo or LLVM. After an edit it checks again only what the edit can affect.</p>

<p><b>Where it is going:</b> the fewest tokens from a model in, the best machine code out, for any program. That is <a href="packages/site-web/philosophy/philosophy.md#the-goal">the goal</a>, not a claim about today. The scorecard below says what works.</p>

<p>
  <a href="https://www.ycombinator.com">
    <picture>
      <source media="(prefers-color-scheme: dark)" srcset="packages/site-web/assets/btn-yc-dark.svg">
      <img alt="Backed by Y Combinator" src="packages/site-web/assets/btn-yc-light.svg" width="214">
    </picture>
  </a>
</p>

<p>
  <a href="https://ix.dev/blaze/">Site</a> ·
  <a href="packages/site-web/paper/blaze.pdf">Paper</a> ·
  <a href="https://discord.gg/KWnzdyJpZ3">Discord</a> ·
  <a href="https://x.com/andrewgazelka">@andrewgazelka</a>
</p>

</div>

## <img src="packages/site-web/brand/fire/install.svg" width="24" height="24" alt=""> Install

```sh
curl -fsSL https://blaze-releases.ix.dev/install.sh | sh
```

This installs the latest release, for macOS on Apple silicon and for Linux on ARM64 and x86-64. The next release also has a first [build for Windows](packages/site-web/guides/install.md#windows). [Install with Homebrew](packages/site-web/guides/install.md#homebrew) or read [more about installing](packages/site-web/guides/install.md).

## <img src="packages/site-web/brand/fire/edit.svg" width="24" height="24" alt=""> The edit loop

Run these commands in a project with an existing `Cargo.toml`. Blaze includes its own compiler and build system, so you don’t need `rustc`, Cargo or LLVM.

```sh
blaze check
blaze test
blaze run
```

Blaze caches work for each Rust item, such as a function or a type. After an edit, it checks again only what the change can affect. `blaze test` skips a passing test until its code or inputs change. It remembers what the test read, including missing files, and gives each self-contained test its own clock, random seed, environment and empty temporary directory. Threads that such a test starts run in the same order each time.

`blaze build -o app` writes a native executable that runs without Blaze.

These pages describe `main`. Release `0.20261222.2` runs every test each time and has no `blaze pkgs`, `repl`, `eval` or `sig`. They need a later release.

**What to expect.** On macOS and on Linux it checks, runs, builds and tests small programs, and [ripgrep](https://github.com/BurntSushi/ripgrep) with all of its own tests. `blaze run github:BurntSushi/ripgrep -- PATTERN` runs a program straight from GitHub. [What works today](packages/site-web/guides/install.md#what-works-today) lists the limits.

Use `blaze pkgs` to browse [Blazepkgs](packages/site-web/guides/blazepkgs.md), the community catalog of pinned Rust tools. Try `blaze run ripgrep -- --version`.

## <img src="packages/site-web/brand/fire/target.svg" width="24" height="24" alt=""> Scorecard

What we want from Blaze. A tick means that a check or a test in this repository shows it.

**Tests**

- [x] A passing test that depends only on its code and fixed inputs runs again only when one of them changes
- [x] Changes to file contents, directory entries and missing files rerun the tests that read them
- [x] Tests can write in their private temporary directory. Writes elsewhere make the test run every time
- [x] A test can start its package’s program and reuse a pass while the executable and the files it read are unchanged
- [x] Tests that use file times, inode numbers, the network, native thread APIs or programs outside the package run every time. `blaze test --why` explains why
- [x] Tests that leave a thread running aren’t saved. If a thread spins without yielding or must block while holding a process-wide I/O lock, Blaze retries the test with the system scheduler and runs it every time
- [x] `blaze test --rerun` runs everything, and a failure there clears the earlier pass
- [ ] A lazily set value doesn’t make a test run again only because a test that runs every time shares it
- [x] Self-contained tests get repeatable random numbers, a private environment and a clock that advances through sleep without waiting
- [ ] Tests get simulated network access so they can be skipped too
- [ ] `blaze test` changes a function on purpose and lists the tests that don’t notice

**The edit loop**

- [x] After an edit, only what it can affect is checked again
- [x] After random edits, the result is the same as that of a build from nothing
- [ ] Rebuild times of the current compiler against Cargo, on the six projects below

**Existing Rust**

- [x] ripgrep builds, runs and passes its own tests
- [ ] The 5,000 most used crates compile
- [ ] Every program that rustc’s own tests say must be refused is refused
- [ ] Build scripts that need cmake, perl or other tools work

**Platforms**

- [x] macOS on Apple silicon, Linux on ARM64 and x86-64
- [ ] Windows on x86-64

## <img src="packages/site-web/brand/fire/speed.svg" width="24" height="24" alt=""> Rebuild times

<p>
  <a href="https://ix.dev/blaze/#proof">
    <picture>
      <source media="(prefers-color-scheme: dark)" srcset="packages/site-web/assets/blaze-scoreboard-dark.svg">
      <img alt="Blaze rebuilt six projects 19× to 83× faster than Cargo after a one-function edit" src="packages/site-web/assets/blaze-scoreboard-light.svg" width="100%">
    </picture>
  </a>
</p>

In October 2026, we compared Blaze v1 and Cargo on a 16-core Linux ARM64 machine. Each time is the median of five warm rebuilds after a one-function edit. Both tools used the same linker.

<details>
<summary>Rebuild times by project</summary>

| Project | Cargo | Blaze | Speedup |
| :--- | ---: | ---: | ---: |
| helix | 6.84 s | 82 ms | 83× |
| just | 1.51 s | 43 ms | 35× |
| bevy | 22.81 s | 884 ms | 26× |
| nushell | 7.20 s | 323 ms | 22× |
| bun | 10.63 s | 486 ms | 22× |
| ripgrep | 1.18 s | 62 ms | 19× |

</details>

## Guides

[Usage](packages/site-web/guides/usage.md) · [REPL](packages/site-web/guides/repl.md) · [Docker](packages/site-web/guides/docker.md) · [Toolchain](packages/site-web/guides/toolchain.md) · [Cache cleanup](packages/site-web/guides/gc.md) · [Releases](packages/site-web/guides/release.md)

## Language editions

Rust editions and `blaze-2026.11` keep Rust’s ownership rules. The experimental `blaze-2027` edition lets you see at a call which values can change and which ones you give away.

```rust
add(mut cart, move item);
let n = total(cart);
```

`add` can change the cart and takes ownership of the item. `total` only reads the cart. You can still use the cart after both calls.

See [Ownership in Blaze 2027](packages/site-web/guides/ownership.md) for the Rust equivalents and [the design philosophy](packages/site-web/philosophy/philosophy.md) for why Blaze makes these choices.

## <img src="packages/site-web/brand/fire/target.svg" width="24" height="24" alt=""> Platform support

| Platform | Status | Target |
| :--- | :--- | :--- |
| macOS (Apple Silicon) | Released | `aarch64-apple-darwin` |
| Linux ARM64 | Released | `aarch64-unknown-linux-gnu` |
| Linux x86-64 | Released | `x86_64-unknown-linux-gnu` |
| Windows x86-64 | [From the next release](packages/site-web/guides/install.md#windows), without build scripts and procedural macros | `x86_64-pc-windows-msvc` |

<details>
<summary>How Blaze compares with Flint and Forge</summary>

| | **Blaze** | [**Flint**](https://github.com/Ataraxy-Labs/flint) | [**Forge**](https://github.com/0xtlt/forge) |
| :--- | :--- | :--- | :--- |
| **Architecture** | Standalone compiler & build system (no `rustc`, `cargo`, or LLVM) | `rustc` codegen backend (`-Zcodegen-backend`) + Cargo `RUSTC_WRAPPER` | `rustc` codegen backend (`-Zcodegen-backend`) + Cargo `RUSTC_WRAPPER` |
| **Frontend** | Clean-slate Rust frontend (parse, typeck, borrowck, lints) | `rustc` (pinned nightly) | `rustc` (stable & pinned nightly) |
| **Codegen & Optimizer** | Custom LLVM-free SSA optimizer & native codegen (`aarch64`, `x86-64`) | Custom LLVM-free SSA IR, optimizer & LTO (`aarch64`, `x86-64`); per-crate LLVM fallback | Custom LLVM-free SSA IR, optimizer & LTO (`aarch64`, `x86-64`, `wasm32`); per-crate LLVM fallback |
| **Execution & Linking** | Writes signed Mach-O and ELF executables itself, with no external linker | Mach-O / ELF `.o` objects linked via `rustc`'s linker | Mach-O / ELF / COFF / Wasm `.o` objects linked via `rustc`'s linker |
| **Caching & Granularity** | Content-addressed **per-item** store shared across checkouts; repeats only affected checks | Content-addressed **per-crate** store (APFS clones on macOS) + whole-build replay on clean git trees | Content-addressed **per-crate** store (CoW clones on APFS / reflink / ReFS) across checkouts |
| **Targets & Scope** | macOS arm64, Linux arm64 and x86-64 (glibc); optional `runtime` & Rust extensions | macOS & Linux (`aarch64`, `x86-64`, glibc & musl) | macOS, Linux (glibc & musl), Apple mobile, Android, `wasm32`, experimental Windows x64; built-in Cargo workflow tools |

</details>

---

<p align="center">
  Built by <a href="https://ix.dev">Indexable</a>
</p>

<div align="center">

<p>
  <a href="https://ix.dev/blaze/">
    <picture>
      <source media="(prefers-color-scheme: dark)" srcset="docs/brand/fire/header-dark.webp">
      <img alt="blaze" src="docs/brand/fire/header-light.webp" width="344">
    </picture>
  </a>
</p>

<h3>The Rust compiler built for AI agents.</h3>

<p>
  Blaze rebuilds edits in milliseconds, so an agent can check every change it makes.<br>
  Start with your Rust project’s existing <code>Cargo.toml</code>.
</p>

<p>
  <img src="site/static/brand/yc.svg" alt="" width="20" height="20" align="absmiddle">
  <a href="https://www.ycombinator.com">Backed by Y Combinator</a>
</p>

<p>
  <a href="https://ix.dev/blaze/">Site</a> ·
  <a href="docs/paper/blaze.pdf" title="Blaze paper (PDF)">Paper</a> ·
  <a href="https://ix.dev/blaze/charter">Charter</a> ·
  <a href="https://discord.gg/KWnzdyJpZ3">Discord</a> ·
  <a href="https://x.com/andrewgazelka">@andrewgazelka</a>
</p>

</div>

## <img src="docs/brand/fire/install.svg" width="24" height="24" alt=""> Install

On macOS (Apple silicon) or Linux (glibc 2.34+), run the command below and follow any `PATH` instructions it prints. See the [installation guide](https://ix.dev/blaze/install) for prerequisites and other options.

```sh
curl -fsSL https://ix.dev/blaze | sh
```

<details>
<summary>Canary builds and Windows (experimental)</summary>

**Canary on macOS and Linux**

```sh
curl -fsSL https://ix.dev/blaze | sh -s -- --channel canary
```

**Windows (PowerShell)**

```powershell
irm https://ix.dev/blaze/install.ps1 | iex
```

</details>

## <img src="docs/brand/fire/edit.svg" width="24" height="24" alt=""> The edit loop

Use `cd` to enter the directory containing your Rust project’s `Cargo.toml`. Check for type errors and lint warnings, then run the tests.

```sh
blaze check
blaze test
```

Edit one function and run `blaze test` again. Blaze reuses cached results and reruns tests affected by the change.

If the project has a binary, start it with `blaze run`. For multiple binaries, choose one with `blaze run --bin NAME`.

<details>
<summary>Build an executable or run a query across crates</summary>

`blaze build` produces an executable that compiles functions as the program calls them. Add `--emit=precompiled` to compile functions up front. Use `blaze repl` for an interactive Rust session.

```sh
blaze build --emit=precompiled
blaze repl
```

In the Blaze checkout, the first query saves the crates that depend on `blaze-flow`, excluding procedural macros. The second reuses that selection in the same session, builds it in release mode and runs tests matching `dst`.

```sh
blaze eval --session dev 'let core = crates.rdeps("blaze-flow").where(|c| !c.is_proc_macro)'
blaze eval --session dev 'core.build(.{ emit: Precompiled, profile: Release }).test(.{ filter: "dst" })'
```

</details>

## <img src="docs/brand/fire/speed.svg" width="24" height="24" alt=""> Rebuild times

<p>
  <a href="https://ix.dev/blaze/#proof">
    <picture>
      <source media="(prefers-color-scheme: dark)" srcset="docs/assets/blaze-scoreboard-dark.svg">
      <img alt="Median warm rebuild speedups over Cargo ranged from 19× to 83× across six projects" src="docs/assets/blaze-scoreboard-light.svg" width="100%">
    </picture>
  </a>
</p>

We added an unused local variable to one function in each of six projects. The chart shows median warm rebuild times for Blaze v1 and Cargo on Linux ARM64 with 16 cores and the same linker. The [October 2026 benchmark record](https://github.com/indexable-inc/blaze/blob/fed1eb428d8848429721ba69e6be6044a98afc0b/docs/benchmarks.md#L36-L57) covers five edits per project, except for Bun, measured separately with three.

<details>
<summary>Workloads, median times and the slowest Helix rebuild</summary>

| Project | Cargo | Blaze | Speedup |
| :--- | ---: | ---: | ---: |
| Helix 25.07.1 | 6.84 s | 82 ms | 83× |
| just 1.43.0 | 1.51 s | 43 ms | 35× |
| Bevy 0.20.0 (Breakout example) | 22.81 s | 884 ms | 26× |
| Nushell 0.108.0 | 7.20 s | 323 ms | 22× |
| Bun 1.4.3 (Rust executable) | 10.63 s | 486 ms | 22× |
| ripgrep 15.1.0 | 1.18 s | 62 ms | 19× |

The [benchmark harness](https://github.com/indexable-inc/blaze/blob/fed1eb428d8848429721ba69e6be6044a98afc0b/harness/bench.py#L73-L78) inserted `let _bench_edit = 1u32;` without changing program behavior. Bun’s C and C++ dependencies were [built once before timing](https://github.com/indexable-inc/blaze/blob/fed1eb428d8848429721ba69e6be6044a98afc0b/docs/research/bun.md#L28-L44).

In Helix, the edit was in [`main` in `helix-term/src/main.rs`](https://github.com/indexable-inc/blaze/blob/fed1eb428d8848429721ba69e6be6044a98afc0b/harness/bench.py#L197-L205). Blaze’s first rebuild needed a full link and took **57.535 s**. The next four took 82, 82, 82 and 81 ms. Cargo took 6.798 to 6.845 s. [All five samples](https://github.com/indexable-inc/blaze/blob/fed1eb428d8848429721ba69e6be6044a98afc0b/docs/benchmarks/linux-aarch64.json#L7491-L7546).

</details>

## <img src="docs/brand/fire/target.svg" width="24" height="24" alt=""> Platform support

Some releases include only ARM64 builds. Check that your target appears in the selected release’s `SHA256SUMS` ([latest release checksums](https://github.com/indexable-inc/blaze/releases/latest/download/SHA256SUMS)).

| Platform | Status | Target |
| :--- | :--- | :--- |
| macOS (Apple Silicon) | Tier 1 · Supported | `aarch64-apple-darwin` |
| Linux ARM64 | Tier 1 · Supported | `aarch64-unknown-linux-gnu` |
| Linux x86-64 | Supported | `x86_64-unknown-linux-gnu` |
| Windows x86-64 | Experimental | `x86_64-pc-windows-msvc` |

<details>
<summary>How Blaze compares with Flint and Forge</summary>

| | **Blaze** | [**Flint**](https://github.com/Ataraxy-Labs/flint) | [**Forge**](https://github.com/0xtlt/forge) |
| :--- | :--- | :--- | :--- |
| **Architecture** | Standalone compiler & build system (no `rustc`, `cargo`, or LLVM) | `rustc` codegen backend (`-Zcodegen-backend`) + Cargo `RUSTC_WRAPPER` | `rustc` codegen backend (`-Zcodegen-backend`) + Cargo `RUSTC_WRAPPER` |
| **Frontend** | Clean-slate Rust frontend (parse, typeck, borrowck, lints) | `rustc` (pinned nightly) | `rustc` (stable & pinned nightly) |
| **Codegen & Optimizer** | Custom LLVM-free LIR optimizer & native codegen (`aarch64`, `x86-64`) | Custom LLVM-free SSA IR, optimizer & LTO (`aarch64`, `x86-64`); per-crate LLVM fallback | Custom LLVM-free SSA IR, optimizer & LTO (`aarch64`, `x86-64`, `wasm32`); per-crate LLVM fallback |
| **Execution & Linking** | Lazy JIT + PGO by default (no link step); optional AOT Mach-O / ELF / PE export | Mach-O / ELF `.o` objects linked via `rustc`'s linker | Mach-O / ELF / COFF / Wasm `.o` objects linked via `rustc`'s linker |
| **Caching & Granularity** | Content-addressed **per-item** store shared across checkouts; reruns only affected checks & tests | Content-addressed **per-crate** store (APFS clones on macOS) + whole-build replay on clean git trees | Content-addressed **per-crate** store (CoW clones on APFS / reflink / ReFS) across checkouts |
| **Targets & Scope** | macOS arm64, Linux arm64/x86-64, experimental Windows x64; optional `bstd` & Rust extensions | macOS & Linux (`aarch64`, `x86-64`, glibc & musl) | macOS, Linux (glibc & musl), Apple mobile, Android, `wasm32`, experimental Windows x64; built-in Cargo workflow tools |

</details>

---

<p align="center">
  Built by <a href="https://ix.dev">Indexable</a>
</p>

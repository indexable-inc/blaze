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
      <img alt="Blaze rebuilt six projects 19× to 83× faster than Cargo after a one-function edit" src="docs/assets/blaze-scoreboard-light.svg" width="100%">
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

<div align="center">

<p>
  <a href="https://ix.dev/blaze/">
    <picture>
      <source media="(prefers-color-scheme: dark)" srcset="docs/brand/fire/header-dark.webp">
      <img alt="blaze" src="docs/brand/fire/header-light.webp" width="344" height="184">
    </picture>
  </a>
</p>

<h3>The Rust compiler built for AI agents.</h3>

<p>
  <code>blaze</code> rebuilds your edits in milliseconds, so an agent can check every change it makes.<br>
  It is a drop-in: your existing Rust projects work unchanged.
</p>

<p>
  <a href="https://ix.dev/blaze/"><picture><source media="(prefers-color-scheme: dark)" srcset="docs/assets/btn-site-dark.svg"><img alt="ix.dev/blaze" src="docs/assets/btn-site-light.svg" height="40"></picture></a>&nbsp;&nbsp;<a href="https://discord.gg/KWnzdyJpZ3"><picture><source media="(prefers-color-scheme: dark)" srcset="docs/assets/btn-discord-dark.svg"><img alt="Join Discord" src="docs/assets/btn-discord-light.svg" height="40"></picture></a>
</p>

<p>
  <a href="docs/paper/blaze.pdf"><picture><source media="(prefers-color-scheme: dark)" srcset="docs/assets/btn-paper-dark.svg"><img alt="Paper (PDF)" src="docs/assets/btn-paper-light.svg" height="32"></picture></a>&nbsp;<a href="https://x.com/andrewgazelka"><picture><source media="(prefers-color-scheme: dark)" srcset="docs/assets/btn-x-dark.svg"><img alt="@andrewgazelka" src="docs/assets/btn-x-light.svg" height="32"></picture></a>
</p>

</div>

---

## Install

```sh
curl -fsSL https://ix.dev/blaze | sh
```

```sh
blaze check                                # typecheck & lint only edited items
blaze test                                 # rerun only tests affected by your edit
blaze run                                  # execute immediately with lazy JIT + PGO
blaze build --emit=precompiled             # jit | precompiled | bundle | standalone
blaze repl                                 # interactive typed relational & JIT Rust REPL
blaze eval --session dev 'crates.rdeps("blaze-flow").where(|c| !c.is_proc_macro).build(.{ emit: Precompiled, profile: Release }).test(.{ filter: "dst" })'
```

<details>
<summary>Canary channel &amp; Windows (Experimental)</summary>

<br>

```sh
curl -fsSL https://ix.dev/blaze | sh -s -- --channel canary
```

```powershell
irm https://raw.githubusercontent.com/indexable-inc/blaze/main/site/install.ps1 | iex
```

</details>

---

<p>
  <a href="https://ix.dev/blaze/#instant">
    <picture>
      <source media="(prefers-color-scheme: dark)" srcset="docs/assets/blaze-scoreboard-dark.svg">
      <img alt="19x to 83x faster rebuilds than cargo" src="docs/assets/blaze-scoreboard-light.svg" width="100%">
    </picture>
  </a>
</p>

---

## Platform Support

| Platform | Target | Status |
| :--- | :--- | :--- |
| **macOS (Apple Silicon)** | `aarch64-apple-darwin` | <picture><source media="(prefers-color-scheme: dark)" srcset="docs/assets/status-tier1-dark.svg"><img alt="Tier 1 · Supported" src="docs/assets/status-tier1-light.svg" height="22"></picture> |
| **Linux ARM64** | `aarch64-unknown-linux-gnu` | <picture><source media="(prefers-color-scheme: dark)" srcset="docs/assets/status-tier1-dark.svg"><img alt="Tier 1 · Supported" src="docs/assets/status-tier1-light.svg" height="22"></picture> |
| **Linux x86-64** | `x86_64-unknown-linux-gnu` | <picture><source media="(prefers-color-scheme: dark)" srcset="docs/assets/status-supported-dark.svg"><img alt="Supported" src="docs/assets/status-supported-light.svg" height="22"></picture> |
| **Windows x86-64** | `x86_64-pc-windows-msvc` | <picture><source media="(prefers-color-scheme: dark)" srcset="docs/assets/status-experimental-dark.svg"><img alt="Experimental" src="docs/assets/status-experimental-light.svg" height="22"></picture> |

---

## Related Projects

Other LLVM-free Rust compiler projects take different architectural approaches.

| | **Blaze** | [**Flint**](https://github.com/Ataraxy-Labs/flint) | [**Forge**](https://github.com/0xtlt/forge) |
| :--- | :--- | :--- | :--- |
| **Architecture** | Standalone compiler & build system (no `rustc`, `cargo`, or LLVM) | `rustc` codegen backend (`-Zcodegen-backend`) + Cargo `RUSTC_WRAPPER` | `rustc` codegen backend (`-Zcodegen-backend`) + Cargo `RUSTC_WRAPPER` |
| **Frontend** | Clean-slate Rust frontend (parse, typeck, borrowck, lints) | `rustc` (pinned nightly) | `rustc` (stable & pinned nightly) |
| **Codegen & Optimizer** | Custom LLVM-free LIR optimizer & native codegen (`aarch64`, `x86-64`) | Custom LLVM-free SSA IR, optimizer & LTO (`aarch64`, `x86-64`); per-crate LLVM fallback | Custom LLVM-free SSA IR, optimizer & LTO (`aarch64`, `x86-64`, `wasm32`); per-crate LLVM fallback |
| **Execution & Linking** | Lazy JIT + PGO by default (no link step); optional AOT Mach-O / ELF / PE export | Mach-O / ELF `.o` objects linked via `rustc`'s linker | Mach-O / ELF / COFF / Wasm `.o` objects linked via `rustc`'s linker |
| **Caching & Granularity** | Content-addressed **per-item** store shared across checkouts; reruns only affected checks & tests | Content-addressed **per-crate** store (APFS clones on macOS) + whole-build replay on clean git trees | Content-addressed **per-crate** store (CoW clones on APFS / reflink / ReFS) across checkouts |
| **Targets & Scope** | macOS arm64, Linux arm64/x86-64, experimental Windows x64; optional `bstd` & Rust extensions | macOS & Linux (`aarch64`, `x86-64`, glibc & musl) | macOS, Linux (glibc & musl), Apple mobile, Android, `wasm32`, experimental Windows x64; built-in Cargo workflow tools |

---

<div align="center">
  <a href="https://ix.dev"><picture><source media="(prefers-color-scheme: dark)" srcset="docs/assets/btn-indexable-dark.svg"><img alt="By Indexable" src="docs/assets/btn-indexable-light.svg" height="32"></picture></a>&nbsp;<a href="https://www.ycombinator.com"><picture><source media="(prefers-color-scheme: dark)" srcset="docs/assets/btn-yc-dark.svg"><img alt="Backed by Y Combinator" src="docs/assets/btn-yc-light.svg" height="32"></picture></a>
</div>

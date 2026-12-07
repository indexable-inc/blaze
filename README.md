<div align="center">

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/brand/fire/header-dark.webp">
  <img alt="blaze" src="docs/brand/fire/header-light.webp" width="344" height="184">
</picture>

<h1>The Rust compiler built for AI agents.</h1>

<p>
  <strong>blaze</strong> rebuilds your edits in milliseconds, so you and your agents can check every change.<br>
  A drop-in for existing Cargo workspaces — zero <code>rustc</code>, zero <code>cargo</code>, already self-hosting.
</p>

<p>
  <a href="https://ix.dev/blaze/"><strong>ix.dev/blaze ↗</strong></a> &nbsp;·&nbsp;
  <a href="docs/paper/blaze.pdf">Architecture Paper (PDF)</a> &nbsp;·&nbsp;
  <a href="https://ix.dev/blaze/charter">Charter</a> &nbsp;·&nbsp;
  <a href="https://discord.gg/KWnzdyJpZ3">Discord</a> &nbsp;·&nbsp;
  <a href="https://x.com/andrewgazelka">@andrewgazelka</a>
</p>

<p>
  <a href="https://github.com/indexable-inc/blaze/actions/workflows/blaze.yaml"><img alt="CI" src="https://github.com/indexable-inc/blaze/actions/workflows/blaze.yaml/badge.svg"></a>
  <a href="https://github.com/indexable-inc/blaze/actions/workflows/x86_64-linux.yaml"><img alt="x86-64 Linux" src="https://github.com/indexable-inc/blaze/actions/workflows/x86_64-linux.yaml/badge.svg"></a>
  <a href="https://github.com/indexable-inc/blaze/actions/workflows/windows-experimental.yaml"><img alt="Windows Experimental" src="https://github.com/indexable-inc/blaze/actions/workflows/windows-experimental.yaml/badge.svg"></a>
  <a href="https://github.com/indexable-inc/blaze/actions/workflows/lean.yaml"><img alt="Lean Proofs" src="https://github.com/indexable-inc/blaze/actions/workflows/lean.yaml/badge.svg"></a>
</p>

<p>
  <a href="https://github.com/indexable-inc/blaze/releases/latest"><img alt="Latest Release" src="https://img.shields.io/github/v/release/indexable-inc/blaze?style=flat&label=release&labelColor=0d1117&color=f97316"></a>
  <a href="https://ix.dev/blaze/"><img alt="Website: ix.dev/blaze" src="https://img.shields.io/badge/site-ix.dev%2Fblaze-f97316?style=flat&labelColor=0d1117"></a>
  <a href="LICENSE-APACHE"><img alt="License: Apache-2.0" src="https://img.shields.io/badge/license-Apache--2.0-1f2430?style=flat&labelColor=0d1117"></a>
  <a href="https://discord.gg/KWnzdyJpZ3"><img alt="Discord" src="https://img.shields.io/badge/discord-join-5865F2?style=flat&logo=discord&logoColor=white&labelColor=0d1117"></a>
</p>

</div>

---

## Install

```sh
curl -fsSL https://ix.dev/blaze | sh
```

Then type `blaze` wherever you'd type `cargo`:

```sh
blaze check   # typecheck & lint only edited items
blaze test    # rerun only tests affected by your edit
blaze run     # execute immediately with lazy JIT + PGO
blaze build   # build cached native code (--release to optimize)
```

<sub>
  <strong>Canary channel:</strong> <code>curl -fsSL https://ix.dev/blaze | sh -s -- --channel canary</code>
  &nbsp;·&nbsp;
  <strong>Windows (Experimental):</strong> <code>irm https://raw.githubusercontent.com/indexable-inc/blaze/main/site/install.ps1 | iex</code> (<a href="site/install.ps1"><code>site/install.ps1</code></a>)
</sub>

> [!TIP]
> Explore live interactive rebuild replays, the full manual, and the governance charter at **[ix.dev/blaze](https://ix.dev/blaze/)**, or read the complete **[Blaze Technical Architecture Paper (`docs/paper/blaze.pdf`)](docs/paper/blaze.pdf)**.

---

## 19× to 83× Faster Rebuilds Than Cargo

The same one-function edit across six real open-source Rust codebases:

| Project | Domain | Cargo | Blaze | Speedup | Relative Gain |
| :--- | :--- | ---: | ---: | ---: | :--- |
| **`helix`** | Code editor | 6.84 s | **82 ms** | **83×** | `████████████████████` |
| **`just`** | Task runner | 1.51 s | **43 ms** | **35×** | `████████▍` |
| **`bevy`** | 3D game engine | 22.8 s | **884 ms** | **26×** | `██████▎` |
| **`nushell`** | Shell | 7.20 s | **323 ms** | **22×** | `█████▎` |
| **`bun`** | JS runtime | 10.6 s | **486 ms** | **22×** | `█████▎` |
| **`ripgrep`** | Text search | 1.18 s | **62 ms** | **19×** | `████▌` |

<sub>Measured on pinned commits · Linux ARM64, 16 cores, both warm, same linker, median of 5 edits (<code>blaze</code> v1, Oct 2026). Replay each build at measured durations on <a href="https://ix.dev/blaze/#instant">ix.dev/blaze</a>.</sub>

---

## Why Rust + Blaze

Rust runs at native speed and rejects whole classes of bugs before code ever executes. Blaze removes the compile-time wait so humans and autonomous agents get scripting-language iteration speed without giving up bare-metal safety.

| Stack | Edit Loop | Runtime | Bugs |
| :--- | :--- | :--- | :--- |
| **Python / TypeScript** | Fast | Slow | Found in production |
| **Go** | Fast | Native (with GC) | Nil & data races at runtime |
| **C / C++** | Slow | Native | Memory bugs |
| **Rust + Cargo** | 10–30 s | Native | Caught at compile time |
| **Rust + Blaze** | **Milliseconds** | **Native** | **Caught at compile time** |

---

## Architecture

Blaze owns every layer from source text to machine code around one rule: **every artifact is a pure, content-addressed record keyed by normalized item tokens and read in place from the OS page cache.**

```mermaid
flowchart LR
  Edit["Edited Function<br/>(or Parallel Agent Worktrees)"] --> Front["Item-Granular Front End<br/>Token Keys · Sealed Read Lists"]
  Front --> CAS[("Shared Content-Addressed Store<br/>~/.blaze/store · Page-Cache Only<br/>Self-Cleaning · Deduplicated")]
  CAS --> Check["Selective Check & Test<br/>O(edited_items) in ms"]
  CAS --> Backend["Non-LLVM Backend<br/>Lazy JIT + PGO · Parallel AOT<br/>CPU / GPU / ANE Lowering"]
  CAS --> Sandbox["3-Tier Confinement & Proofs<br/>Tier-0 Reflect · Tier-1 Lean-4 SFI (x27 Fuel)<br/>Tier-2 hvbox · In-Process CIC Kernel"]
```

---

## What Owning the Full Stack Unlocks

<table>
  <tr>
    <td width="50%" valign="top">
      <h3>01 · Instant Drop-In &amp; Shared Store</h3>
      <p>
        Point <code>blaze {check, build, run, test}</code> at any existing Cargo workspace. Your crates, dependencies, and flags work unchanged — with zero <code>cargo</code> or <code>rustc</code> underneath.
      </p>
      <ul>
        <li><strong>Item-granular rebuilds:</strong> edit one function, recompile only what it touched.</li>
        <li><strong>Selective <code>blaze test</code>:</strong> skips every test your edit cannot reach.</li>
        <li><strong>One store across worktrees:</strong> replaces 4× bloated <code>target/</code> folders with one self-cleaning CAS shared across every checkout.</li>
      </ul>
    </td>
    <td width="50%" valign="top">
      <h3>02 · Sandboxed &amp; Deterministic</h3>
      <p>
        Compile-time code runs confined without paying a WebAssembly tax or risking your host machine.
      </p>
      <ul>
        <li><strong>Tier-0 comptime:</strong> <code>#[blaze::reflect]</code> + <code>inline for</code> replace heavy proc macros.</li>
        <li><strong>Tier-1 Lean-4 SFI:</strong> pure-Rust proc macros &amp; build scripts run in Lean-verified base-relative AArch64 SFI with deterministic instruction gas (<code>x27</code> fuel — zero flaky timeouts).</li>
        <li><strong>Tier-2 <code>hvbox</code> &amp; <code>blaze-sim</code>:</strong> hypervisor confinement for native tools + single-seed deterministic simulation replay.</li>
      </ul>
    </td>
  </tr>
  <tr>
    <td width="50%" valign="top">
      <h3>03 · Opt-In Language &amp; <code>bstd</code></h3>
      <p>
        Standard Rust stays 100% compatible. Opt in to stricter static guarantees and batteries one piece at a time.
      </p>
      <ul>
        <li><strong>Stronger types:</strong> linear types, value ranges (<code>u32 is 0..=100</code>), union errors (<code>ErrA | ErrB</code>), <code>#[repr(soa)]</code>, and <code>#[repr(wire)]</code>.</li>
        <li><strong>Explicit authority:</strong> capability allocation (<code>using alloc</code>) and typed OS grants (<code>Dir&lt;ReadOnly&gt;</code>) eliminate ambient state.</li>
        <li><strong>Hardware-floor <code>bstd</code>:</strong> HTTP/3, UI, CAD, structured data, and post-quantum crypto alongside <code>std</code>.</li>
      </ul>
    </td>
    <td width="50%" valign="top">
      <h3>04 · Proofs &amp; One Language to Silicon</h3>
      <p>
        Formal verification and heterogeneous compute live directly inside the same compiler pipeline.
      </p>
      <ul>
        <li><strong>Embedded Lean 4 kernel:</strong> checks core language-safety theorems and optimization preservation today; <code>requires</code>/<code>ensures</code> contracts feed the optimizer.</li>
        <li><strong>Plain Rust GPU kernels:</strong> <code>#[gpu::kernel]</code> targets <strong>Metal</strong> and <strong>WebGPU</strong> today, verified against a CPU reference.</li>
        <li><strong>Next on silicon:</strong> Vulkan SPIR-V, CUDA PTX, Apple SME2, Apple Neural Engine (ANE), and minimal VMs from the same source.</li>
      </ul>
    </td>
  </tr>
</table>

---

## Platform Support

| Platform | Target Triple | Status | Notes |
| :--- | :--- | :--- | :--- |
| **macOS (Apple Silicon)** | `aarch64-apple-darwin` | ![Tier 1](https://img.shields.io/badge/Tier_1-Supported-22c55e?style=flat&labelColor=0d1117) | Primary dev host · native Mach-O, lazy JIT + PGO, Metal/ANE path |
| **Linux ARM64** | `aarch64-unknown-linux-gnu` | ![Tier 1](https://img.shields.io/badge/Tier_1-Supported-22c55e?style=flat&labelColor=0d1117) | Primary CI & self-hosting target · glibc ≥ 2.34, native ELF |
| **Linux x86-64** | `x86_64-unknown-linux-gnu` | ![Supported](https://img.shields.io/badge/Supported-CI_Verified-3b82f6?style=flat&labelColor=0d1117) | Release builds + dedicated hardware CI (`x86_64-linux.yaml`) |
| **Windows x86-64** | `x86_64-pc-windows-msvc` | ![Experimental](https://img.shields.io/badge/Experimental-In_Progress-f59e0b?style=flat&labelColor=0d1117) | Experimental CI (`windows-experimental.yaml`) · [tracking #1389](https://github.com/indexable-inc/blaze/issues/1389) |

<sub>Blaze ships its own pinned Rust standard library shelf automatically — you do not need <code>rustup</code> or <code>cargo</code> installed.</sub>

---

<details>
<summary><strong>Drop-in command cheatsheet &amp; LLM-first tooling</strong></summary>

<br>

Blaze answers Cargo's core loop and adds structured, token-efficient tools designed for both humans and autonomous coding agents (`--view agent` / `--view json`):

| Command | Purpose |
| :--- | :--- |
| `blaze check` / `build` / `run` / `test` | Drop-in Cargo workflow with item-granular incremental caching and selective test reruns |
| `blaze query` | Query crate graphs, reverse dependencies, and workspace selectors (`deps(foo)`, `changed()`) |
| `blaze inspect` | Inspect files, line ranges, or items with inline resolved types and docs |
| `blaze codemod` | Syntax-aware structural Rust rewrites (`--pattern` / `--replace`, `--rename-path`) |
| `blaze why <target>` | Explain the exact read-set invalidation that caused an item to recheck or rebuild |
| `blaze explain <code>` | Explain any diagnostic, lint rule, or exit status with concrete fix guidance |
| `blaze prove` | Run formal verification proofs and check `requires`/`ensures` contracts |
| `blaze prof` / `blaze top` | Inspect per-phase build profiles, spans, and live compiler footprint |
| `blaze mcp` / `blaze rpc` | Structured stdio MCP server and typed RPC interface for coding agents and editors |
| `blaze gc` / `blaze clean` | Inspect or reclaim content-addressed store space (runs automatically in the background) |

</details>

<details>
<summary><strong>How the engine works under the hood</strong></summary>

<br>

- **Read-addressed item keys (no reverse-dep graph):** Each task's pre-work key `K` is hashed from normalized item tokens and producer identity, while every external query (including negative absences and `cfg` reads) enters a sealed read list `R`. Unrelated edits, reformatting, and comments cascade nowhere.
- **Page-cache-only CAS (no daemon bloat):** Immutable, byte-aligned records live in append-only, generation-flipped segments under `~/.blaze/store`. Small records read via `pread` into worker bump frames; large arrays map read-only via `mmap`. Segments are verified once and deduplicated across checkouts automatically.
- **Flat SoA IRs & unified non-LLVM backend:** Flat data-oriented front-end and SSA IRs feed one unified machine-code format (`bzcode10`) shared by lazy JIT execution and standalone parallel AOT binaries (`--aot-experimental`). Cold functions (~98% of builds) take a deforested streaming selector; hot functions tier up via cross-run PGO through single-pass acyclic e-graph optimization, backwards linear-scan register allocation, and witness-table monomorphization.
- **Further reading:**
  - [Blaze Technical Architecture Paper (`docs/paper/blaze.pdf`)](docs/paper/blaze.pdf) — full design, proofs, and evaluation
  - [Bottom-Layer Architecture (`docs/plan/design/bottom.md`)](docs/plan/design/bottom.md) — records, store, and forward-wake scheduler
  - [2040 Philosophy (`docs/philosophy.md`)](docs/philosophy.md) — vertical co-design and LLM-first engineering principles
  - [GPU & Compute Plan (`docs/future/gpu/plan.md`)](docs/future/gpu/plan.md) — Metal, WebGPU, Vulkan, and Apple Neural Engine roadmap
  - [Full Documentation Index (`docs/README.md`)](docs/README.md)

</details>

---

## Community & Governance

Join the **[Blaze Discord](https://discord.gg/KWnzdyJpZ3)**, follow **[@andrewgazelka](https://x.com/andrewgazelka)** on X, or email **[andrew@ix.dev](mailto:andrew@ix.dev)** (include `blaze --version` when reporting a bug; teams waiting on Rust CI are welcome to reach out directly).

Open source under **[Apache-2.0](LICENSE-APACHE)**, governed by the public **[Blaze Charter](https://ix.dev/blaze/charter)** with a machine-checked Lean 4 specification. Made at **[ix](https://ix.dev)**.

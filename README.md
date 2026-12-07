<div align="center">

<p>
  <a href="https://ix.dev/blaze/">
    <img alt="blaze — The Rust compiler built for AI agents" src="site/static/og.png" width="100%">
  </a>
</p>

<p>
  <strong>blaze</strong> rebuilds your Rust edits in milliseconds, so you and your agents can check every change.<br>
  Drop-in for Cargo workspaces — zero <code>rustc</code>, zero <code>cargo</code>, already self-hosting.
</p>

<p>
  Read the full story, interactive benchmarks, and manual at <a href="https://ix.dev/blaze/"><strong>ix.dev/blaze →</strong></a>
</p>

<p>
  <a href="docs/paper/blaze.pdf">Paper (PDF)</a> &nbsp;·&nbsp;
  <a href="https://ix.dev/blaze/charter">Charter</a> &nbsp;·&nbsp;
  <a href="https://discord.gg/KWnzdyJpZ3">Discord</a> &nbsp;·&nbsp;
  <a href="https://x.com/andrewgazelka">@andrewgazelka</a>
</p>

<p>
  <a href="https://github.com/indexable-inc/blaze/actions/workflows/blaze.yaml"><img alt="CI" src="https://github.com/indexable-inc/blaze/actions/workflows/blaze.yaml/badge.svg"></a>
  <a href="https://github.com/indexable-inc/blaze/actions/workflows/x86_64-linux.yaml"><img alt="x86-64 Linux" src="https://github.com/indexable-inc/blaze/actions/workflows/x86_64-linux.yaml/badge.svg"></a>
  <a href="https://github.com/indexable-inc/blaze/actions/workflows/windows-experimental.yaml"><img alt="Windows Experimental" src="https://github.com/indexable-inc/blaze/actions/workflows/windows-experimental.yaml/badge.svg"></a>
  <a href="https://github.com/indexable-inc/blaze/actions/workflows/lean.yaml"><img alt="Lean Proofs" src="https://github.com/indexable-inc/blaze/actions/workflows/lean.yaml/badge.svg"></a>
  <a href="LICENSE-APACHE"><img alt="License: Apache-2.0" src="https://img.shields.io/badge/license-Apache--2.0-1f2430?style=flat&labelColor=0d1117"></a>
  <a href="https://discord.gg/KWnzdyJpZ3"><img alt="Discord" src="https://img.shields.io/badge/discord-join-5865F2?style=flat&logo=discord&logoColor=white&labelColor=0d1117"></a>
</p>

</div>

---

## Install

```sh
curl -fsSL https://ix.dev/blaze | sh
```

```sh
blaze check   # typecheck & lint only edited items
blaze test    # rerun only tests affected by your edit
blaze run     # execute immediately with lazy JIT + PGO
blaze build   # build cached native code (--release to optimize)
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

## Platform Support

| Platform | Target | Status |
| :--- | :--- | :--- |
| **macOS (Apple Silicon)** | `aarch64-apple-darwin` | ![Tier 1](https://img.shields.io/badge/Tier_1-Supported-22c55e?style=flat&labelColor=0d1117) |
| **Linux ARM64** | `aarch64-unknown-linux-gnu` | ![Tier 1](https://img.shields.io/badge/Tier_1-Supported-22c55e?style=flat&labelColor=0d1117) |
| **Linux x86-64** | `x86_64-unknown-linux-gnu` | ![Supported](https://img.shields.io/badge/Supported-CI_Verified-3b82f6?style=flat&labelColor=0d1117) |
| **Windows x86-64** | `x86_64-pc-windows-msvc` | ![Experimental](https://img.shields.io/badge/Experimental-In_Progress-f59e0b?style=flat&labelColor=0d1117) |

---

Open source under **[Apache-2.0](LICENSE-APACHE)** · **[Charter](https://ix.dev/blaze/charter)** · **[ix.dev/blaze](https://ix.dev/blaze/)** · Made at **[ix](https://ix.dev)**

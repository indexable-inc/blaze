<div align="center">

<p>
  <a href="https://ix.dev/blaze/">
    <img alt="blaze — The Rust compiler built for AI agents" src="docs/assets/blaze-og.webp" width="100%">
  </a>
</p>

<p>
  <strong>blaze</strong> rebuilds your Rust edits in milliseconds, so you and your agents can check every change.<br>
  Drop-in for Cargo workspaces — zero <code>rustc</code>, zero <code>cargo</code>, already self-hosting.
</p>

<p>
  <a href="https://ix.dev/blaze/"><picture><source media="(prefers-color-scheme: dark)" srcset="docs/assets/btn-site-dark.svg"><img alt="ix.dev/blaze" src="docs/assets/btn-site-light.svg" height="40"></picture></a>&nbsp;&nbsp;<a href="https://discord.gg/KWnzdyJpZ3"><picture><source media="(prefers-color-scheme: dark)" srcset="docs/assets/btn-discord-dark.svg"><img alt="Join Discord" src="docs/assets/btn-discord-light.svg" height="40"></picture></a>
</p>

<p>
  <a href="docs/paper/blaze.pdf"><picture><source media="(prefers-color-scheme: dark)" srcset="docs/assets/btn-paper-dark.svg"><img alt="Paper (PDF)" src="docs/assets/btn-paper-light.svg" height="32"></picture></a>&nbsp;<a href="https://ix.dev/blaze/charter"><picture><source media="(prefers-color-scheme: dark)" srcset="docs/assets/btn-charter-dark.svg"><img alt="Charter" src="docs/assets/btn-charter-light.svg" height="32"></picture></a>&nbsp;<a href="https://x.com/andrewgazelka"><picture><source media="(prefers-color-scheme: dark)" srcset="docs/assets/btn-x-dark.svg"><img alt="@andrewgazelka" src="docs/assets/btn-x-light.svg" height="32"></picture></a>&nbsp;<a href="LICENSE-APACHE"><picture><source media="(prefers-color-scheme: dark)" srcset="docs/assets/btn-license-dark.svg"><img alt="Apache-2.0" src="docs/assets/btn-license-light.svg" height="32"></picture></a>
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

<div align="center">
  <a href="https://ix.dev"><picture><source media="(prefers-color-scheme: dark)" srcset="docs/assets/btn-ix-dark.svg"><img alt="Made at ix" src="docs/assets/btn-ix-light.svg" height="28"></picture></a>
</div>

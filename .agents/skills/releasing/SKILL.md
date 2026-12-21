---
name: releasing
description: "Blaze release versioning and launch policy for public milestones (0.x, 1.0), bugfix patches, and daily canaries (0.YYYYMMDD.N). Use lazy-JIT `blaze build -p blaze-cli` (~60s cold, seconds incremental) for local Mac self-upgrades and `--bundle` + PGO hot tier for self-contained portable binaries and daily canaries. Never use `--aot-experimental` on `blaze-cli` for those builds (20–56 min compiling ~18k mostly-cold functions). Reserve it for fast ~10s `blaze-fact-shim` backend/linker smokes and explicit public milestone static drops. Load before cutting, tagging, naming, or announcing a blaze release, bumping BLAZE_VERSION, or changing release.yaml, r2.py, install.sh, or docs/release.md."
---

# Releasing blaze

blaze moves at AI speed: code ships daily on `canary`, while public releases use crisp, memorable
milestone numbers so users know *when* to re-try blaze and what unlocked.

## Version scheme

| Channel / milestone | Format | Examples | Purpose |
| --- | --- | --- | --- |
| **Public milestone drops (`stable`)** | `MAJOR.MINOR` | `0.1`, `0.2`, `0.3` | Rapid hype drops (every few weeks), each tied to one unmistakable capability unlock, real-repo scoreboard, and demo. |
| **Bugfix patch (`stable`)** | `MAJOR.MINOR.PATCH` | `0.2.1`, `0.2.2` | Targeted fixes between milestone drops without burning the next `0.x`. |
| **Daily bleeding-edge (`canary`)** | `0.YYYYMMDD.N` | `0.20261202.0` | Continuous daily/hourly builds (`promote_stable=false`) so engineering never waits on release ceremonies. |
| **First whole number (`1.0`)** | `1.0` (then `1.1`, `1.2`… or `YY.N`) | `1.0`, `1.1` | Cut once the core Rust drop-in contract is stabilized with few bugs — a stranger can run `blaze run` / `blaze test` cold on real macOS/Linux Cargo workspaces (including native `build.rs` / `-sys` crates) reliably. |
| **Next whole number (`2.0`)** | `2.0` | `2.0` | Reserved strictly for a genuine paradigm shift (the full Blaze stack: `bstd`, comptime reflection, refined types, unikernels, `blaze-shell`, `bgit`), never routine hill-climbing. |

### Current trajectory

- **`0.1`:** Baseline early era.
- **`0.2` (current):** First semantic public milestone drop (`v0.2`) — pairs the release tag `v0.2`
  with a verified real-repo compatibility/speed scoreboard and split-screen demo.
- **`0.3`, `0.4`, … → `1.0`:** Keep shipping fast `0.x` drops as major unlocks land; promote to
  `1.0` once the core drop-in experience has few bugs (do not wait for every moonshot feature, and
  do not burn `1.0` before random real Cargo workspaces build cleanly on the first try).

## Cutting a release

### Mandatory Stable-Release Gate (3-OS Zig Compiler + Open-Source Ecosystem)

GitHub Actions CI is **disabled on normal PRs** (normal PRs verify locally on the Mac via `zig build test` Debug & ReleaseFast + 3-OS cross-compile `x86_64-linux-gnu` & `x86_64-windows-gnu` and admin-merge immediately via `gh pr merge --squash --admin`). CI is reserved strictly for stable releases (`v0.x`, `v0.x.y`, `v1.0`, `release/*`), daily schedule, and `workflow_dispatch`.

Every stable release (`v0.x`, `v0.x.y`, `v1.0`, `release/*`) **MUST** pass `.github/workflows/ecosystem-release-gate.yml` **100% GREEN** before publishing:

1. **3-OS Zig `0.17.1` compiler build (`zig-compiler-3os`):** `compiler/` builds cleanly with Zig `0.17.1` and passes CLI smoke + host-supported tests on all three platforms — **`macOS ARM64` (`macos-15`)**, **`Linux x86_64` (`ubuntu-latest`)**, and **`Windows x86_64` (`windows-latest`)**.
2. **Open-source ecosystem registry (`ecosystem-stable-gate`):** every `tier = "stable-required"` project in `ci/ecosystem.json` (`BurntSushi/ripgrep`, `indexable-inc/hello`, `crates/blaze-std/bl`, plus any promoted OSS projects) builds and passes all smoke checks fail-closed. (`tier = "climbing"` projects report non-blocking progress in `$GITHUB_STEP_SUMMARY`.)

Daily dated canaries (`0.YYYYMMDD.N`) are excluded from the blocking tag gate so engineering ships continuously without waiting on stable-gate climbs; `workflow_dispatch` with `release_gate=true` lets maintainers run the exact fail-closed gate pre-tag.

Local Mac self-upgrades and dev builds must use lazy-JIT `blaze build -p blaze-cli` (~60s cold,
seconds incremental), and self-contained portable binaries / daily canaries (`0.YYYYMMDD.N`) must
use `--bundle` + PGO hot tier. Never use `--aot-experimental` on `blaze-cli` for these builds —
it spends 20–56 minutes compiling ~18k mostly-cold functions. Reserve `--aot-experimental` strictly
for fast ~10s `blaze-fact-shim` backend/linker smokes and explicit public milestone static drops
(`0.x`, `1.0`).

1. **Pass the 3-OS + OSS ecosystem stable gate** (`.github/workflows/ecosystem-release-gate.yml`,
   `ci/ecosystem.json` `tier = "stable-required"`), smoke the exact tree (`landing` skill, rule 68)
   on the Mac, and verify the real-project smoke corpus (`docs/release.md#the-smoke-corpus`).
2. **Bump the dev default** in `crates/blaze-cli/RELEASE` (read by `BLAZE_VERSION` in
   `crates/blaze-cli/src/main.rs`, e.g. `0.2-dev` → `0.3-dev`) at the start of the next `0.x` cycle
   so local builds always name the upcoming drop; `release.yaml` stamps `crates/blaze-cli/RELEASE`
   with the release version before self-hosted `blaze build`.
3. **Tag or dispatch `.github/workflows/release.yaml`:**
   - Public drop on `stable` + `canary`: push tag `v0.2` (or `v0.2.1`, `v1.0`), or dispatch
     `release.yaml` with `tag: v0.2`, `promote_stable: true`.
   - Canary-only build: dispatch `release.yaml` with `tag: v0.YYYYMMDD.N`, `promote_stable: false`
     so `stable` stays on the latest milestone drop.
4. **Verify after publish:** confirm `https://blaze-releases.ix.dev/channels/stable` and `canary`
   and run `curl -fsSL https://ix.dev/blaze | sh` + `blaze --version`.
5. **Launch artifacts for `0.x` / `1.0`:** every public milestone drop pairs the tag with measured
   cold/warm/incremental numbers and a live real-repo scoreboard (never unverified claims).

---
status: plan
summary: "2040 Pure-Blaze Config (`blaze.rs`/`home.rs`/`system.rs`) and unified `blazeOS` declarative state engine: replaces TOML, Starlark, direnv, Home Manager, nix-darwin, and NixOS with one statically typed `#[blaze::pure]` graph, mandatory `BLZENV01` repo lockfiles, sub-ms built-in direnv, 0-ms-RTT outdated-Blaze warnings, and atomic `BLZGEN01` generations with O(1) rollback."
date: 2026-12-04
phase: partial
built: [crates/blaze-env, crates/blaze-tool-env, crates/blaze-cli/src/env_cmd.rs]
---

# 2040 Pure-Blaze Config & Unified `blazeOS` Declarative State Engine

## Today

The `#![no_std]`, `#![forbid(unsafe_code)]`, `#![blaze::sans_io]` core in `crates/blaze-env` and its
sibling commands in `crates/blaze-tool-env` (wired through
`crates/blaze-cli-spec/src/blaze_app.rs` and `crates/blaze-cli/src/main.rs`) implement:

- Pure deterministic Blaze config evaluation (`PureBlazeEval`, `eval_env_source`,
  `eval_home_source`, `eval_system_source`) enforcing `EffectSet::EMPTY` (rejecting ambient IO,
  env macros, clock/RNG, and `unsafe`) with content-addressed `EvalCacheKey` memoization.
- Three independently usable AND composable declarative layers: `RepoEnv` (`blaze.rs`), `HomeSpec`
  (`~/.blaze/home.rs`), and `SystemSpec` (`system.rs` across `DarwinAarch64`, `LinuxAarch64`, and
  `BlazeOsBareMetalAarch64`).
- Canonical `BLZENV01` lockfiles (`VerifiedEnvLock`) with BLAKE3 integrity seals, SHA-256 + BLAKE3
  + SLSA OIDC + `.blzcap` artifact verification (`verify_artifact`), and strict Git-repo lockfile
  enforcement (`validate_repo_env`, Rule 3: missing or stale `blaze.lock` is an immediate hard
  error).
- Sub-millisecond built-in `direnv` (`compute_shell_delta`, `render_shell_hook`,
  `render_shell_delta`) with O(1) `EnvCacheKey` short-circuiting, direct content-addressed `PATH`
  prepending into `~/.blaze/store/env/<digest>/bin`, clean global restore on leaving a repo, and
  zero-injection escaping for `bash`, `zsh`, and `fish`.
- Non-blocking 0-ms-RTT loud outdated-Blaze detection (`check_blaze_freshness`,
  `render_freshness_banner`) runs in `crates/blaze-cli/src/env_cmd.rs` at CLI startup.
  `blaze build -p blaze-tool-env` provides the `blaze-update`, `blaze-env`, `blaze-home` and
  `blaze-os` sibling binaries.
- Atomic transactional generations and O(1) rollback (`GenerationLedger`, `SwitchPlan`,
  `VerifiedSwitch`, sealed `BLZGEN01` wire format) across standalone `HomeSpec` and unified
  `SystemSpec`.

Not built:
- Full `#[comptime]` compiler-backed execution of arbitrary multi-module `blaze.rs` libraries and
  remote release binary streaming download inside `blaze update` (currently uses deterministic local
  verification receipts while network release fetch wiring lands).
- Host OS actuator drivers applying `launchd`/`defaults`, Linux `systemd`/`sysctl`/nftables, and
  bare-metal AArch64 `blazeOS` boot-image emission directly from `SwitchPlan`.

## Why Pure Deterministic Blaze Beats TOML, Nix, and Starlark

Modern build and system-configuration stacks fragment across four incompatible languages:
Cargo/TOML (static, no composition), Nix (dynamically typed lazy functional DSL with opaque
evaluation errors), Buck2 Starlark (untyped Python dialect bolted onto a Rust core), and `direnv`
(shell scripts spawning external subshells on every `cd`).

| Dimension | Cargo + TOML | Nix + Home Manager + nix-darwin | Buck2 Starlark | Pure-Blaze `blaze.rs` + `blazeOS` |
|---|---|---|---|---|
| Config language | Static TOML (no functions/abstraction) | Dynamically typed lazy Nix DSL | Dynamically typed Python-like Starlark | Statically typed `#[blaze::pure]` Blaze Rust |
| Impurity / ambient IO | Build scripts (`build.rs`) unrestricted | Restricted eval + IFD footguns | Sandboxed interpreter | Compile-time `EffectSet::EMPTY` + `ReadOnlyTree` |
| Warm eval latency | Parse TOML every invocation | Hundreds of ms to seconds | Tens of ms | 0 ms via `BLAKE3(source + target + inputs)` |
| Repo lockfile rule | Optional / silent floating updates | `flake.lock` | Manual / external | Mandatory `BLZENV01` in Git repos (Rule 3) |
| Per-repo `cd` switching | None (external `direnv` + Nix shell) | Slow subshell / `nix-direnv` cache | None | Built-in `<0.3 ms` O(1) store `PATH` delta |
| Security boundary | None per binary | Store paths (no syscall/cap profile) | Action sandbox | Attested `BZBT01` + per-tool `.blzcap` manifest |
| System & OS scope | Rust crates only | Separate tools (HM, nix-darwin, NixOS) | Build graph only | One unified graph: `RepoEnv` ⊂ `HomeSpec` ⊂ `SystemSpec` |
| Rollback | Manual | Symlink farm generations | N/A | Atomic `BLZGEN01` ledger + instant O(1) rollback |

## Programming-Language Primitives Powering 2040 Pure-Blaze Config

1. **`EffectSet::EMPTY` (`#[blaze::pure]`):** Config functions (`env`, `home`, `system`) carry the
   empty effect set. Ambient filesystem access, network sockets, wall clock, OS RNG, ambient
   environment variables (`env!`, `std::env`), and `unsafe` are statically refused before execution.
2. **`#[comptime]` evaluation:** Reusable org presets, target matrices, and custom `BuildRule`
   factories are ordinary statically typed Blaze functions with full IDE completion and zero
   Starlark/Nix syntax split.
3. **`SemanticItemId` memoization:** `compute_eval_cache_key` hashes
   `(canonical_source, host_target, ReadOnlyTree digests)` into an `EvalCacheKey` so repeated
   invocations and prompt hooks short-circuit in microseconds.
4. **`ReadOnlyTree` capability:** Any config that inspects workspace files (e.g., reading a version
   pin or dotfile template) receives an explicit content-addressed `ReadOnlyTree { root,
   content_digest }` whose digest enters the `EvalCacheKey` automatically (Rule 21).
5. **`#[blaze::verified_by]` & Rule-74 proof types:** `VerifiedArtifact`, `VerifiedEnvLock`, and
   `VerifiedSwitch` cannot be forged; every downstream consumer (`plan_env_update`,
   `compute_shell_delta`, `GenerationLedger::commit_switch`) takes the proof type, making
   unverified activation unrepresentable.
6. **`#[repr(wire)]` canonical lockfiles & ledgers:** `BLZENV01` (`blaze.lock` / `~/.blaze/env.lock`
   / `~/.blaze/home.lock` / `system.lock`) and `BLZGEN01` (`GenerationLedger`) are deterministic,
   byte-canonical, sorted by key, and sealed with a trailing BLAKE3 integrity digest.

## Unified 3-Layer Composable `blazeOS` State Model

Every layer is **independently usable AND composable** — matching how Home Manager runs standalone
on macOS/Linux or embedded inside NixOS, while sharing one lock format, one `.blzcap` capability
model, and one atomic generation engine:

```text
  Layer 1: RepoEnv    (<repo>/blaze.rs + required <repo>/blaze.lock)
           Standalone in ANY Git repo on macOS, Linux, or blazeOS.
           Pins repo `blaze` version, attested tools, explicit env vars, pure BuildRules.

  Layer 2: HomeSpec   (~/.blaze/home.rs + ~/.blaze/home.lock)
           Standalone on macOS / any Linux distro (`blaze home switch`),
           OR embedded inside SystemSpec (`System::new(host).home(Home::new()...)`).
           Manages user packages (BZBT01 + .blzcap), declarative dotfiles, shell hooks, user services.

  Layer 3: SystemSpec (system.rs + system.lock)
           Unified declarative host/OS state across all three target platforms:
             - HostPlatform::DarwinAarch64           (replaces nix-darwin: defaults, launchd, /etc)
             - HostPlatform::LinuxAarch64            (replaces NixOS: io_uring/UDP/mlx5 sysctl, services, IXTP01 firewall)
             - HostPlatform::BlazeOsBareMetalAarch64 (single bootable content-addressed AArch64 unikernel/OS image)
```

### Example Pure-Blaze Configs

```rust
// <repo>/blaze.rs (Layer 1 — standalone RepoEnv)
#[blaze::pure]
pub fn env(host: Target) -> Env {
    Env::new()
        .blaze("0.20261203.0")
        .pkg(Pkg::attested("indexable-inc/blaze", "0.20261203.0").cap("workspace"))
        .var("EDITOR", "zed")
}

// ~/.blaze/home.rs (Layer 2 — standalone HomeSpec OR embedded in SystemSpec)
#[blaze::pure]
pub fn home(host: Target) -> Home {
    Home::new()
        .blaze("0.20261203.0")
        .pkg(Pkg::attested("ripgrep", "14.1.0").cap("read-only"))
        .dotfile(".zshrc", "eval \"$(blaze env hook zsh)\"\n", 0o644)
        .shell("zsh")
}

// system.rs (Layer 3 — unified DarwinAarch64 / LinuxAarch64 / BlazeOsBareMetalAarch64)
#[blaze::pure]
pub fn system(host: Target) -> System {
    let mut s = System::new(host)
        .hostname("ix-metal-01")
        .blaze("0.20261203.0")
        .firewall_port(4433, "ixtp");
    if host.is_bare_metal() {
        s = s.bare_metal("mlx5-aarch64", "nvme0n1:/cas");
    }
    s
}
```

## Atomic Transactional Generations & O(1) Rollback

Every `blaze home switch` or `blaze os switch`:
1. Evaluates the pure `home.rs` / `system.rs` into a canonical `SystemDigest`.
2. Computes the exact minimal `SwitchPlan` (dotfiles to write/remove, only changed services to
   reload/start/stop — zero unnecessary restarts, macOS `defaults`, Linux `sysctl`, firewall rules).
3. Verifies the sealed `BLZENV01` lockfile matches `target_system_blake3` (`VerifiedSwitch::verify`);
   any tampered digest or stale lock aborts **before** flipping the active generation pointer.
4. Appends an immutable `GenerationRecord` to the sealed `BLZGEN01` `GenerationLedger` and flips the
   single `current` generation pointer once.
5. `blaze os rollback [gen_id]` / `blaze home rollback [gen_id]` flips `current` back in O(1),
   restoring the exact previous content-addressed generation closure.

## Environment Variables & Non-Blocking Freshness Controls

- `BLAZE_NO_UPDATE_CHECK`: when set to `1`, `true`, `TRUE`, or `yes`, suppresses the non-blocking
  0-ms-RTT startup outdated-Blaze freshness warning banner (also suppressed by `-q`/`--quiet` and
  on machine-consumed commands such as `rpc`, `__complete`, `env apply`, and `env hook`).
- `BLAZE_ENV_CACHE`: content-addressed `EnvCacheKey` hex digest exported into the interactive shell
  by `blaze env apply <bash|zsh|fish>` so repeated `cd`/prompt hooks short-circuit as an O(1) no-op
  in `<0.3 ms`.
- `BLAZE_ENV_ACTIVE`: starter marker variable written by `blaze env init` into `<repo>/blaze.rs` to
  confirm the repository environment is active in the current shell.

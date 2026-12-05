//! Unified pure deterministic Blaze environment, configuration, and `blazeOS` system state engine.
//!
//! Replaces TOML/Starlark/Nix/direnv/Home Manager/nix-darwin/NixOS with ONE statically typed,
//! pure deterministic Blaze configuration graph (`#[blaze::pure]`, `EffectSet::EMPTY`), organized
//! into three independently usable AND composable layers:
//!
//! - **`RepoEnv` (`<repo>/blaze.rs` + required `blaze.lock`):** standalone per-repo toolchain &
//!   package pin + deterministic env vars + custom pure build rules + `<0.3 ms` built-in `direnv`.
//! - **`HomeSpec` (`~/.blaze/home.rs` + `~/.blaze/home.lock`):** standalone Home Manager
//!   replacement on macOS/Linux (attested `BZBT01` + `.blzcap` packages, declarative dotfiles,
//!   shell hooks, user services), also embeddable inside `SystemSpec`.
//! - **`SystemSpec` (`system.rs` + `system.lock`):** unified host declarative system model across
//!   `HostPlatform::DarwinAarch64` (nix-darwin), `HostPlatform::LinuxAarch64` (NixOS), and
//!   `HostPlatform::BlazeOsBareMetalAarch64` (bootable content-addressed `blazeOS` unikernel),
//!   switched via atomic transactional [`GenerationLedger`] generations and O(1) rollback.
//!
//! Pure `#![no_std]`, `#![blaze::sans_io]`, `#![forbid(unsafe_code)]`, zero stored allocators,
//! zero `core::fmt`, zero `as` casts.

#![no_std]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]
#![forbid(unsafe_code)]

pub mod direnv;
pub mod dsl;
pub mod freshness;
pub mod generation;
pub mod lock;
pub mod types;
pub mod update;

#[cfg(test)]
mod tests;

pub use direnv::{
    AppliedEnvState, EnvDeltaOpts, ShellDelta, compute_env_cache_key, compute_shell_delta,
    is_valid_env_key, render_shell_delta, render_shell_hook, write_shell_escaped,
};
pub use dsl::{
    BareMetalSpec, BuildRule, DarwinDefaultSpec, DotfileSpec, EnvVar, FirewallPortSpec, HomeSpec,
    PkgSpec, PureBlazeEval, PureEvalBudget, ReadOnlyTree, RepoEnv, RuleAction, ServiceSpec,
    SysctlSpec, SystemSpec, compute_eval_cache_key, eval_env_source, eval_home_source,
    eval_system_source,
};
pub use freshness::{
    BlazeVersion, CachedLatestStable, DEFAULT_STABLE_TTL_SECS, FreshnessStatus,
    check_blaze_freshness, encode_latest_stable_json, parse_latest_stable_json,
    render_freshness_banner,
};
pub use generation::{
    DefaultChange, DotfileChange, FirewallChange, GENERATION_MAGIC, GenerationLedger,
    GenerationRecord, ServiceChange, SwitchPlan, SysctlChange, VerifiedSwitch, decode_ledger,
    diff_home_specs, diff_system_specs, encode_ledger,
};
pub use lock::{
    EnvLock, LOCK_MAGIC, LOCK_VERSION, LockedPkg, RepoKind, RepoValidation, VerifiedEnvLock,
    encode_lock, validate_repo_env, verify_and_decode_lock,
};
pub use types::{
    ArtifactBlake3, ArtifactSha256, CapManifestDigest, CapProfile, Digest32, EnvCacheKey,
    EnvError, EvalCacheKey, FileMode, GenerationId, HostPlatform, LayerKind, LockDigest,
    ManifestDigest, PkgSource, ShellKind, SlsaAttestationDigest, SystemDigest, Target,
};
pub use update::{
    ArtifactVerifyInput, CandidateArtifact, UpdateAction, UpdatePlan, VerifiedArtifact,
    plan_env_update, verify_artifact,
};

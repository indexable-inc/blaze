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

#[cfg(any(feature = "commands", test))]
pub mod direnv;
#[cfg(any(feature = "commands", test))]
pub mod dsl;
pub mod freshness;
#[cfg(any(feature = "commands", test))]
pub mod generation;
pub mod lock;
pub mod types;
#[cfg(any(feature = "commands", test))]
pub mod update;

#[cfg(test)]
mod tests;

#[cfg(any(feature = "commands", test))]
pub use direnv::{
    AppliedEnvState, EnvDeltaOpts, ShellDelta, compute_env_cache_key, compute_shell_delta,
    is_valid_env_key, render_shell_delta, render_shell_hook, write_shell_escaped,
};
#[cfg(any(feature = "commands", test))]
pub use dsl::{
    BareMetalSpec, BuildRule, DarwinDefaultSpec, DotfileSpec, FirewallPortSpec, HomeSpec,
    PkgSpec, PureBlazeEval, PureEvalBudget, ReadOnlyTree, RepoEnv, RuleAction, ServiceSpec,
    SysctlSpec, SystemSpec, compute_eval_cache_key, eval_env_source, eval_home_source,
    eval_system_source,
};
pub use freshness::{
    BlazeVersion, CachedLatestStable, DEFAULT_STABLE_TTL_SECS, FreshnessStatus,
    check_blaze_freshness, encode_latest_stable_json, parse_latest_stable_json,
    render_freshness_banner,
};
#[cfg(any(feature = "commands", test))]
pub use generation::{
    DefaultChange, DotfileChange, FirewallChange, GENERATION_MAGIC, GenerationLedger,
    GenerationRecord, ServiceChange, SwitchPlan, SysctlChange, VerifiedSwitch, decode_ledger,
    diff_home_specs, diff_system_specs, encode_ledger,
};
pub use lock::{
    EnvLock, EnvVar, LOCK_MAGIC, LOCK_VERSION, LockedPkg, RepoKind, RepoValidation, VerifiedEnvLock,
    encode_lock, verify_and_decode_lock,
};
#[cfg(any(feature = "commands", test))]
pub use lock::validate_repo_env;
pub use types::{
    ArtifactBlake3, ArtifactSha256, CapManifestDigest, CapProfile, Digest32, EnvCacheKey,
    EnvError, EvalCacheKey, FileMode, GenerationId, HostPlatform, LayerKind, LockDigest,
    ManifestDigest, PkgSource, ShellKind, SlsaAttestationDigest, SystemDigest, Target,
};
#[cfg(any(feature = "commands", test))]
pub use update::{
    ArtifactVerifyInput, CandidateArtifact, UpdateAction, UpdatePlan, VerifiedArtifact,
    plan_env_update, verify_artifact,
};

use blaze_own::{Alloc, Arena, Brand, ScratchBuf, cap::CompactVec, replace_linear};
use blaze_text::{Count, Put, Writes};
use core::marker::PhantomData;

/// Sealed wire text owned by the caller's arena.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Encoded<'a>(&'a str);

/// Keep the first refusal until the writer finishes its chain.
struct WireSink<'a> {
    bytes: ScratchBuf<'a>,
    status: Result<(), EnvError>,
}

impl Put for WireSink<'_> {
    fn put_str(&mut self, text: &str) {
        if self.status.is_ok() {
            self.status = self.bytes.try_extend_from_slice(text.as_bytes()).map_err(|full| {
                EnvError::BoundsExceeded { what: "encoded wire text", limit: full.capacity }
            });
        }
    }
}

impl<'a> Encoded<'a> {
    /// Reserve one arena block for the body and the fixed-width hex seal.
    fn sealed(
        arena: Arena<'a>,
        body: impl Fn(&mut dyn Put),
        label: &str,
        digest: impl FnOnce(&[u8]) -> Digest32,
    ) -> Result<Self, EnvError> {
        let mut count = Count::new();
        body(&mut count);
        let len = count.bytes.saturating_add(label.len()).saturating_add(64 + 1);
        let bytes = arena.try_put_iter((0..len).map(|_| 0u8))?;
        let mut sink = WireSink { bytes: ScratchBuf::new(bytes), status: Ok(()) };
        body(&mut sink);
        sink.status?;
        if sink.bytes.len() != count.bytes {
            return Err(EnvError::BoundsExceeded { what: "encoded body size changed", limit: count.bytes });
        }
        let seal = digest(sink.bytes.as_slice());
        sink.str(label).show(&seal).byte(b'\n');
        sink.status?;
        if sink.bytes.remaining() != 0 {
            return Err(EnvError::BoundsExceeded { what: "encoded seal size changed", limit: len });
        }
        let text = core::str::from_utf8(bytes).map_err(|_| EnvError::MalformedWireLine {
            line: 0,
            what: "invalid UTF-8 in encoded wire text",
        })?;
        Ok(Self(text))
    }

    /// Borrows the entire encoding, including the digest line.
    pub const fn as_str(&self) -> &'a str {
        self.0
    }
}

/// Keeps an arena-backed result tied to the arena even when its reader has no
/// allocator capability. Only the builders in this crate can grow these rows.
#[derive(Debug, PartialEq, Eq)]
pub struct ArenaGuard<'a, T: Copy> {
    rows: CompactVec<T>,
    lifetime: PhantomData<Brand<'a>>,
}

impl<'a, T: Copy> ArenaGuard<'a, T> {
    const fn new() -> Self {
        Self { rows: CompactVec::new(), lifetime: PhantomData }
    }

    #[cfg(any(feature = "commands", test))]
    fn try_from_slice(items: &[T]) -> Result<Self, EnvError> using alloc: Alloc<'a> {
        let rows = CompactVec::try_from_slice(items)?;
        Ok(Self { rows, lifetime: PhantomData })
    }

    /// Read the initialized rows while the arena guard is alive.
    pub fn as_slice(&self) -> &[T] {
        self.rows.as_slice()
    }

    pub fn len(&self) -> usize {
        self.as_slice().len()
    }

    pub fn is_empty(&self) -> bool {
        self.as_slice().is_empty()
    }

    fn as_mut_slice(&mut self) -> &mut [T] {
        self.rows.as_mut_slice()
    }

    fn append(&mut self, value: T) -> Result<(), EnvError> using alloc: Alloc<'a> {
        self.rows.try_push(value).map_err(|refused| EnvError::from(refused.why))
    }
}

impl<T: Copy> Default for ArenaGuard<'_, T> {
    fn default() -> Self {
        Self::new()
    }
}

impl<T: Copy> Drop for ArenaGuard<'_, T> {
    fn drop(&mut self) {
        replace_linear(&mut self.rows, CompactVec::new()).drop_in_bump();
    }
}

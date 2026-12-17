//! `blaze-cap`: compiler-enforced capability sandbox core (`#![no_std]`,
//! `#![forbid(unsafe_code)]`, `#![blaze::sans_io]`).
//!
//! - [`policy`]: fine-grained capability rules (`FsRule`, `NetRule`, `EnvRule`, `ProcRule`),
//!   resource limits (`ResourceLimits`), built-in sensitive path / cloud metadata IP / secret env
//!   denials, and safe named presets (`remote_run_default`, `workspace_dev_default`,
//!   `pure_dependency`, `allow_all`).
//! - [`attenuate`]: exact set-theoretic monotone attenuation (`CapabilityPolicy::attenuate`),
//!   per-crate isolation (`CrateCapabilityTable`), the sans-IO PAL hostcall broker
//!   (`CapabilityBroker`) returning Rule-74 unforgeable [`CapGrant`] tokens, and zero-`core::fmt`
//!   actionable denial formatting (`write_cap_denied` via `blaze_text::Put`/`Show`).
//! - [`manifest`]: deterministic canonical `.blzcap` binary codec (`BLZCAP01`, v1, BLAKE3 trailer,
//!   strict bounds) and Rule-74 verify-once [`VerifiedCapManifest`].
//! - [`os_profile`]: Tier-2 native C FFI OS confinement synthesizers (macOS Seatbelt SBPL text &
//!   Linux Landlock ABI v4 path/port rule plan).
//! - [`plant`]: typed planted-bug seam (`CapPlant`) for `blaze-sim` oracle controls.
//!
//! Public records use `#[blaze::no_auto]` with explicit derives to expose the same traits
//! under Rust 2024 and Blaze, including the absence of automatic debug output for policy data.

#![no_std]
#![forbid(unsafe_code)]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]

use blaze_own::{DropWith, take_option};
use core::ops::{Deref, DerefMut};

/// Keep a policy or scratch structure paired with its teardown capability
/// until it is published. Only a consuming operation can empty the slot.
struct Scoped<T: DropWith<C>, C: Copy>(Option<T>, C);

impl<T: DropWith<C>, C: Copy> Scoped<T, C> {
    fn new(#[blaze::consumes] value: T, alloc: C) -> Self {
        Self(Some(value), alloc)
    }

    fn into_inner(mut self) -> T {
        let Some(value) = take_option(&mut self.0) else { unreachable!() };
        value
    }
}

impl<T: DropWith<C>, C: Copy> Deref for Scoped<T, C> {
    type Target = T;

    fn deref(&self) -> &T {
        let Some(value) = &self.0 else { unreachable!() };
        value
    }
}

impl<T: DropWith<C>, C: Copy> DerefMut for Scoped<T, C> {
    fn deref_mut(&mut self) -> &mut T {
        let Some(value) = &mut self.0 else { unreachable!() };
        value
    }
}

impl<T: DropWith<C>, C: Copy> Drop for Scoped<T, C> {
    fn drop(&mut self) {
        if let Some(value) = take_option(&mut self.0) {
            value.drop_with(self.1);
        }
    }
}

pub mod attenuate;
pub mod manifest;
pub mod os_profile;
pub mod plant;
pub mod policy;

#[cfg(test)]
mod tests;

pub use attenuate::{
    BlockedOp, CapDenied, CapGrant, CapGrantKind, CapabilityBroker, CrateCapabilityTable, CrateId,
    DenyReason, write_cap_denied,
};
pub use manifest::{
    BLZCAP_MAGIC, BLZCAP_VERSION, MAX_MANIFEST_BYTES, MAX_RULES_PER_SECTION, ManifestError,
    VerifiedCapManifest, decode_blzcap, decode_blzcap_planted, encode_blzcap,
};
pub use os_profile::{
    LANDLOCK_ABI_VERSION, LANDLOCK_ACCESS_FS_EXECUTE, LANDLOCK_ACCESS_FS_MAKE_REG,
    LANDLOCK_ACCESS_FS_READ_DIR, LANDLOCK_ACCESS_FS_READ_FILE, LANDLOCK_ACCESS_FS_REMOVE_DIR,
    LANDLOCK_ACCESS_FS_REMOVE_FILE, LANDLOCK_ACCESS_FS_TRUNCATE, LANDLOCK_ACCESS_FS_WRITE_FILE,
    LANDLOCK_ACCESS_NET_BIND_TCP, LANDLOCK_ACCESS_NET_CONNECT_TCP, LandlockNetPortRule,
    LandlockPathRule, LandlockPlan, synthesize_linux_landlock, synthesize_macos_seatbelt,
    write_landlock_plan,
};
pub use plant::CapPlant;
pub use policy::{
    CAP_DOMAIN_BITS, CapError, CapSet, CapabilityPolicy, CidrV4, EnvRule, FixedHost, FixedName,
    FixedPath, FsAccess, FsRule,
    HostPattern, MAX_HOST_LEN, MAX_NAME_LEN, MAX_PATH_LEN, NetKind, NetRule, PathError, PortRange,
    ProcRule, ResourceLimits, SensitivePathKind, is_builtin_sensitive_path,
    is_cloud_metadata_host, is_loopback_host, is_secret_looking_env, path_matches_prefix,
};

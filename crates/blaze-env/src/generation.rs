//! `blazeOS` atomic transactional generations, minimal declarative state diffing (`SwitchPlan`),
//! Rule-74 [`VerifiedSwitch`] proof gate, and instant O(1) rollback (`GenerationLedger`).
//!
//! Works identically for:
//! - Standalone `HomeSpec` (`blaze home switch` / `blaze home rollback`) on macOS or any Linux distro,
//! - Unified `SystemSpec` (`blaze os switch` / `blaze os rollback`) on `DarwinAarch64` (`nix-darwin`),
//!   `LinuxAarch64` (`NixOS`), and `BlazeOsBareMetalAarch64` (bare-metal `blazeOS`).

#![blaze::sans_io]

use blaze_own::{Alloc, Arena};
use blaze_text::Writes;
use core::hash::Hash;

use crate::{ArenaGuard, Encoded};
use crate::dsl::{
    DotfileSpec, FirewallPortSpec, HomeSpec, PkgSpec, ServiceSpec, SystemSpec,
};
use crate::lock::{EnvVar, VerifiedEnvLock};
use crate::types::{
    Digest32, EnvError, FileMode, GenerationId, HostPlatform, LayerKind, LockDigest, SystemDigest,
};

/// Canonical magic header for the persisted `blazeOS` / `blaze home` generation ledger.
pub const GENERATION_MAGIC: &str = "BLZGEN01";
/// Maximum immutable generation records held in one ledger (Rule 18).
pub const MAX_GENERATIONS: usize = 4_096;

/// Immutable content-addressed generation record appended on each verified switch.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct GenerationRecord {
    pub gen_id: GenerationId,
    pub parent_gen: Option<GenerationId>,
    pub layer: LayerKind,
    pub platform: HostPlatform,
    pub system_blake3: SystemDigest,
    pub lock_digest: LockDigest,
    pub services_hash: Digest32,
    pub dotfiles_hash: Digest32,
}

/// Minimal declarative dotfile delta.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum DotfileChange<'a> {
    Write { rel_path: &'a str, content_blake3: Digest32, mode: FileMode },
    Remove { rel_path: &'a str },
}

/// Minimal declarative service delta (unchanged services are NEVER restarted!).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum ServiceChange<'a> {
    Start { name: &'a str, exec_path: &'a str },
    Reload { name: &'a str, exec_path: &'a str },
    Stop { name: &'a str },
}

/// Minimal macOS `defaults` delta (`HostPlatform::DarwinAarch64`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum DefaultChange<'a> {
    Set { domain: &'a str, key: &'a str, value: &'a str },
    Delete { domain: &'a str, key: &'a str },
}

/// Minimal Linux `sysctl` delta (`HostPlatform::LinuxAarch64`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum SysctlChange<'a> {
    Set { key: &'a str, value: &'a str },
}

/// Minimal firewall / `IXTP01` port delta.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum FirewallChange {
    Allow(FirewallPortSpec),
    Revoke(FirewallPortSpec),
}

// Preserve the evaluated target independently of the public CLI fields.
// A lock seal alone cannot establish which rows the spec requested.
#[derive(PartialEq, Eq, Debug)]
struct SwitchIdentity<'a> {
    layer: LayerKind,
    platform: HostPlatform,
    target_system_blake3: SystemDigest,
    target_services_hash: Digest32,
    target_dotfiles_hash: Digest32,
    blaze_version: &'a str,
    packages: ArenaGuard<'a, PkgSpec<'a>>,
    vars: &'a [EnvVar<'a>],
}

/// Exact minimal declarative state diff computed between two generations.
#[derive(PartialEq, Eq, Debug)]
pub struct SwitchPlan<'a> {
    identity: SwitchIdentity<'a>,
    action_seal: Digest32,
    pub layer: LayerKind,
    pub platform: HostPlatform,
    pub target_system_blake3: SystemDigest,
    pub target_services_hash: Digest32,
    pub target_dotfiles_hash: Digest32,
    pub dotfiles: ArenaGuard<'a, DotfileChange<'a>>,
    pub services: ArenaGuard<'a, ServiceChange<'a>>,
    pub darwin_defaults: ArenaGuard<'a, DefaultChange<'a>>,
    pub linux_sysctls: ArenaGuard<'a, SysctlChange<'a>>,
    pub firewall: ArenaGuard<'a, FirewallChange>,
    pub bare_metal_changed: bool,
}

impl<'a> SwitchPlan<'a> {
    // Build directly into the result the CLI consumes so no allocator conversion
    // or second copy of the change lists is needed.
    fn new(identity: SwitchIdentity<'a>) -> Self {
        Self {
            layer: identity.layer,
            platform: identity.platform,
            target_system_blake3: identity.target_system_blake3,
            target_services_hash: identity.target_services_hash,
            target_dotfiles_hash: identity.target_dotfiles_hash,
            identity,
            action_seal: Digest32::ZERO,
            dotfiles: ArenaGuard::new(),
            services: ArenaGuard::new(),
            darwin_defaults: ArenaGuard::new(),
            linux_sysctls: ArenaGuard::new(),
            firewall: ArenaGuard::new(),
            bare_metal_changed: false,
        }
    }

    // Direct public fields can be swapped between plans. Bind the complete
    // action sequence to this plan before exposing it to the caller. This
    // digest is only compared in-process, never persisted as a wire format.
    fn seal_actions(&self) -> Digest32 {
        struct Actions(blaze_blake3::Hasher);
        impl core::hash::Hasher for Actions {
            fn write(&mut self, bytes: &[u8]) {
                self.0.update(bytes);
            }

            fn finish(&self) -> u64 {
                let [a, b, c, d, e, f, g, h, ..] = self.0.finalize();
                u64::from_le_bytes([a, b, c, d, e, f, g, h])
            }
        }
        let mut seal = Actions(blaze_blake3::Hasher::new_derive_key("blaze-env switch actions v1"));
        self.dotfiles.as_slice().hash(&mut seal);
        self.services.as_slice().hash(&mut seal);
        self.darwin_defaults.as_slice().hash(&mut seal);
        self.linux_sysctls.as_slice().hash(&mut seal);
        self.firewall.as_slice().hash(&mut seal);
        self.bare_metal_changed.hash(&mut seal);
        Digest32::from_bytes(seal.0.finalize())
    }

    /// Returns `true` when zero state mutations are needed.
    pub fn is_noop(&self) -> bool {
        self.dotfiles.is_empty()
            && self.services.is_empty()
            && self.darwin_defaults.is_empty()
            && self.linux_sysctls.is_empty()
            && self.firewall.is_empty()
            && !self.bare_metal_changed
    }
}

// Public callers may pass specs before canonicalization. Index a private
// copy in that case, preserving the caller's order for emitted actions.
fn sorted_rows<'a, T: Copy + Ord>(
    rows: &[T],
) -> Result<ArenaGuard<'a, T>, EnvError> using alloc: Alloc<'a> {
    let mut sorted = ArenaGuard::try_from_slice(rows)?;
    sorted.as_mut_slice().sort_unstable();
    Ok(sorted)
}

fn diff_dotfiles<'a>(
    prev: &[DotfileSpec<'a>],
    next: &[DotfileSpec<'a>],
    out: &mut ArenaGuard<'a, DotfileChange<'a>>,
) -> Result<(), EnvError> using alloc: Alloc<'a> {
    let before = sorted_rows(prev)?;
    let after = sorted_rows(next)?;
    for &dot in next {
        let same = before.as_slice().binary_search(&dot).is_ok();
        if !same {
            out.append(DotfileChange::Write {
                rel_path: dot.rel_path,
                content_blake3: dot.content_blake3,
                mode: dot.mode,
            })?;
        }
    }
    for &old in prev {
        let kept = after.as_slice().binary_search_by_key(&old.rel_path, |dot| dot.rel_path).is_ok();
        if !kept {
            out.append(DotfileChange::Remove { rel_path: old.rel_path })?;
        }
    }
    Ok(())
}

fn diff_services<'a>(
    prev: &[ServiceSpec<'a>],
    next: &[ServiceSpec<'a>],
    out: &mut ArenaGuard<'a, ServiceChange<'a>>,
) -> Result<(), EnvError> using alloc: Alloc<'a> {
    let before = sorted_rows(prev)?;
    let after = sorted_rows(next)?;
    for &svc in next.iter().filter(|svc| svc.auto_start) {
        let old = before.as_slice();
        let prior = match old.binary_search_by_key(&svc.name, |s| s.name) {
            Ok(i) => old.get(i),
            Err(_) => None,
        };
        match prior {
            Some(previous) if *previous == svc => {}
            Some(previous) if previous.auto_start => {
                out.append(ServiceChange::Reload { name: svc.name, exec_path: svc.exec_path })?;
            }
            Some(_) | None => {
                out.append(ServiceChange::Start { name: svc.name, exec_path: svc.exec_path })?;
            }
        }
    }
    for &old in prev.iter().filter(|svc| svc.auto_start) {
        let new = after.as_slice();
        let kept = new.binary_search_by_key(&old.name, |s| s.name)
            .map_or(false, |i| new.get(i).map_or(false, |svc| svc.auto_start));
        if !kept {
            out.append(ServiceChange::Stop { name: old.name })?;
        }
    }
    Ok(())
}

// Each layer must request at most one row per lock key, even before composition.
fn layer_packages<'a>(
    rows: &[PkgSpec<'a>],
) -> Result<ArenaGuard<'a, PkgSpec<'a>>, EnvError> using alloc: Alloc<'a> {
    let mut packages = ArenaGuard::try_from_slice(rows)?;
    packages.as_mut_slice().sort_unstable_by_key(|pkg| (pkg.name, pkg.target));
    if packages.as_slice().windows(2).any(|pair| {
        matches!(pair, [a, b] if a.name == b.name && a.target == b.target)
    }) {
        return Err(EnvError::InvalidLedger { what: "duplicate package and target in one layer" });
    }
    Ok(packages)
}

/// Computes the exact minimal declarative diff for a standalone [`HomeSpec`] switch.
pub fn diff_home_specs<'a>(
    platform: HostPlatform,
    prev: Option<&HomeSpec<'a>>,
    next: &HomeSpec<'a>,
    arena: Arena<'a>,
) -> Result<SwitchPlan<'a>, EnvError> {
    let packages = with alloc = arena.alloc() { layer_packages(next.packages.as_slice()) }?;
    let mut plan = SwitchPlan::new(SwitchIdentity {
        layer: LayerKind::Home,
        platform,
        target_system_blake3: next.system_digest(),
        target_services_hash: next.services_hash(),
        target_dotfiles_hash: next.dotfiles_hash(),
        blaze_version: next.blaze_version,
        packages,
        vars: arena.try_put_slice(next.vars.as_slice())?,
    });
    let prev_dots = prev.map(|h| h.dotfiles.as_slice()).unwrap_or(&[]);
    let prev_svcs = prev.map(|h| h.services.as_slice()).unwrap_or(&[]);
    with alloc = arena.alloc() { diff_dotfiles(prev_dots, next.dotfiles.as_slice(), &mut plan.dotfiles) }?;
    with alloc = arena.alloc() { diff_services(prev_svcs, next.services.as_slice(), &mut plan.services) }?;

    plan.action_seal = plan.seal_actions();
    Ok(plan)
}

/// Computes the exact minimal declarative diff for a unified [`SystemSpec`] switch
/// across `DarwinAarch64`, `LinuxAarch64`, and `BlazeOsBareMetalAarch64` (including embedded
/// `HomeSpec` dotfiles and user services when composed!).
pub fn diff_system_specs<'a>(
    prev: Option<&SystemSpec<'a>>,
    next: &SystemSpec<'a>,
    arena: Arena<'a>,
) -> Result<SwitchPlan<'a>, EnvError> {
    if let Some(spec) = &next.bare_metal {
        spec.validate()?;
    }
    // Host settings cannot be transferred or undone across different targets.
    let prev = prev.filter(|prior| prior.platform == next.platform);
    let mut packages = with alloc = arena.alloc() { layer_packages(next.packages.as_slice()) }?;
    let mut blaze_version = next.blaze_version;
    let mut vars: &[EnvVar<'a>] = &[];
    if let Some(home) = &next.embedded_home {
        if !home.blaze_version.is_empty() {
            if !blaze_version.is_empty() && blaze_version != home.blaze_version {
                return Err(EnvError::InvalidLedger { what: "conflicting system and home Blaze pins" });
            }
            blaze_version = home.blaze_version;
        }
        let home_packages = with alloc = arena.alloc() { layer_packages(home.packages.as_slice()) }?;
        // A shared package has one lock row. Conflicting requirements for
        // the same name and target remain distinct and fail validation.
        let system_len = packages.len();
        for &pkg in home_packages.as_slice() {
            let system = packages.as_slice().get(..system_len)
                .ok_or(EnvError::InvalidLedger { what: "missing system package rows" })?;
            let shared = system.binary_search_by_key(&(pkg.name, pkg.target), |p| (p.name, p.target))
                .map_or(false, |i| system.get(i) == Some(&pkg));
            if !shared {
                with alloc = arena.alloc() { packages.append(pkg) }?;
            }
        }
        vars = arena.try_put_slice(home.vars.as_slice())?;
    }
    let mut plan = SwitchPlan::new(SwitchIdentity {
        layer: LayerKind::System,
        platform: next.platform,
        target_system_blake3: next.system_digest(),
        target_services_hash: next.services_hash(),
        target_dotfiles_hash: next.dotfiles_hash(),
        blaze_version,
        packages,
        vars,
    });

    // 1. System services.
    let prev_svcs = prev.map(|s| s.services.as_slice()).unwrap_or(&[]);
    with alloc = arena.alloc() { diff_services(prev_svcs, next.services.as_slice(), &mut plan.services) }?;

    // 2. Composable embedded `HomeSpec` dotfiles + user services.
    let prev_home_dots = prev
        .and_then(|s| s.embedded_home.as_ref())
        .map(|h| h.dotfiles.as_slice())
        .unwrap_or(&[]);
    let next_home_dots = next
        .embedded_home
        .as_ref()
        .map(|h| h.dotfiles.as_slice())
        .unwrap_or(&[]);
    with alloc = arena.alloc() { diff_dotfiles(prev_home_dots, next_home_dots, &mut plan.dotfiles) }?;

    let prev_home_svcs = prev
        .and_then(|s| s.embedded_home.as_ref())
        .map(|h| h.services.as_slice())
        .unwrap_or(&[]);
    let next_home_svcs = next
        .embedded_home
        .as_ref()
        .map(|h| h.services.as_slice())
        .unwrap_or(&[]);
    with alloc = arena.alloc() { diff_services(prev_home_svcs, next_home_svcs, &mut plan.services) }?;

    // 3. macOS `defaults` (DarwinAarch64).
    let prev_defaults = prev.map(|s| s.darwin_defaults.as_slice()).unwrap_or(&[]);
    let old_defaults = with alloc = arena.alloc() { sorted_rows(prev_defaults) }?;
    let new_defaults = with alloc = arena.alloc() { sorted_rows(next.darwin_defaults.as_slice()) }?;
    for &entry in next.darwin_defaults.as_slice() {
        let same = old_defaults.as_slice().binary_search(&entry).is_ok();
        if !same {
            with alloc = arena.alloc() {
                plan.darwin_defaults.append(DefaultChange::Set {
                    domain: entry.domain,
                    key: entry.key,
                    value: entry.value,
                })
            }?;
        }
    }
    for &old in prev_defaults {
        let kept = new_defaults.as_slice()
            .binary_search_by_key(&(old.domain, old.key), |e| (e.domain, e.key)).is_ok();
        if !kept {
            with alloc = arena.alloc() {
                plan.darwin_defaults.append(DefaultChange::Delete { domain: old.domain, key: old.key })
            }?;
        }
    }

    // 4. Linux kernel `sysctl` (LinuxAarch64).
    let prev_sysctls = prev.map(|s| s.linux_sysctls.as_slice()).unwrap_or(&[]);
    let old_sysctls = with alloc = arena.alloc() { sorted_rows(prev_sysctls) }?;
    let new_sysctls = with alloc = arena.alloc() { sorted_rows(next.linux_sysctls.as_slice()) }?;
    for old in prev_sysctls {
        if new_sysctls.as_slice().binary_search_by_key(&old.key, |e| e.key).is_err() {
            return Err(EnvError::InvalidLedger {
                what: "sysctl removal requires an explicit replacement value",
            });
        }
    }
    for &entry in next.linux_sysctls.as_slice() {
        let same = old_sysctls.as_slice().binary_search(&entry).is_ok();
        if !same {
            with alloc = arena.alloc() {
                plan.linux_sysctls.append(SysctlChange::Set { key: entry.key, value: entry.value })
            }?;
        }
    }

    // 5. Firewall / `IXTP01` port rules.
    let prev_fw = prev.map(|s| s.firewall_ports.as_slice()).unwrap_or(&[]);
    let old_fw = with alloc = arena.alloc() { sorted_rows(prev_fw) }?;
    let new_fw = with alloc = arena.alloc() { sorted_rows(next.firewall_ports.as_slice()) }?;
    for &entry in next.firewall_ports.as_slice() {
        if old_fw.as_slice().binary_search(&entry).is_err() {
            with alloc = arena.alloc() {
                plan.firewall.append(FirewallChange::Allow(entry))
            }?;
        }
    }
    for &old in prev_fw {
        if new_fw.as_slice().binary_search(&old).is_err() {
            with alloc = arena.alloc() {
                plan.firewall.append(FirewallChange::Revoke(old))
            }?;
        }
    }

    // 6. Bare-metal `blazeOS` hardware/root policy diff.
    plan.bare_metal_changed = prev.and_then(|s| s.bare_metal) != next.bare_metal;

    plan.action_seal = plan.seal_actions();
    Ok(plan)
}

/// Rule-74 proof authorizing [`GenerationLedger::commit_switch`] to flip the atomic current
/// generation pointer. Can ONLY be constructed when the lockfile's `manifest_digest` matches
/// `plan.target_system_blake3`, guaranteeing an unverified or tampered build aborts BEFORE
/// touching the active generation pointer!
pub struct VerifiedSwitch<'a> {
    plan: SwitchPlan<'a>,
    lock_digest: LockDigest,
}

impl<'a> VerifiedSwitch<'a> {
    /// Verifies that `lock` matches `plan.target_system_blake3` and `plan.layer` before minting
    /// a [`VerifiedSwitch`] proof (Rule 3 + Rule 74).
    pub fn verify(
        plan: SwitchPlan<'a>,
        lock: &VerifiedEnvLock<'a>,
    ) -> Result<VerifiedSwitch<'a>, EnvError> {
        let identity = &plan.identity;
        if plan.layer != identity.layer
            || plan.platform != identity.platform
            || plan.target_system_blake3 != identity.target_system_blake3
            || plan.target_services_hash != identity.target_services_hash
            || plan.target_dotfiles_hash != identity.target_dotfiles_hash
            || plan.action_seal != plan.seal_actions()
        {
            return Err(EnvError::InvalidLedger { what: "switch identity changed after diff" });
        }
        let locked_manifest = lock.lock().manifest_digest;
        if locked_manifest.0 != plan.target_system_blake3.0 {
            return Err(EnvError::StaleRepoLockfile {
                expected: crate::types::ManifestDigest(plan.target_system_blake3.0),
                found: locked_manifest,
            });
        }
        if lock.lock().layer != plan.layer {
            return Err(EnvError::InvalidLedger {
                what: "lockfile layer does not match switch plan layer",
            });
        }
        if !matches!(plan.layer, LayerKind::Home | LayerKind::System)
            || lock.lock().blaze_pin.target != plan.platform
        {
            return Err(EnvError::InvalidLedger { what: "invalid switch layer or Blaze target" });
        }
        lock.validate_rows(identity.blaze_version, identity.packages.as_slice(), identity.vars)?;
        Ok(VerifiedSwitch { plan, lock_digest: lock.lock_digest() })
    }

    /// Borrowed verified switch plan.
    #[inline]
    pub fn plan(&self) -> &SwitchPlan<'a> {
        &self.plan
    }

    /// Verified lockfile seal digest.
    #[inline]
    pub const fn lock_digest(&self) -> LockDigest {
        self.lock_digest
    }
}

/// Immutable append-only generation history + single atomic current-generation pointer.
/// Supports instant O(1) rollback (`blaze os rollback` / `blaze home rollback`).
#[derive(PartialEq, Eq, Debug)]
pub struct GenerationLedger<'a> {
    records: ArenaGuard<'a, GenerationRecord>,
    current: Option<GenerationId>,
}

impl<'a> GenerationLedger<'a> {
    /// Empty generation ledger (zero allocations).
    #[inline]
    pub const fn new() -> GenerationLedger<'a> {
        GenerationLedger { records: ArenaGuard::new(), current: None }
    }

    /// Active generation identifier, if any generation has been committed.
    #[inline]
    pub const fn current_id(&self) -> Option<GenerationId> {
        self.current
    }

    /// Active [`GenerationRecord`], if any.
    pub fn current_record(&self) -> Option<GenerationRecord> {
        let id = self.current?;
        self.get(id)
    }

    /// Looks up a generation by [`GenerationId`].
    pub fn get(&self, id: GenerationId) -> Option<GenerationRecord> {
        let Ok(index) = usize::try_from(id.0.checked_sub(1)?) else { return None };
        self.records.as_slice().get(index).copied()
    }

    /// All immutable generation records in chronological order.
    #[inline]
    pub fn records(&self) -> &[GenerationRecord] {
        self.records.as_slice()
    }

    /// Appends a new immutable [`GenerationRecord`] and flips `self.current` atomically ONCE
    /// after Rule-74 [`VerifiedSwitch`] proof verification succeeds.
    pub fn commit_switch(
        &mut self,
        arena: Arena<'a>,
        verified: &VerifiedSwitch<'_>,
    ) -> Result<GenerationRecord, EnvError> {
        if self.records.len() >= MAX_GENERATIONS {
            return Err(EnvError::BoundsExceeded {
                what: "generation ledger records",
                limit: MAX_GENERATIONS,
            });
        }
        let gen_id = next_generation_id(self.records.len())?;
        let plan = verified.plan();
        let record = GenerationRecord {
            gen_id,
            parent_gen: self.current,
            layer: plan.layer,
            platform: plan.platform,
            system_blake3: plan.target_system_blake3,
            lock_digest: verified.lock_digest(),
            services_hash: plan.target_services_hash,
            dotfiles_hash: plan.target_dotfiles_hash,
        };
        self.append_record(record, arena)?;
        // Atomic single pointer flip AFTER record is durable in the ledger!
        self.current = Some(gen_id);
        Ok(record)
    }

    // Apply the same ancestry and identity rules to new and restored records.
    fn append_record(&mut self, rec: GenerationRecord, arena: Arena<'a>) -> Result<(), EnvError> {
        if rec.gen_id != next_generation_id(self.records.len())?
            || rec.parent_gen.is_none() != self.records.is_empty()
            || rec.parent_gen.map_or(false, |parent| parent >= rec.gen_id)
            || rec.layer == LayerKind::Repo
            || self.records.as_slice().first().map_or(false, |first| first.layer != rec.layer)
        {
            return Err(EnvError::InvalidLedger { what: "invalid generation sequence, layer or parent" });
        }
        if rec.system_blake3.is_zero() || rec.lock_digest.is_zero()
            || rec.services_hash.is_zero() || rec.dotfiles_hash.is_zero()
        {
            return Err(EnvError::GenerationUnverified { id: rec.gen_id });
        }
        with alloc = arena.alloc() { self.records.append(rec) }
    }

    /// Instant O(1) rollback: flips `self.current` back to `target` (or `current.parent_gen`
    /// when `target` is `None`), preserving full immutable history.
    pub fn rollback(&mut self, target: Option<GenerationId>) -> Result<GenerationRecord, EnvError> {
        let dest_id = match target {
            Some(id) => id,
            None => {
                let active = self.current_record().ok_or(EnvError::GenerationNotFound {
                    id: GenerationId(0),
                })?;
                active.parent_gen.ok_or(EnvError::GenerationNotFound { id: GenerationId(0) })?
            }
        };
        let record = self
            .get(dest_id)
            .ok_or(EnvError::GenerationNotFound { id: dest_id })?;
        if record.system_blake3.is_zero() || record.lock_digest.is_zero() {
            return Err(EnvError::GenerationUnverified { id: dest_id });
        }
        self.current = Some(dest_id);
        Ok(record)
    }
}

impl Default for GenerationLedger<'_> {
    #[inline]
    fn default() -> Self {
        GenerationLedger::new()
    }
}

fn next_generation_id(len: usize) -> Result<GenerationId, EnvError> {
    let Ok(count) = u64::try_from(len) else {
        return Err(EnvError::BoundsExceeded { what: "generation count", limit: MAX_GENERATIONS });
    };
    GenerationId(count).next().ok_or(EnvError::BoundsExceeded {
        what: "generation id overflow",
        limit: MAX_GENERATIONS,
    })
}

fn ledger_seal(body: &[u8]) -> Digest32 {
    let mut h = blaze_blake3::Hasher::new_derive_key("blaze-env BLZGEN01 seal v1");
    h.update(body);
    Digest32::from_bytes(h.finalize())
}

/// Encodes a [`GenerationLedger`] into canonical sealed `BLZGEN01` wire format.
pub fn encode_ledger<'a>(
    ledger: &GenerationLedger<'_>,
    arena: Arena<'a>,
) -> Result<Encoded<'a>, EnvError> {
    Encoded::sealed(arena, |s| {
        s.str(GENERATION_MAGIC).byte(b'\n');
        match ledger.current {
            Some(id) => {
                s.str("current=").show(&id).byte(b'\n');
            }
            None => {
                s.str("current=0\n");
            }
        }
        for rec in ledger.records.as_slice() {
            s.str("gen=")
                .show(&rec.gen_id)
                .byte(b'|')
                .int(rec.parent_gen.map_or(0u64, |p| p.0))
                .byte(b'|')
                .show(&rec.layer)
                .byte(b'|')
                .show(&rec.platform)
                .byte(b'|')
                .show(&rec.system_blake3)
                .byte(b'|')
                .show(&rec.lock_digest)
                .byte(b'|')
                .show(&rec.services_hash)
                .byte(b'|')
                .show(&rec.dotfiles_hash)
                .byte(b'\n');
        }
    }, "ledger_digest=", ledger_seal)
}

/// Decodes and verifies a sealed `BLZGEN01` generation ledger (Rule 74).
pub fn decode_ledger<'a>(
    text: &str,
    arena: Arena<'a>,
) -> Result<GenerationLedger<'a>, EnvError> {
    let Some((prefix, tail)) = text.rsplit_once("\nledger_digest=") else {
        return Err(EnvError::InvalidLedger { what: "missing `ledger_digest=` seal" });
    };
    let body = text.get(..=prefix.len())
        .ok_or(EnvError::InvalidLedger { what: "missing `ledger_digest=` seal" })?;
    let seal_raw = tail.strip_suffix('\n').unwrap_or(tail);
    let expected = Digest32::decode_hex(seal_raw)
        .ok_or(EnvError::InvalidLedger { what: "invalid 64-hex `ledger_digest`" })?;
    let actual = ledger_seal(body.as_bytes());
    if actual != expected {
        return Err(EnvError::InvalidLedger { what: "tampered `BLZGEN01` ledger digest" });
    }

    let mut lines = body.split_terminator('\n');
    if lines.next() != Some(GENERATION_MAGIC) {
        return Err(EnvError::InvalidLedger { what: "expected `BLZGEN01` magic header" });
    }

    let active = lines.next()
        .and_then(|line| line.strip_prefix("current="))
        .and_then(parse_u64)
        .ok_or(EnvError::InvalidLedger { what: "missing or invalid current generation" })?;
    let current = if active == 0 { None } else { Some(GenerationId(active)) };
    let mut ledger = GenerationLedger::new();

    for raw in lines {
        if let Some(row) = raw.strip_prefix("gen=") {
            if ledger.records.len() >= MAX_GENERATIONS {
                return Err(EnvError::BoundsExceeded {
                    what: "generation ledger records",
                    limit: MAX_GENERATIONS,
                });
            }
            ledger.append_record(parse_gen_row(row)?, arena)?;
        } else {
            return Err(EnvError::InvalidLedger { what: "unrecognized `BLZGEN01` record line" });
        }
    }

    if let Some(id) = current {
        if ledger.get(id).is_none() {
            return Err(EnvError::GenerationNotFound { id });
        }
    } else if !ledger.records.is_empty() {
        return Err(EnvError::InvalidLedger { what: "nonempty ledger has no current generation" });
    }
    ledger.current = current;
    Ok(ledger)
}

fn parse_gen_row(row: &str) -> Result<GenerationRecord, EnvError> {
    let mut parts = row.split('|');
    let gen_id = GenerationId(
        parse_u64(parts.next().ok_or(EnvError::InvalidLedger { what: "missing gen_id" })?)
            .ok_or(EnvError::InvalidLedger { what: "invalid gen_id" })?,
    );
    let parent_raw =
        parse_u64(parts.next().ok_or(EnvError::InvalidLedger { what: "missing parent_gen" })?)
            .ok_or(EnvError::InvalidLedger { what: "invalid parent_gen" })?;
    let parent_gen = if parent_raw == 0 { None } else { Some(GenerationId(parent_raw)) };
    let label = parts.next().ok_or(EnvError::InvalidLedger { what: "missing layer" })?;
    let layer = LayerKind::parse(label)
        .filter(|layer| layer.as_str() == label)
        .ok_or(EnvError::InvalidLedger { what: "invalid layer" })?;
    let triple = parts.next().ok_or(EnvError::InvalidLedger { what: "missing platform" })?;
    let platform = HostPlatform::parse(triple)
        .filter(|platform| platform.triple() == triple)
        .ok_or(EnvError::InvalidLedger { what: "invalid platform" })?;
    let system_blake3 = SystemDigest::decode_hex(
        parts.next().ok_or(EnvError::InvalidLedger { what: "missing system_blake3" })?,
    )
    .ok_or(EnvError::InvalidLedger { what: "invalid system_blake3" })?;
    let lock_digest = LockDigest::decode_hex(
        parts.next().ok_or(EnvError::InvalidLedger { what: "missing lock_digest" })?,
    )
    .ok_or(EnvError::InvalidLedger { what: "invalid lock_digest" })?;
    let services_hash = Digest32::decode_hex(
        parts.next().ok_or(EnvError::InvalidLedger { what: "missing services_hash" })?,
    )
    .ok_or(EnvError::InvalidLedger { what: "invalid services_hash" })?;
    let dotfiles_hash = Digest32::decode_hex(
        parts.next().ok_or(EnvError::InvalidLedger { what: "missing dotfiles_hash" })?,
    )
    .ok_or(EnvError::InvalidLedger { what: "invalid dotfiles_hash" })?;
    if parts.next().is_some() {
        return Err(EnvError::InvalidLedger { what: "extra trailing field in `gen=` row" });
    }
    Ok(GenerationRecord {
        gen_id,
        parent_gen,
        layer,
        platform,
        system_blake3,
        lock_digest,
        services_hash,
        dotfiles_hash,
    })
}

fn parse_u64(raw: &str) -> Option<u64> {
    if raw.len() > 1 && raw.starts_with('0') {
        return None;
    }
    let mut val: u64 = 0;
    let mut saw = false;
    for &b in raw.as_bytes() {
        if !b.is_ascii_digit() {
            return None;
        }
        saw = true;
        val = val.checked_mul(10)?.checked_add(u64::from(b.checked_sub(b'0')?))?;
    }
    if saw { Some(val) } else { None }
}

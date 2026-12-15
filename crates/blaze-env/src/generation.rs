//! `blazeOS` atomic transactional generations, minimal declarative state diffing (`SwitchPlan`),
//! Rule-74 [`VerifiedSwitch`] proof gate, and instant O(1) rollback (`GenerationLedger`).
//!
//! Works identically for:
//! - Standalone `HomeSpec` (`blaze home switch` / `blaze home rollback`) on macOS or any Linux distro,
//! - Unified `SystemSpec` (`blaze os switch` / `blaze os rollback`) on `DarwinAarch64` (`nix-darwin`),
//!   `LinuxAarch64` (`NixOS`), and `BlazeOsBareMetalAarch64` (bare-metal `blazeOS`).

#![blaze::sans_io]

use blaze_own::{Arena, FrameString, FrameVec};
use blaze_text::Writes;

use crate::ArenaGuard;
use crate::dsl::{
    DotfileSpec, FirewallPortSpec, HomeSpec, ServiceSpec, SystemSpec,
};
use crate::lock::VerifiedEnvLock;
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
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DotfileChange<'a> {
    Write { rel_path: &'a str, content_blake3: Digest32, mode: FileMode },
    Remove { rel_path: &'a str },
}

/// Minimal declarative service delta (unchanged services are NEVER restarted!).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ServiceChange<'a> {
    Start { name: &'a str, exec_path: &'a str },
    Reload { name: &'a str, exec_path: &'a str },
    Stop { name: &'a str },
}

/// Minimal macOS `defaults` delta (`HostPlatform::DarwinAarch64`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DefaultChange<'a> {
    Set { domain: &'a str, key: &'a str, value: &'a str },
    Delete { domain: &'a str, key: &'a str },
}

/// Minimal Linux `sysctl` delta (`HostPlatform::LinuxAarch64`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SysctlChange<'a> {
    Set { key: &'a str, value: &'a str },
}

/// Minimal firewall / `IXTP01` port delta.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FirewallChange {
    Allow(FirewallPortSpec),
    Revoke(FirewallPortSpec),
}

/// Exact minimal declarative state diff computed between two generations.
#[derive(PartialEq, Eq, Debug)]
pub struct SwitchPlan<'a> {
    pub layer: LayerKind,
    pub platform: HostPlatform,
    pub target_system_blake3: SystemDigest,
    pub target_services_hash: Digest32,
    pub target_dotfiles_hash: Digest32,
    pub dotfiles: FrameVec<'a, DotfileChange<'a>>,
    pub services: FrameVec<'a, ServiceChange<'a>>,
    pub darwin_defaults: FrameVec<'a, DefaultChange<'a>>,
    pub linux_sysctls: FrameVec<'a, SysctlChange<'a>>,
    pub firewall: FrameVec<'a, FirewallChange>,
    pub bare_metal_changed: bool,
}

impl SwitchPlan<'_> {
    // Build directly into the result the CLI consumes so no allocator conversion
    // or second copy of the change lists is needed.
    fn new(
        layer: LayerKind,
        platform: HostPlatform,
        target_system_blake3: SystemDigest,
        target_services_hash: Digest32,
        target_dotfiles_hash: Digest32,
    ) -> Self {
        Self {
            layer,
            platform,
            target_system_blake3,
            target_services_hash,
            target_dotfiles_hash,
            dotfiles: FrameVec::new(),
            services: FrameVec::new(),
            darwin_defaults: FrameVec::new(),
            linux_sysctls: FrameVec::new(),
            firewall: FrameVec::new(),
            bare_metal_changed: false,
        }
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

fn diff_dotfiles<'a>(
    prev: &[DotfileSpec<'a>],
    next: &[DotfileSpec<'a>],
    out: &mut FrameVec<'a, DotfileChange<'a>>,
    arena: Arena<'a>,
) -> Result<(), EnvError> {
    for &dot in next {
        let same = prev.iter().any(|old| *old == dot);
        if !same {
            out.try_push(
                &arena,
                DotfileChange::Write {
                    rel_path: dot.rel_path,
                    content_blake3: dot.content_blake3,
                    mode: dot.mode,
                },
            )
            .map_err(|_| EnvError::AllocFailed)?;
        }
    }
    for &old in prev {
        let kept = next.iter().any(|dot| dot.rel_path == old.rel_path);
        if !kept {
            out.try_push(&arena, DotfileChange::Remove { rel_path: old.rel_path })
                .map_err(|_| EnvError::AllocFailed)?;
        }
    }
    Ok(())
}

fn diff_services<'a>(
    prev: &[ServiceSpec<'a>],
    next: &[ServiceSpec<'a>],
    out: &mut FrameVec<'a, ServiceChange<'a>>,
    arena: Arena<'a>,
) -> Result<(), EnvError> {
    for &svc in next {
        match prev.iter().find(|old| old.name == svc.name) {
            None => {
                out.try_push(
                    &arena,
                    ServiceChange::Start { name: svc.name, exec_path: svc.exec_path },
                )
                .map_err(|_| EnvError::AllocFailed)?;
            }
            Some(old) if *old == svc => {
                // Zero unnecessary restarts for unchanged services!
            }
            Some(_) => {
                out.try_push(
                    &arena,
                    ServiceChange::Reload { name: svc.name, exec_path: svc.exec_path },
                )
                .map_err(|_| EnvError::AllocFailed)?;
            }
        }
    }
    for &old in prev {
        let kept = next.iter().any(|svc| svc.name == old.name);
        if !kept {
            out.try_push(&arena, ServiceChange::Stop { name: old.name })
                .map_err(|_| EnvError::AllocFailed)?;
        }
    }
    Ok(())
}

/// Computes the exact minimal declarative diff for a standalone [`HomeSpec`] switch.
pub fn diff_home_specs<'a>(
    platform: HostPlatform,
    prev: Option<&HomeSpec<'a>>,
    next: &HomeSpec<'a>,
    arena: Arena<'a>,
) -> Result<SwitchPlan<'a>, EnvError> {
    let mut plan = SwitchPlan::new(
        LayerKind::Home,
        platform,
        next.system_digest(),
        next.services_hash(),
        next.dotfiles_hash(),
    );
    let prev_dots = prev.map_or(&[][..], |h| h.dotfiles.as_slice());
    let prev_svcs = prev.map_or(&[][..], |h| h.services.as_slice());
    diff_dotfiles(prev_dots, next.dotfiles.as_slice(), &mut plan.dotfiles, arena)?;
    diff_services(prev_svcs, next.services.as_slice(), &mut plan.services, arena)?;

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
    let mut plan = SwitchPlan::new(
        LayerKind::System,
        next.platform,
        next.system_digest(),
        next.services_hash(),
        next.dotfiles_hash(),
    );

    // 1. System services.
    let prev_svcs = prev.map_or(&[][..], |s| s.services.as_slice());
    diff_services(prev_svcs, next.services.as_slice(), &mut plan.services, arena)?;

    // 2. Composable embedded `HomeSpec` dotfiles + user services.
    let prev_home_dots = prev
        .and_then(|s| s.embedded_home.as_ref())
        .map_or(&[][..], |h| h.dotfiles.as_slice());
    let next_home_dots = next
        .embedded_home
        .as_ref()
        .map_or(&[][..], |h| h.dotfiles.as_slice());
    diff_dotfiles(prev_home_dots, next_home_dots, &mut plan.dotfiles, arena)?;

    let prev_home_svcs = prev
        .and_then(|s| s.embedded_home.as_ref())
        .map_or(&[][..], |h| h.services.as_slice());
    let next_home_svcs = next
        .embedded_home
        .as_ref()
        .map_or(&[][..], |h| h.services.as_slice());
    diff_services(prev_home_svcs, next_home_svcs, &mut plan.services, arena)?;

    // 3. macOS `defaults` (DarwinAarch64).
    let prev_defaults = prev.map_or(&[][..], |s| s.darwin_defaults.as_slice());
    for &entry in next.darwin_defaults.as_slice() {
        let same = prev_defaults.iter().any(|old| *old == entry);
        if !same {
            plan.darwin_defaults
                .try_push(
                    &arena,
                    DefaultChange::Set {
                        domain: entry.domain,
                        key: entry.key,
                        value: entry.value,
                    },
                )
                .map_err(|_| EnvError::AllocFailed)?;
        }
    }
    for &old in prev_defaults {
        let kept = next
            .darwin_defaults
            .as_slice()
            .iter()
            .any(|e| e.domain == old.domain && e.key == old.key);
        if !kept {
            plan.darwin_defaults
                .try_push(&arena, DefaultChange::Delete { domain: old.domain, key: old.key })
                .map_err(|_| EnvError::AllocFailed)?;
        }
    }

    // 4. Linux kernel `sysctl` (LinuxAarch64).
    let prev_sysctls = prev.map_or(&[][..], |s| s.linux_sysctls.as_slice());
    for &entry in next.linux_sysctls.as_slice() {
        let same = prev_sysctls.iter().any(|old| *old == entry);
        if !same {
            plan.linux_sysctls
                .try_push(&arena, SysctlChange::Set { key: entry.key, value: entry.value })
                .map_err(|_| EnvError::AllocFailed)?;
        }
    }

    // 5. Firewall / `IXTP01` port rules.
    let prev_fw = prev.map_or(&[][..], |s| s.firewall_ports.as_slice());
    for &entry in next.firewall_ports.as_slice() {
        if !prev_fw.contains(&entry) {
            plan.firewall
                .try_push(&arena, FirewallChange::Allow(entry))
                .map_err(|_| EnvError::AllocFailed)?;
        }
    }
    for &old in prev_fw {
        if !next.firewall_ports.as_slice().contains(&old) {
            plan.firewall
                .try_push(&arena, FirewallChange::Revoke(old))
                .map_err(|_| EnvError::AllocFailed)?;
        }
    }

    // 6. Bare-metal `blazeOS` hardware/root policy diff.
    plan.bare_metal_changed = prev.and_then(|s| s.bare_metal) != next.bare_metal;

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
        self.records.as_slice().iter().copied().find(|r| r.gen_id == id)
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
        let next_num = u64::try_from(self.records.len())
            .ok()
            .and_then(|n| n.checked_add(1))
            .ok_or(EnvError::BoundsExceeded {
                what: "generation id overflow",
                limit: MAX_GENERATIONS,
            })?;
        let gen_id = GenerationId(next_num);
        let plan = verified.plan();
        if plan.target_system_blake3.is_zero() || verified.lock_digest().is_zero() {
            return Err(EnvError::GenerationUnverified { id: gen_id });
        }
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
        with alloc = arena.alloc() { self.records.append(record) }?;
        // Atomic single pointer flip AFTER record is durable in the ledger!
        self.current = Some(gen_id);
        Ok(record)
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

fn ledger_seal(body: &str) -> Digest32 {
    let mut h = blaze_blake3::Hasher::new_derive_key("blaze-env BLZGEN01 seal v1");
    h.update(body.as_bytes());
    Digest32::from_bytes(h.finalize())
}

/// Encodes a [`GenerationLedger`] into canonical sealed `BLZGEN01` wire format.
pub fn encode_ledger<'a>(
    ledger: &GenerationLedger<'_>,
    arena: Arena<'a>,
) -> Result<FrameString<'a>, EnvError> {
    let mut out = FrameString::new();
    {
        let mut s = out.sink(&arena);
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
    }
    let seal = ledger_seal(out.as_str());
    {
        let mut s = out.sink(&arena);
        s.str("ledger_digest=").show(&seal).byte(b'\n');
    }
    Ok(out)
}

/// Decodes and verifies a sealed `BLZGEN01` generation ledger (Rule 74).
pub fn decode_ledger<'a>(
    text: &str,
    arena: Arena<'a>,
) -> Result<GenerationLedger<'a>, EnvError> {
    let marker = "\nledger_digest=";
    let Some(split_idx) = text.rfind(marker) else {
        return Err(EnvError::InvalidLedger { what: "missing `ledger_digest=` seal" });
    };
    let body = &text[..split_idx + 1];
    let seal_raw = text[split_idx + marker.len()..].trim_end_matches(['\r', '\n']);
    let expected = Digest32::decode_hex(seal_raw)
        .ok_or(EnvError::InvalidLedger { what: "invalid 64-hex `ledger_digest`" })?;
    let actual = ledger_seal(body);
    if actual != expected {
        return Err(EnvError::InvalidLedger { what: "tampered `BLZGEN01` ledger digest" });
    }

    let mut lines = body.lines();
    if lines.next() != Some(GENERATION_MAGIC) {
        return Err(EnvError::InvalidLedger { what: "expected `BLZGEN01` magic header" });
    }

    let mut current: Option<GenerationId> = None;
    let mut records: ArenaGuard<'a, GenerationRecord> = ArenaGuard::new();

    for raw in lines {
        if raw.is_empty() {
            continue;
        }
        if let Some(c) = raw.strip_prefix("current=") {
            let n = parse_u64(c)
                .ok_or(EnvError::InvalidLedger { what: "invalid `current=` generation id" })?;
            current = if n == 0 { None } else { Some(GenerationId(n)) };
        } else if let Some(row) = raw.strip_prefix("gen=") {
            if records.len() >= MAX_GENERATIONS {
                return Err(EnvError::BoundsExceeded {
                    what: "generation ledger records",
                    limit: MAX_GENERATIONS,
                });
            }
            let rec = parse_gen_row(row)?;
            with alloc = arena.alloc() { records.append(rec) }?;
        } else {
            return Err(EnvError::InvalidLedger { what: "unrecognized `BLZGEN01` record line" });
        }
    }

    if let Some(cur) = current
        && !records.as_slice().iter().any(|r| r.gen_id == cur)
    {
        return Err(EnvError::GenerationNotFound { id: cur });
    }

    Ok(GenerationLedger { records, current })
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
    let layer = LayerKind::parse(
        parts.next().ok_or(EnvError::InvalidLedger { what: "missing layer" })?,
    )
    .ok_or(EnvError::InvalidLedger { what: "invalid layer" })?;
    let platform = HostPlatform::parse(
        parts.next().ok_or(EnvError::InvalidLedger { what: "missing platform" })?,
    )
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
    let mut val: u64 = 0;
    let mut saw = false;
    for &b in raw.as_bytes() {
        if !b.is_ascii_digit() {
            return None;
        }
        saw = true;
        val = val.checked_mul(10)?.checked_add(u64::from(b - b'0'))?;
    }
    if saw { Some(val) } else { None }
}
